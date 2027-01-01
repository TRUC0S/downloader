"""Descargador local universal de video y audio para usar desde el telefono en la red de casa."""
import base64
import glob
import hashlib
import hmac
import html
import io
import os
import re
import secrets
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
import uuid
import zlib
from urllib.parse import quote, urlparse

from flask import Flask, Response, abort, jsonify, make_response, redirect, request, send_file
import yt_dlp

try:
    import segno
except ImportError:
    segno = None

PORT = 8000
APP_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(APP_DIR, "config.env")
SECRET_PATH = os.path.join(APP_DIR, ".secret")
LOCAL_FFMPEG_DIR = os.path.join(APP_DIR, "runtime", "ffmpeg")
WORK_DIR = os.path.join(tempfile.gettempdir(), "media_local_dl")
KEEP_SECONDS = 15 * 60
MAX_RUNNING_SECONDS = 60 * 60
AUTH_COOKIE = "dl_auth"
AUTH_MAX_AGE = 30 * 24 * 3600
LOGIN_WINDOW_SECONDS = 5 * 60
LOGIN_MAX_FAILS = 5
PUBLIC_PATHS = {"/login", "/icon.svg", "/apple-touch-icon.png", "/favicon.ico", "/manifest.json"}


def load_config(path):
    cfg = {}
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8-sig") as f:
            for line in f:
                s = line.strip()
                if not s or s.startswith("#") or "=" not in s:
                    continue
                k, v = s.split("=", 1)
                k, v = k.strip(), v.strip()
                if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
                    v = v[1:-1]
                cfg[k] = v
    for key in ("PUBLIC_URL", "PIN", "TUNNEL_TOKEN", "COOKIES_B64", "COOKIES_TXT"):
        env_val = os.environ.get(key)
        if env_val is not None and env_val.strip():
            cfg[key] = env_val.strip()
    return cfg


CONFIG = load_config(CONFIG_PATH)
PUBLIC_URL = CONFIG.get("PUBLIC_URL", "").rstrip("/")
ACCESS_PIN = CONFIG.get("PIN", "").strip()
COOKIES_FILE = None


def init_cookies_file():
    global COOKIES_FILE
    local_cookies = os.path.join(APP_DIR, "cookies.txt")
    if os.path.isfile(local_cookies):
        COOKIES_FILE = local_cookies
        return
    raw_txt = CONFIG.get("COOKIES_TXT", "").strip()
    b64 = CONFIG.get("COOKIES_B64", "").strip()
    raw = None
    if raw_txt:
        raw = raw_txt.encode("utf-8")
    elif b64:
        if b64.startswith("# Netscape") or b64.startswith("# HTTP Cookie"):
            raw = b64.encode("utf-8")
        else:
            try:
                clean_b64 = re.sub(r"\s+", "", b64)
                raw = base64.b64decode(clean_b64)
            except Exception:
                raw = None
    if raw:
        try:
            os.makedirs(WORK_DIR, exist_ok=True)
            path = os.path.join(WORK_DIR, "cookies.txt")
            with open(path, "wb") as f:
                f.write(raw)
            COOKIES_FILE = path
            return
        except Exception:
            pass
    COOKIES_FILE = None


init_cookies_file()

def resolve_ffmpeg_dir():
    if os.path.isfile(os.path.join(LOCAL_FFMPEG_DIR, "ffmpeg.exe")):
        return LOCAL_FFMPEG_DIR
    found = shutil.which("ffmpeg")
    if found:
        real = os.path.realpath(found)
        d = os.path.dirname(real)
        if os.path.isdir(d) and os.path.isfile(os.path.join(d, "ffmpeg.exe")):
            return d
        d2 = os.path.dirname(found)
        if os.path.isdir(d2):
            return d2
    local_app = os.environ.get("LOCALAPPDATA", "")
    if local_app:
        winget_link = os.path.join(local_app, "Microsoft", "WinGet", "Links", "ffmpeg.exe")
        if os.path.exists(winget_link):
            d = os.path.dirname(os.path.realpath(winget_link))
            if os.path.isdir(d):
                return d
        matches = glob.glob(
            os.path.join(local_app, "Microsoft", "WinGet", "Packages", "*", "*", "bin", "ffmpeg.exe")
        )
        if matches:
            return os.path.dirname(matches[0])
    return None


FFMPEG_DIR = resolve_ffmpeg_dir()
if FFMPEG_DIR:
    _path_parts = os.environ.get("PATH", "").split(os.pathsep)
    if FFMPEG_DIR not in _path_parts:
        os.environ["PATH"] = FFMPEG_DIR + os.pathsep + os.environ.get("PATH", "")

os.makedirs(WORK_DIR, exist_ok=True)
app = Flask(__name__)
jobs = {}
login_attempts = {}
lock = threading.Lock()
_signing_key_cache = None


def get_signing_key():
    global _signing_key_cache
    with lock:
        if _signing_key_cache is not None:
            return _signing_key_cache
        if os.path.isfile(SECRET_PATH):
            with open(SECRET_PATH, "r", encoding="utf-8") as f:
                data = f.read().strip()
                if data:
                    _signing_key_cache = data.encode("utf-8")
                    return _signing_key_cache
        key = secrets.token_hex(32)
        with open(SECRET_PATH, "w", encoding="utf-8") as f:
            f.write(key)
        _signing_key_cache = key.encode("utf-8")
        return _signing_key_cache


def expected_auth_cookie(pin):
    return hmac.new(
        get_signing_key(), f"dl-auth:{pin}".encode("utf-8"), hashlib.sha256
    ).hexdigest()


def is_authenticated():
    if not ACCESS_PIN:
        return True
    token = request.cookies.get(AUTH_COOKIE, "")
    return bool(token) and hmac.compare_digest(token, expected_auth_cookie(ACCESS_PIN))


def safe_next_url(nxt):
    nxt = (nxt or "").strip()
    if nxt.startswith("/") and not nxt.startswith("//") and not nxt.startswith("/\\"):
        return nxt
    return "/"


def client_ip():
    cf_ip = (request.headers.get("CF-Connecting-IP") or "").strip()
    if cf_ip:
        return cf_ip
    return request.remote_addr or "unknown"


def _prune_attempts(ip, now):
    cutoff = now - LOGIN_WINDOW_SECONDS
    recent = [t for t in login_attempts.get(ip, []) if t > cutoff]
    if recent:
        login_attempts[ip] = recent
    else:
        login_attempts.pop(ip, None)
    return recent


def render_login_page(next_url="/", error=""):
    err_html = f'<div class="err">{html.escape(error)}</div>' if error else ""
    nxt_attr = html.escape(safe_next_url(next_url), quote=True)
    return LOGIN_PAGE.replace("__NEXT__", nxt_attr).replace("__ERROR__", err_html)

BARE_DOMAIN_RE = re.compile(
    r"(?:www\.)?(?:youtube\.com|youtu\.be|tiktok\.com|instagram\.com|x\.com|twitter\.com"
    r"|reddit\.com|redd\.it|facebook\.com|fb\.watch|twitch\.tv|vimeo\.com|soundcloud\.com)\S+",
    re.IGNORECASE,
)
PLATFORM_NAMES = {
    "youtube": "YouTube",
    "tiktok": "TikTok",
    "twitter": "X",
    "instagram": "Instagram",
    "reddit": "Reddit",
    "facebook": "Facebook",
    "twitch": "Twitch",
    "vimeo": "Vimeo",
    "soundcloud": "SoundCloud",
    "generic": "",
}
ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")


def cleanup_stale_dirs():
    if not os.path.isdir(WORK_DIR):
        return
    for name in os.listdir(WORK_DIR):
        path = os.path.join(WORK_DIR, name)
        if os.path.isdir(path):
            shutil.rmtree(path, ignore_errors=True)


_cleanup_started = False


def ensure_cleanup_thread():
    global _cleanup_started
    with lock:
        if _cleanup_started:
            return
        _cleanup_started = True
    threading.Thread(target=cleanup_loop, daemon=True).start()


def cleanup_loop():
    while True:
        now = time.time()
        with lock:
            old = [
                k for k, v in jobs.items()
                if (v["status"] in ("done", "error") and now - v["created"] > KEEP_SECONDS)
                or (now - v["created"] > MAX_RUNNING_SECONDS)
            ]
            for k in old:
                shutil.rmtree(jobs[k]["dir"], ignore_errors=True)
                del jobs[k]
        time.sleep(60)


def extract_url(text):
    text = (text or "").strip()
    if not text:
        return None
    m = re.search(r"https?://\S+", text)
    if m:
        url = m.group(0)
    else:
        m = BARE_DOMAIN_RE.search(text)
        if not m:
            return None
        url = "https://" + m.group(0)
    url = url.rstrip(".,;:!?]}\"'»›")
    while url.endswith(")") and url.count(")") > url.count("("):
        url = url[:-1]
    return url if urlparse(url).netloc else None


def is_tiktok(url):
    host = (urlparse(url).hostname or "").lower()
    return bool(host and (host == "tiktok.com" or host.endswith(".tiktok.com")))


def is_youtube(url):
    host = (urlparse(url).hostname or "").lower()
    return bool(
        host
        and (
            host in ("youtube.com", "youtu.be")
            or host.endswith(".youtube.com")
            or host.endswith(".youtu.be")
        )
    )


def safe_name(title, ext, fallback="video"):
    s = re.sub(r'[\\/:*?"<>|\r\n]+', " ", title or fallback).strip()
    s = re.sub(r"\s+", " ", s)[:60].strip() or fallback
    return f"{s}.{ext}"


def format_duration(seconds):
    try:
        total = int(round(float(seconds)))
    except (TypeError, ValueError):
        return ""
    if total <= 0:
        return ""
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    if h > 0:
        return f"{h}:{m:02d}:{s:02d}"
    return f"{m}:{s:02d}"


def friendly_platform(extractor_key):
    key = (extractor_key or "").strip()
    return PLATFORM_NAMES.get(key.lower(), key)


def clean_error(err):
    msg = ANSI_RE.sub("", str(err))
    msg = msg.replace("ERROR: ", "")
    msg = re.sub(r"\s*\n+\s*", " · ", msg).strip()
    return msg[:260]


def update_job(job_id, **fields):
    with lock:
        if job_id in jobs:
            jobs[job_id].update(fields)


def build_ydl_opts(url, mode, quality, out_dir, progress_hook, pp_hook):
    opts = {
        "outtmpl": os.path.join(out_dir, "%(id)s.%(ext)s"),
        "noplaylist": True,
        "playlist_items": "1",
        "quiet": True,
        "no_warnings": True,
        "progress_hooks": [progress_hook],
        "postprocessor_hooks": [pp_hook],
        "js_runtimes": {"node": {}, "deno": {}},
    }
    if COOKIES_FILE and os.path.isfile(COOKIES_FILE):
        opts["cookiefile"] = COOKIES_FILE
    ffmpeg_dir = FFMPEG_DIR or resolve_ffmpeg_dir()
    if ffmpeg_dir:
        opts["ffmpeg_location"] = ffmpeg_dir
    if mode == "audio":
        if is_tiktok(url):
            opts["format"] = "best[format_note!*=?watermark][vcodec!=none]/best"
        else:
            opts["format"] = "bestaudio/best"
        opts["postprocessors"] = [
            {"key": "FFmpegExtractAudio", "preferredcodec": "mp3", "preferredquality": "192"}
        ]
    else:
        res_sort = {"720": "res:720", "1080": "res:1080", "max": "res"}.get(quality, "res:1080")
        opts["format"] = "bestvideo[format_note!*=?watermark]+bestaudio/best[format_note!*=?watermark]/best"
        opts["format_sort"] = [res_sort, "vcodec:h264", "acodec:aac", "ext:mp4:m4a"]
        opts["merge_output_format"] = "mp4"
    return opts


def _stream_download(media_url, dest_path, job_id):
    req = urllib.request.Request(media_url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=45) as resp:
        total = int(resp.headers.get("Content-Length") or 0)
        done = 0
        with open(dest_path, "wb") as out:
            while True:
                chunk = resp.read(65536)
                if not chunk:
                    break
                out.write(chunk)
                done += len(chunk)
                if total > 0:
                    pct = max(0, min(100, int(done * 100 / total)))
                    update_job(job_id, status="downloading", percent=pct, stage=f"Descargando {pct}%…")
                else:
                    update_job(job_id, status="downloading", percent=None, stage="Descargando…")


def download_tiktok_fallback(job_id, url, mode, quality, out_dir):
    update_job(job_id, status="starting", percent=None, stage="Reintentando con respaldo…")
    api_url = "https://www.tikwm.com/api/?" + urllib.parse.urlencode({"url": url, "hd": 1})
    req = urllib.request.Request(api_url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        payload = __import__("json").loads(resp.read().decode("utf-8"))
    if payload.get("code") != 0 or not payload.get("data"):
        raise RuntimeError(payload.get("msg") or "Respaldo de TikTok no disponible")
    data = payload["data"]
    vid_id = str(data.get("id") or "tiktok")
    title = (data.get("title") or "").strip() or f"TikTok {vid_id}"
    author_obj = data.get("author") or {}
    author = author_obj.get("unique_id") or author_obj.get("nickname") or ""
    thumb = data.get("cover") or data.get("origin_cover") or ""
    duration = format_duration(data.get("duration"))

    if mode == "audio":
        music_url = data.get("music") or ""
        if music_url:
            path = os.path.join(out_dir, f"{vid_id}.mp3")
            _stream_download(music_url, path, job_id)
        else:
            video_url = data.get("play") or data.get("hdplay")
            if not video_url:
                raise RuntimeError("No se encontró pista de audio")
            tmp_mp4 = os.path.join(out_dir, f"{vid_id}.mp4")
            _stream_download(video_url, tmp_mp4, job_id)
            update_job(job_id, status="processing", percent=None, stage="Convirtiendo a MP3…")
            path = os.path.join(out_dir, f"{vid_id}.mp3")
            ffmpeg_bin = os.path.join(FFMPEG_DIR, "ffmpeg") if FFMPEG_DIR else "ffmpeg"
            subprocess.run(
                [ffmpeg_bin, "-y", "-i", tmp_mp4, "-vn", "-ab", "192k", path],
                check=True,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            os.remove(tmp_mp4)
        ext = "mp3"
        quality_label = "MP3"
    else:
        video_url = (data.get("play") if quality == "720" else None) or data.get("hdplay") or data.get("play")
        if not video_url:
            raise RuntimeError("No se encontró el video sin marca de agua")
        path = os.path.join(out_dir, f"{vid_id}.mp4")
        _stream_download(video_url, path, job_id)
        ext = "mp4"
        quality_label = "HD" if video_url == data.get("hdplay") else ""

    meta = {
        "title": title,
        "author": author,
        "platform": "TikTok",
        "thumbnail": thumb,
        "duration": duration,
        "size_mb": max(0.1, round(os.path.getsize(path) / 1048576, 1)),
        "quality_label": quality_label,
    }
    return path, safe_name(title, ext, "audio" if mode == "audio" else "video"), meta


def run_download(job_id, url, mode, quality):
    with lock:
        job = jobs.get(job_id)
        if not job:
            return
        out_dir = job["dir"]

    def progress_hook(d):
        status = d.get("status")
        if status == "downloading":
            total = d.get("total_bytes") or d.get("total_bytes_estimate")
            downloaded = d.get("downloaded_bytes") or 0
            if total:
                pct = max(0, min(100, int(downloaded * 100 / total)))
            elif d.get("fragment_index") and d.get("fragment_count"):
                pct = max(0, min(100, int(d["fragment_index"] * 100 / d["fragment_count"])))
            else:
                pct = None
            stage = f"Descargando {pct}%…" if pct is not None else "Descargando…"
            update_job(job_id, status="downloading", percent=pct, stage=stage)
        elif status == "finished":
            update_job(job_id, status="processing", percent=None, stage="Procesando…")

    def pp_hook(d):
        if d.get("status") in ("started", "processing"):
            stage = "Convirtiendo a MP3…" if mode == "audio" else "Uniendo video y audio…"
            update_job(job_id, status="processing", percent=None, stage=stage)

    opts = build_ydl_opts(url, mode, quality, out_dir, progress_hook, pp_hook)

    try:
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                info = ydl.extract_info(url, download=True)
        except Exception as first_err:
            err_txt = str(first_err)
            if is_tiktok(url) and any(
                k in err_txt for k in ("10231", "10204", "Video not available", "IP address is blocked")
            ):
                path, name, meta = download_tiktok_fallback(job_id, url, mode, quality, out_dir)
                update_job(
                    job_id,
                    status="done",
                    percent=100,
                    stage="Listo",
                    path=path,
                    name=name,
                    meta=meta,
                )
                return
            if (
                is_youtube(url)
                and not COOKIES_FILE
                and any(k in err_txt.lower() for k in ("sign in", "bot", "cookies"))
            ):
                update_job(job_id, status="starting", percent=None, stage="Reintentando YouTube…")
                retry_opts = dict(opts)
                retry_opts["extractor_args"] = {"youtube": {"player_client": ["android_vr", "tv"]}}
                with yt_dlp.YoutubeDL(retry_opts) as ydl:
                    info = ydl.extract_info(url, download=True)
            else:
                raise

        entry = info
        if info and "entries" in info and info["entries"]:
            entry = next((e for e in info["entries"] if e), info)

        path = None
        for req_dl in entry.get("requested_downloads") or []:
            fp = req_dl.get("filepath")
            if fp and os.path.isfile(fp):
                path = fp
                break

        if not path:
            candidates = [
                os.path.join(out_dir, f)
                for f in os.listdir(out_dir)
                if not f.endswith((".part", ".ytdl", ".tmp"))
            ]
            candidates = [p for p in candidates if os.path.isfile(p)]
            if not candidates:
                raise RuntimeError("No se generó ningún archivo")
            path = max(candidates, key=os.path.getsize)

        ext = os.path.splitext(path)[1].lstrip(".") or ("mp3" if mode == "audio" else "mp4")
        fallback = "audio" if mode == "audio" else "video"
        title = entry.get("title") or entry.get("description") or entry.get("id") or fallback
        w, h = entry.get("width"), entry.get("height")
        quality_label = "MP3" if mode == "audio" else (f"{min(w, h)}p" if w and h else "")
        meta = {
            "title": title,
            "author": entry.get("uploader") or entry.get("channel") or entry.get("creator") or "",
            "platform": friendly_platform(entry.get("extractor_key") or info.get("extractor_key") or ""),
            "thumbnail": entry.get("thumbnail") or info.get("thumbnail") or "",
            "duration": format_duration(entry.get("duration")),
            "size_mb": max(0.1, round(os.path.getsize(path) / 1048576, 1)),
            "quality_label": quality_label,
        }
        update_job(
            job_id,
            status="done",
            percent=100,
            stage="Listo",
            path=path,
            name=safe_name(title, ext, fallback),
            meta=meta,
        )
    except Exception as e:
        update_job(
            job_id,
            status="error",
            percent=None,
            stage="",
            error=f"No se pudo descargar: {clean_error(e)}",
        )


def _make_icon_png(size=180):
    bg = (0x11, 0x11, 0x14, 255)
    fg = (0xF4, 0xF4, 0xF5, 255)

    def _dist_seg(px, py, x1, y1, x2, y2):
        dx, dy = x2 - x1, y2 - y1
        if dx == 0 and dy == 0:
            return ((px - x1) ** 2 + (py - y1) ** 2) ** 0.5
        t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / (dx * dx + dy * dy)))
        cx, cy = x1 + t * dx, y1 + t * dy
        return ((px - cx) ** 2 + (py - cy) ** 2) ** 0.5

    segs = [
        (0.50, 0.23, 0.50, 0.63),  # arrow shaft
        (0.32, 0.46, 0.50, 0.64),  # left wing
        (0.68, 0.46, 0.50, 0.64),  # right wing
        (0.25, 0.76, 0.75, 0.76),  # bottom tray
    ]
    half_stroke = 0.044

    raw = bytearray()
    for y in range(size):
        raw.append(0)
        py = (y + 0.5) / size
        for x in range(size):
            px = (x + 0.5) / size
            d = min(_dist_seg(px, py, *s) for s in segs)
            aa = (half_stroke - d) * size + 0.5
            alpha = max(0.0, min(1.0, aa))
            if alpha <= 0.0:
                raw.extend(bg)
            elif alpha >= 1.0:
                raw.extend(fg)
            else:
                r = int(round(bg[0] * (1 - alpha) + fg[0] * alpha))
                g = int(round(bg[1] * (1 - alpha) + fg[1] * alpha))
                b = int(round(bg[2] * (1 - alpha) + fg[2] * alpha))
                raw.extend((r, g, b, 255))

    def _chunk(ctype, data):
        crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
        return struct.pack(">I", len(data)) + ctype + data + struct.pack(">I", crc)

    ihdr = struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0)
    idat = zlib.compress(bytes(raw), level=9)
    return b"\x89PNG\r\n\x1a\n" + _chunk(b"IHDR", ihdr) + _chunk(b"IDAT", idat) + _chunk(b"IEND", b"")


ICON_PNG = _make_icon_png(180)
ICON_SVG = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 180 180">'
    '<rect width="180" height="180" rx="38" fill="#111114"/>'
    '<path d="M90 42v72M58 83l32 32 32-32M45 137h90" fill="none" stroke="#f4f4f5" '
    'stroke-width="15" stroke-linecap="round" stroke-linejoin="round"/></svg>'
)


@app.before_request
def require_pin():
    if not ACCESS_PIN:
        return None
    if request.path in PUBLIC_PATHS:
        return None
    if is_authenticated():
        return None
    if request.path.startswith("/api/"):
        return jsonify(error="Se requiere PIN."), 401
    full_path = request.full_path
    if full_path in ("/", "/?"):
        return redirect("/login")
    if full_path.endswith("?"):
        full_path = full_path[:-1]
    return redirect("/login?next=" + quote(full_path, safe=""))


@app.get("/login")
def login_get():
    nxt = safe_next_url(request.args.get("next", "/"))
    if not ACCESS_PIN or is_authenticated():
        return redirect(nxt)
    return render_login_page(nxt)


@app.post("/login")
def login_post():
    nxt = safe_next_url(request.form.get("next", "/"))
    if not ACCESS_PIN:
        return redirect(nxt)
    ip = client_ip()
    now = time.time()
    with lock:
        recent = _prune_attempts(ip, now)
        if len(recent) >= LOGIN_MAX_FAILS:
            return render_login_page(nxt, "Demasiados intentos. Espera 5 minutos."), 429
    pin = (request.form.get("pin") or "").strip()
    if hmac.compare_digest(pin, ACCESS_PIN):
        with lock:
            login_attempts.pop(ip, None)
        resp = make_response(redirect(nxt))
        is_https = request.is_secure or request.headers.get("X-Forwarded-Proto") == "https"
        resp.set_cookie(
            AUTH_COOKIE,
            expected_auth_cookie(ACCESS_PIN),
            max_age=AUTH_MAX_AGE,
            httponly=True,
            samesite="Lax",
            secure=is_https,
        )
        return resp
    with lock:
        login_attempts.setdefault(ip, []).append(now)
    return render_login_page(nxt, "PIN incorrecto."), 401


@app.get("/")
def index():
    return PAGE


@app.get("/icon.svg")
def icon_svg():
    return Response(ICON_SVG, mimetype="image/svg+xml")


@app.get("/apple-touch-icon.png")
def apple_touch_icon():
    return Response(ICON_PNG, mimetype="image/png")


@app.get("/favicon.ico")
def favicon():
    return Response(ICON_PNG, mimetype="image/png")


@app.get("/manifest.json")
def manifest():
    return jsonify(
        name="Descargador",
        short_name="Descargador",
        start_url="/",
        display="standalone",
        background_color="#0d0d0f",
        theme_color="#0d0d0f",
        icons=[{"src": "/apple-touch-icon.png", "sizes": "180x180", "type": "image/png"}],
    )


@app.get("/api/info")
def api_info():
    return jsonify(url=server_url(), has_qr=segno is not None)


@app.get("/qr.svg")
def qr_svg():
    if segno is None:
        abort(404)
    buf = io.BytesIO()
    segno.make(server_url(), error="l").save(
        buf, kind="svg", scale=5, border=3, dark="#0d0d0f", light="#ffffff", xmldecl=False
    )
    return Response(buf.getvalue(), mimetype="image/svg+xml")


@app.post("/api/start")
def start():
    data = request.get_json(silent=True) or {}
    url = extract_url(data.get("url") or "")
    if not url:
        return jsonify(error="No encontré un enlace válido."), 400
    mode = "audio" if data.get("mode") == "audio" else "video"
    quality = data.get("quality") if data.get("quality") in ("720", "1080", "max") else "1080"

    job_id = uuid.uuid4().hex
    out_dir = os.path.join(WORK_DIR, job_id)
    os.makedirs(out_dir, exist_ok=True)
    with lock:
        jobs[job_id] = {
            "status": "starting",
            "percent": None,
            "stage": "Preparando…",
            "created": time.time(),
            "dir": out_dir,
            "path": None,
            "name": None,
            "meta": None,
            "error": None,
        }
    ensure_cleanup_thread()
    threading.Thread(target=run_download, args=(job_id, url, mode, quality), daemon=True).start()
    return jsonify(id=job_id)


@app.get("/api/status/<job_id>")
def status(job_id):
    with lock:
        job = jobs.get(job_id)
        if not job:
            return jsonify(error="Descarga expirada o no encontrada."), 404
        return jsonify(
            status=job["status"],
            percent=job["percent"],
            stage=job["stage"],
            meta=job["meta"],
            error=job["error"],
        )


@app.get("/file/<job_id>")
def get_file(job_id):
    with lock:
        job = jobs.get(job_id)
        if not job or job["status"] != "done" or not job["path"] or not os.path.exists(job["path"]):
            abort(404)
        path, name = job["path"], job["name"]
    return send_file(path, as_attachment=True, download_name=name)


PAGE = r"""<!DOCTYPE html>
<html lang="es"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#0d0d0f">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="Descargador">
<link rel="icon" type="image/svg+xml" href="/icon.svg">
<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png">
<link rel="manifest" href="/manifest.json">
<title>Descargador</title>
<style>
*{box-sizing:border-box}
body{margin:0;min-height:100dvh;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;
background:#0d0d0f;color:#f4f4f5;display:flex;justify-content:center;padding:36px 16px 28px}
main{width:100%;max-width:440px;display:flex;flex-direction:column;gap:14px}
header{margin-bottom:4px}
h1{font-size:1.45rem;font-weight:700;letter-spacing:-0.02em;margin:0}
.sub{font-size:.82rem;color:#8b8b96;margin-top:4px}
.input-wrap{position:relative;background:#17171a;border:1px solid #27272c;border-radius:14px;
transition:border-color .15s}
.input-wrap:focus-within{border-color:#52525b}
textarea{width:100%;min-height:84px;padding:14px;font:inherit;font-size:16px;line-height:1.4;
border:0;background:transparent;color:#f4f4f5;resize:vertical;outline:0;display:block}
textarea::placeholder{color:#666670}
.clip-btn{display:none;position:absolute;top:10px;right:10px;padding:6px 10px;font-size:.78rem;font-weight:600;
border:1px solid #2f2f36;border-radius:8px;background:#1f1f24;color:#d4d4d8;cursor:pointer;
width:auto;transition:background .15s}
.clip-btn:active{background:#2a2a31}
.seg{display:flex;gap:6px;padding:4px;background:#17171a;border:1px solid #27272c;border-radius:12px}
.seg label{flex:1;text-align:center;padding:10px 8px;border-radius:9px;font-size:.92rem;font-weight:500;
color:#8b8b96;cursor:pointer;user-select:none;transition:background .15s,color .15s}
.seg input{display:none}
.seg label:has(input:checked){background:#27272c;color:#f4f4f5}
.qual{display:flex;gap:6px;justify-content:center}
.qual label{flex:1;text-align:center;padding:7px 8px;border-radius:999px;font-size:.82rem;font-weight:500;
background:#17171a;border:1px solid #27272c;color:#8b8b96;cursor:pointer;user-select:none;
transition:border-color .15s,color .15s,background .15s}
.qual input{display:none}
.qual label:has(input:checked){border-color:#52525b;background:#1f1f24;color:#f4f4f5}
#go{position:relative;overflow:hidden;width:100%;padding:15px;font-size:1rem;font-weight:650;
border:0;border-radius:12px;background:#f4f4f5;color:#0d0d0f;cursor:pointer;transition:opacity .15s,background .15s}
#go:disabled{cursor:default;background:#1f1f24;color:#f4f4f5;border:1px solid #2f2f36}
#goFill{position:absolute;inset:0 auto 0 0;width:0%;background:#3f3f46;transition:width .25s ease;pointer-events:none}
#goText{position:relative;z-index:1}
.err{display:none;padding:12px 14px;border-radius:12px;background:#261317;border:1px solid #4c1d24;
color:#fda4af;font-size:.88rem;line-height:1.4;word-break:break-word}
.card{display:none;padding:14px;border-radius:14px;background:#17171a;border:1px solid #27272c;
flex-direction:column;gap:12px}
.card img{width:100%;max-height:280px;object-fit:contain;border-radius:10px;background:#0a0a0c;display:none}
.meta-top{font-size:.8rem;color:#8b8b96;display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.title{font-size:.96rem;font-weight:600;line-height:1.35;color:#f4f4f5;word-break:break-word}
.author{font-size:.82rem;color:#8b8b96;margin-top:2px}
a.btn{display:block;text-align:center;padding:13px;border-radius:10px;background:#10b981;
color:#052e1e;font-weight:700;text-decoration:none;font-size:.95rem}
footer{margin-top:10px;text-align:center;font-size:.76rem;color:#666670}
.qr-toggle{background:none;border:0;color:#8b8b96;font:inherit;padding:0;cursor:pointer;
text-decoration:underline;text-underline-offset:2px;display:none}
.qr-toggle:hover{color:#f4f4f5}
.qr-box{display:none;flex-direction:column;align-items:center;gap:10px;padding:16px;
border-radius:14px;background:#17171a;border:1px solid #27272c}
.qr-box img{width:180px;height:180px;border-radius:10px;background:#fff;padding:6px;display:block}
.qr-url{font-size:.82rem;color:#a1a1aa;font-family:ui-monospace,SFMono-Regular,Consolas,monospace;
word-break:break-all;text-align:center}
</style></head><body><main>
<header>
 <h1>Descargador</h1>
 <div class="sub">YouTube · TikTok · Instagram · X · y más</div>
</header>
<div class="input-wrap">
 <textarea id="url" rows="2" placeholder="Toca aquí y pega el enlace…"></textarea>
 <button type="button" class="clip-btn" id="clipBtn">Pegar</button>
</div>
<div class="seg">
 <label><input type="radio" name="mode" value="video" checked>Video</label>
 <label><input type="radio" name="mode" value="audio">Audio (MP3)</label>
</div>
<div class="qual" id="qualRow">
 <label><input type="radio" name="quality" value="720">720p</label>
 <label><input type="radio" name="quality" value="1080" checked>1080p</label>
 <label><input type="radio" name="quality" value="max">Máx</label>
</div>
<button type="button" id="go"><span id="goFill"></span><span id="goText">Descargar</span></button>
<div class="err" id="err"></div>
<div class="card" id="card">
 <img id="thumb" referrerpolicy="no-referrer" alt="">
 <div>
  <div class="meta-top" id="metaTop"></div>
  <div class="title" id="title"></div>
  <div class="author" id="author"></div>
 </div>
 <a class="btn" id="dl" href="#">Guardar archivo</a>
</div>
<footer>Servidor local · los archivos se borran a los 15 min<span id="qrSep" style="display:none"> · </span><button type="button" class="qr-toggle" id="qrToggle">Ver QR</button></footer>
<div class="qr-box" id="qrBox">
 <img id="qrImg" alt="QR">
 <div class="qr-url" id="qrUrl"></div>
</div>
</main><script>
const $=id=>document.getElementById(id);
let busy=false;

const canPaste=!!(window.isSecureContext&&navigator.clipboard&&navigator.clipboard.readText);

function updateClipBtn(){
 const hasText=!!$('url').value.trim();
 if(hasText){
  $('clipBtn').textContent='Limpiar';
  $('clipBtn').style.display='block';
  $('url').style.paddingRight='78px';
 }else if(canPaste){
  $('clipBtn').textContent='Pegar';
  $('clipBtn').style.display='block';
  $('url').style.paddingRight='78px';
 }else{
  $('clipBtn').style.display='none';
  $('url').style.paddingRight='14px';
 }
}
function showErr(msg){
 $('err').textContent=msg;
 $('err').style.display=msg?'block':'none';
}
function setBtn(text,pct,disabled){
 $('goText').textContent=text;
 $('goFill').style.width=(pct!=null?pct:0)+'%';
 $('go').disabled=disabled;
}
function syncMode(){
 const isVideo=document.querySelector('input[name=mode]:checked').value==='video';
 $('qualRow').style.display=isVideo?'flex':'none';
}

document.querySelectorAll('input[name=mode]').forEach(el=>el.addEventListener('change',syncMode));
$('url').addEventListener('input',updateClipBtn);
$('url').addEventListener('keydown',e=>{
 if(e.key==='Enter'&&!e.shiftKey){e.preventDefault();startDownload();}
});

$('clipBtn').onclick=async()=>{
 if($('url').value.trim()){
  $('url').value='';
  showErr('');
  $('card').style.display='none';
  updateClipBtn();
  $('url').focus();
  return;
 }
 try{
  const t=await navigator.clipboard.readText();
  if(t){
   $('url').value=t.trim();
   updateClipBtn();
  }
 }catch(_){
  $('url').focus();
 }
};

function sleep(ms){return new Promise(r=>setTimeout(r,ms));}

async function startDownload(){
 if(busy) return;
 const url=$('url').value.trim();
 if(!url){$('url').focus();return;}
 const mode=document.querySelector('input[name=mode]:checked').value;
 const quality=document.querySelector('input[name=quality]:checked').value;

 busy=true;
 showErr('');
 $('card').style.display='none';
 setBtn('Preparando…',null,true);

 try{
  const r=await fetch('/api/start',{
   method:'POST',
   headers:{'Content-Type':'application/json'},
   body:JSON.stringify({url,mode,quality})
  });
  const d=await r.json();
  if(!r.ok) throw new Error(d.error||'Error al iniciar la descarga.');
  const id=d.id;

  while(true){
   await sleep(500);
   const sr=await fetch('/api/status/'+id);
   const sd=await sr.json();
   if(!sr.ok) throw new Error(sd.error||'No se pudo consultar el estado.');
   if(sd.status==='error') throw new Error(sd.error||'Error al descargar.');
   if(sd.status==='done'){
    const m=sd.meta||{};
    const thumb=$('thumb');
    thumb.onerror=()=>{thumb.style.display='none';};
    if(m.thumbnail){thumb.src=m.thumbnail;thumb.style.display='block';}
    else{thumb.removeAttribute('src');thumb.style.display='none';}
    $('metaTop').textContent=[m.platform,m.quality_label,m.duration,m.size_mb?m.size_mb+' MB':''].filter(Boolean).join(' · ');
    $('title').textContent=m.title||'';
    $('author').textContent=m.author||'';
    $('author').style.display=m.author?'block':'none';
    $('dl').href='/file/'+id;
    $('card').style.display='flex';
    window.location.href='/file/'+id;
    break;
   }
   setBtn(sd.stage||'Descargando…',sd.percent,true);
  }
 }catch(e){
  showErr(e.message||'Error inesperado.');
 }finally{
  busy=false;
  setBtn('Descargar',null,false);
 }
}

$('go').onclick=startDownload;
$('qrToggle').onclick=()=>{
 const box=$('qrBox');
 const open=box.style.display==='flex';
 box.style.display=open?'none':'flex';
 $('qrToggle').textContent=open?'Ver QR':'Ocultar QR';
};
fetch('/api/info').then(r=>r.ok?r.json():null).then(d=>{
 if(d&&d.has_qr){
  $('qrImg').src='/qr.svg';
  $('qrUrl').textContent=d.url||'';
  $('qrSep').style.display='inline';
  $('qrToggle').style.display='inline';
 }
}).catch(()=>{});
const prefillUrl=new URLSearchParams(location.search).get('url');
if(prefillUrl) $('url').value=prefillUrl.trim();
updateClipBtn();
syncMode();
</script></body></html>"""


def lan_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


def server_url():
    return PUBLIC_URL or f"http://{lan_ip()}:{PORT}"


LOGIN_PAGE = r"""<!DOCTYPE html>
<html lang="es"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#0d0d0f">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="Descargador">
<link rel="icon" type="image/svg+xml" href="/icon.svg">
<link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png">
<link rel="manifest" href="/manifest.json">
<title>Acceso · Descargador</title>
<style>
*{box-sizing:border-box}
body{margin:0;min-height:100dvh;font-family:system-ui,-apple-system,Segoe UI,Roboto,sans-serif;
background:#0d0d0f;color:#f4f4f5;display:flex;align-items:center;justify-content:center;padding:24px 16px}
form{width:100%;max-width:340px;background:#17171a;border:1px solid #27272c;border-radius:16px;
padding:22px;display:flex;flex-direction:column;gap:14px}
h1{font-size:1.25rem;font-weight:700;letter-spacing:-0.02em;margin:0;text-align:center}
.sub{font-size:.82rem;color:#8b8b96;text-align:center;margin-top:-8px}
input[type=password]{width:100%;padding:14px;font-size:18px;letter-spacing:.18em;text-align:center;
border-radius:12px;border:1px solid #27272c;background:#0d0d0f;color:#f4f4f5;outline:0}
input[type=password]:focus{border-color:#52525b}
button{width:100%;padding:14px;font-size:1rem;font-weight:650;border:0;border-radius:12px;
background:#f4f4f5;color:#0d0d0f;cursor:pointer}
.err{padding:10px 12px;border-radius:10px;background:#261317;border:1px solid #4c1d24;
color:#fda4af;font-size:.85rem;text-align:center}
</style></head><body>
<form method="post" action="/login">
 <h1>Descargador</h1>
 <div class="sub">Introduce el PIN de acceso</div>
 <input type="hidden" name="next" value="__NEXT__">
 <input type="password" name="pin" inputmode="numeric" autocomplete="current-password" placeholder="PIN" autofocus required>
 __ERROR__
 <button type="submit">Entrar</button>
</form>
</body></html>"""


def port_in_use(port):
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.3)
        try:
            s.connect(("127.0.0.1", port))
            return True
        except OSError:
            return False


def render_terminal_qr(url):
    if segno is None:
        return ""
    qr = segno.make(url, error="l")
    border = 2
    matrix = [[not bool(cell) for cell in row] for row in qr.matrix]
    width = len(matrix[0]) + border * 2
    pad_row = [True] * width
    grid = [pad_row] * border + [[True] * border + r + [True] * border for r in matrix] + [pad_row] * border
    blocks = {
        (True, True): "\u2588",
        (True, False): "\u2580",
        (False, True): "\u2584",
        (False, False): " ",
    }
    lines = []
    for y in range(0, len(grid), 2):
        top = grid[y]
        bot = grid[y + 1] if y + 1 < len(grid) else pad_row
        lines.append("  " + "".join(blocks[(top[x], bot[x])] for x in range(width)))
    return "\n".join(lines)


if __name__ == "__main__":
    url = server_url()
    qr_text = render_terminal_qr(url) if sys.stdout.isatty() else ""
    if port_in_use(PORT):
        print(f"\n  El descargador ya esta ejecutandose en:  {url}", flush=True)
        print("  Para detenerlo o reiniciarlo, usa detener.bat\n", flush=True)
        if qr_text:
            print(qr_text + "\n", flush=True)
        sys.exit(0)
    cleanup_stale_dirs()
    threading.Thread(target=cleanup_loop, daemon=True).start()
    print(f"\n  Abre esto en tu telefono:  {url}", flush=True)
    print(f"  FFmpeg: {FFMPEG_DIR or 'NO ENCONTRADO'}", flush=True)
    print(f"  Cookies: {'activas' if COOKIES_FILE else 'no configuradas'}", flush=True)
    if qr_text:
        print("\n" + qr_text, flush=True)
    print("", flush=True)
    app.run(host="0.0.0.0", port=PORT, threaded=True)
