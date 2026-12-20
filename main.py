#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import os
import re
import io
import sys
import json
import time
import uuid
import signal
import random
import socket
import base64
import hashlib
import inspect
import threading
from collections import deque
from contextlib import asynccontextmanager
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from typing import Optional

# Embedded environment configuration (no external env vars required)
os.environ["PANEL_TOKEN"] = "KENG"
os.environ["DATA_DIR"] = "/data" if os.path.isdir("/data") else "./data"
os.environ["SOCKET_POOL"] = "1"
os.environ["WS_WORKER_RECYCLE_SEC"] = "3600"
os.environ["UVICORN_BACKLOG"] = "2048"
os.environ["UVICORN_LIMIT_CONCURRENCY"] = "256"

import psutil
import requests
import uvicorn
from fastapi import FastAPI, Header, HTTPException, Request
from fastapi.responses import HTMLResponse, JSONResponse
from instagrapi import Client
from instagrapi.exceptions import BadPassword, ClientNeedsUpgradeError, TwoFactorRequired
from pydantic import BaseModel

try:
    from igrapiweb import make_ig_web_socket
    IGRAPIWEB_AVAILABLE = True
except Exception:
    make_ig_web_socket = None
    IGRAPIWEB_AVAILABLE = False

try:
    from PIL import Image
    PIL_AVAILABLE = True
except Exception:
    Image = None
    PIL_AVAILABLE = False

# ======================== CONFIG ========================

PORT = 8080
PANEL_TOKEN = "KENG"

IG_APP_VERSION = "355.0.0.47.96"
IG_VERSION_CODE = "656018442"
IG_USER_AGENT = (
    f"Instagram {IG_APP_VERSION} Android (34/14; 480dpi; 1080x2400; samsung; SM-S918B; dm3q; qcom; en_US; {IG_VERSION_CODE})"
)

DATA_DIR = os.environ["DATA_DIR"]
os.makedirs(DATA_DIR, exist_ok=True)
ACCOUNTS_FILE = os.path.join(DATA_DIR, "accounts.json")
TEMPLATE_FILE = os.path.join(DATA_DIR, "template.json")
WS_SESSIONS_FILE = os.path.join(DATA_DIR, "ws_sessions.json")
STICKER_SESSIONS_FILE = os.path.join(DATA_DIR, "sticker_sessions.json")
NC_SESSIONS_FILE = os.path.join(DATA_DIR, "nc_sessions.json")
STICKER_DIR = os.path.join(DATA_DIR, "stickers")
os.makedirs(STICKER_DIR, exist_ok=True)

DEFAULT_SINGLE_LINE_TEMPLATE = "<{TARGET}> Kɪ Mᴀᴀ Mᴏᴛɪ !< Gᴀɴᴅ Wᴀʟɪ> Rᴀɴᴅ!> <😎>"
DEFAULT_GROUP_TITLE_TEMPLATE = "{TARGET} <⚡️>"
LINE_GAPS_AFTER = [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 1]

EMOJI_POOL = [
    "😎", "🦊", "🐉", "🦅", "🦂", "🦈", "🐺", "🦁",
    "☄️", "💥", "🗡️", "🛡️", "👑", "💎", "🎯", "🧨",
]

SUBTLE_LINK_SLUGS = [
    "r", "x", "q", "v", "k", "m", "n", "t",
]

WS_EMOJI_POOL = [
    "😎", "🦁", "🐯", "🐺", "🦊", "🐉", "🦅", "🦉", "🦇", "🦈", "🐊", "🦂",
    "🕷️", "🐍", "🦖", "☄️", "💥", "🔥", "🌪️", "🌊", "❄️", "💎", "👑", "🗡️",
    "🛡️", "🎯", "🧨", "🚀",
]
WS_GC_EMOJI = "⚡️"
WS_FOOTER = "\n\n\n\nScript by - ρ 𝕣 ꪜ 𝕣 अब्बू ☽"

WS_UA_POOL = [
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1",
    "Mozilla/5.0 (iPhone; CPU iPhone OS 16_6 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/16.6 Mobile/15E148 Safari/604.1",
    "Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Linux; Android 12; V2148A) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/119.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Linux; Android 13; CPH2451) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.3 Safari/605.1.15",
]

# Exact UA strings from the working invite-link script (inviation_link.py) — kept separate
# from WS_UA_POOL above since that pool is for igrapiweb sockets, a different request path.
INVITE_WEB_UA = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
)
INVITE_MOBILE_UA = (
    "Instagram 449.0.0.52.84 Android (34/14; 480dpi; 1344x2992; "
    "Google/google; Pixel 8 Pro; husky; husky; en_US; 1079242191)"
)

socket.setdefaulttimeout(8)

WS_ROTATE_MIN = 1800
WS_ROTATE_MAX = 5400
WS_HEALTH_CHECK_MIN = 300
WS_HEALTH_CHECK_MAX = 600
WS_WORKER_RECYCLE_SEC = 3600

MIN_SAFE_ADD_COOLDOWN = 20.0
RENAME_PER_THREAD_GAP_SEC = 4.0

WS_SOCKET_POOL = 1

_MWS_PARAMS = set()
if IGRAPIWEB_AVAILABLE and make_ig_web_socket is not None:
    try:
        _MWS_PARAMS = set(inspect.signature(make_ig_web_socket).parameters.keys())
    except Exception:
        _MWS_PARAMS = set()

MAX_RETRIES = 5

active_tasks: dict = {}
multi_gc_jobs: dict = {}
forward_jobs: dict = {}
group_creator_jobs: dict = {}
ws_sessions: dict = {}
sticker_sessions: dict = {}
nc_sessions: dict = {}
client_cache: dict = {}
pending_2fa: dict = {}
tasks_lock = threading.Lock()
ws_lock = threading.Lock()
sticker_lock = threading.Lock()
nc_lock = threading.Lock()
store_lock = threading.Lock()
logs_lock = threading.Lock()
PANEL_LOGS = deque(maxlen=400)
GLOBAL_MESSAGES_SENT = 0
BOT_START_TIME = datetime.now()

_accounts_cache: Optional[dict] = None
_template_cache: Optional[dict] = None


def append_panel_log(source: str, message: str):
    ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    entry = f"[{ts}] [{source}] {message}"
    with logs_lock:
        PANEL_LOGS.append(entry)
    print(entry, flush=True)


def _handle_exit_signal(signum, frame):
    append_panel_log("SYS", f"Received signal {signum}, exiting immediately...")
    os._exit(0)


signal.signal(signal.SIGTERM, _handle_exit_signal)
signal.signal(signal.SIGINT, _handle_exit_signal)


# ======================== AUTH HELPER ========================

def verify_auth(x_panel_token: Optional[str] = None, token_query: Optional[str] = None):
    if not PANEL_TOKEN:
        return
    provided = (x_panel_token or token_query or "").strip()
    if provided != PANEL_TOKEN:
        raise HTTPException(status_code=401, detail="Unauthorized: invalid or missing panel token")


# ======================== PERSISTENCE ========================

def load_saved_accounts() -> dict:
    global _accounts_cache
    if _accounts_cache is not None:
        return dict(_accounts_cache)
    with store_lock:
        if _accounts_cache is not None:
            return dict(_accounts_cache)
        if not os.path.exists(ACCOUNTS_FILE):
            _accounts_cache = {}
            return {}
        try:
            with open(ACCOUNTS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            _accounts_cache = data if isinstance(data, dict) else {}
        except Exception:
            _accounts_cache = {}
        return dict(_accounts_cache)


def register_saved_account(username: str, ig_user_id=None, auth_method: str = "password"):
    global _accounts_cache
    with store_lock:
        accounts = {}
        if os.path.exists(ACCOUNTS_FILE):
            try:
                with open(ACCOUNTS_FILE, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                    if isinstance(loaded, dict):
                        accounts = loaded
            except Exception:
                accounts = {}

        prev = accounts.get(username, {})
        accounts[username] = {
            "username": username,
            "ig_user_id": str(ig_user_id) if ig_user_id is not None else prev.get("ig_user_id"),
            "auth_method": auth_method,
            "session_id": prev.get("session_id") or "",
            "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        }
        with open(ACCOUNTS_FILE, "w", encoding="utf-8") as f:
            json.dump(accounts, f, indent=2)
        _accounts_cache = dict(accounts)


def delete_saved_account(username: str):
    global _accounts_cache
    with store_lock:
        if os.path.exists(ACCOUNTS_FILE):
            try:
                with open(ACCOUNTS_FILE, "r", encoding="utf-8") as f:
                    accounts = json.load(f)
                if isinstance(accounts, dict) and username in accounts:
                    del accounts[username]
                    with open(ACCOUNTS_FILE, "w", encoding="utf-8") as f:
                        json.dump(accounts, f, indent=2)
                    _accounts_cache = dict(accounts)
            except Exception:
                pass
        session_path = os.path.join(DATA_DIR, f"ig_{username}.json")
        if os.path.exists(session_path):
            try:
                os.remove(session_path)
            except Exception:
                pass
    client_cache.pop(username, None)


def _read_template_payload() -> dict:
    global _template_cache
    if _template_cache is not None:
        return dict(_template_cache)
    if os.path.exists(TEMPLATE_FILE):
        try:
            with open(TEMPLATE_FILE, "r", encoding="utf-8") as f:
                payload = json.load(f)
            if isinstance(payload, dict):
                _template_cache = dict(payload)
                return payload
        except Exception:
            pass
    _template_cache = {}
    return {}


def get_active_single_line_template() -> str:
    payload = _read_template_payload()
    tpl = payload.get("template")
    if isinstance(tpl, str) and tpl.strip():
        lines = [ln.strip() for ln in tpl.splitlines() if ln.strip()]
        if lines:
            return lines[0]
    return DEFAULT_SINGLE_LINE_TEMPLATE


def get_active_group_title_template() -> str:
    payload = _read_template_payload()
    gt = payload.get("group_title_template")
    if isinstance(gt, str) and gt.strip():
        return gt.strip()
    return DEFAULT_GROUP_TITLE_TEMPLATE


def set_active_template(tpl: str, group_title_template: Optional[str] = None):
    global _template_cache
    lines = [ln.strip() for ln in tpl.splitlines() if ln.strip()]
    if not lines:
        raise ValueError("Template cannot be empty.")
    single_line = lines[0]
    with store_lock:
        existing = _read_template_payload()
        gt = (
            group_title_template.strip()
            if isinstance(group_title_template, str) and group_title_template.strip()
            else existing.get("group_title_template") or DEFAULT_GROUP_TITLE_TEMPLATE
        )
        new_payload = {
            "template": single_line,
            "group_title_template": gt,
            "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        }
        with open(TEMPLATE_FILE, "w", encoding="utf-8") as f:
            json.dump(new_payload, f, indent=2)
        _template_cache = dict(new_payload)


def reset_active_template():
    global _template_cache
    with store_lock:
        if os.path.exists(TEMPLATE_FILE):
            try:
                os.remove(TEMPLATE_FILE)
            except Exception:
                pass
        _template_cache = {}


def save_ws_sessions_disk():
    with ws_lock:
        payload = {uid: dict(w.data) for uid, w in ws_sessions.items()}
    with store_lock:
        try:
            with open(WS_SESSIONS_FILE, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
        except Exception as exc:
            append_panel_log("WS", f"Disk save error: {exc}")


def load_ws_sessions_disk() -> dict:
    with store_lock:
        if not os.path.exists(WS_SESSIONS_FILE):
            return {}
        try:
            with open(WS_SESSIONS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}


def save_sticker_sessions_disk():
    with sticker_lock:
        payload = {uid: dict(w.data) for uid, w in sticker_sessions.items()}
    with store_lock:
        try:
            with open(STICKER_SESSIONS_FILE, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
        except Exception as exc:
            append_panel_log("Sticker", f"Disk save error: {exc}")


def load_sticker_sessions_disk() -> dict:
    with store_lock:
        if not os.path.exists(STICKER_SESSIONS_FILE):
            return {}
        try:
            with open(STICKER_SESSIONS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}


def save_nc_sessions_disk():
    with nc_lock:
        payload = {uid: dict(w.data) for uid, w in nc_sessions.items()}
    with store_lock:
        try:
            with open(NC_SESSIONS_FILE, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
        except Exception as exc:
            append_panel_log("NC", f"Disk save error: {exc}")


def load_nc_sessions_disk() -> dict:
    with store_lock:
        if not os.path.exists(NC_SESSIONS_FILE):
            return {}
        try:
            with open(NC_SESSIONS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}


def convert_image_to_sticker(raw_bytes: bytes, uid: str) -> str:
    """Pad/resize an uploaded image onto a transparent square canvas (a 'sticker' look)
    and save it as a PNG under STICKER_DIR. Returns the saved file's path."""
    if not PIL_AVAILABLE:
        raise RuntimeError("Pillow (PIL) is not installed in this environment.")
    img = Image.open(io.BytesIO(raw_bytes))
    img = img.convert("RGBA")
    size = 512
    img.thumbnail((size, size), Image.LANCZOS)
    canvas = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    x = (size - img.width) // 2
    y = (size - img.height) // 2
    canvas.paste(img, (x, y), img)
    out_path = os.path.join(STICKER_DIR, f"{uid}.png")
    canvas.save(out_path, format="PNG")
    return out_path


def render_single_line_with_random_emoji(base_line: str, target_name: str) -> str:
    chosen_emoji = random.choice(EMOJI_POOL)
    rendered = base_line.replace("{TARGET}", target_name).replace("{EMOJI}", chosen_emoji)
    if "<😎>" in rendered:
        return rendered.replace("<😎>", f"<{chosen_emoji}>")
    if "-🌒-" in rendered:
        return rendered.replace("-🌒-", f"<{chosen_emoji}>")
    if re.search(r"![^!\s]+!\s*$", rendered):
        return re.sub(r"![^!\s]+!(\s*)$", f"<{chosen_emoji}>\\1", rendered)
    if re.search(r"<[^<>\s]+>\s*$", rendered):
        return re.sub(r"<[^<>\s]+>(\s*)$", f"<{chosen_emoji}>\\1", rendered)
    if re.search(r"-[^\s-]+-\s*$", rendered):
        return re.sub(r"-[^\s-]+-(\s*)$", f"<{chosen_emoji}>\\1", rendered)
    return f"{rendered} <{chosen_emoji}>"


def format_nc_title(base_title: str) -> str:
    cleaned = re.sub(r"\s*(?:!+\s*[^\s!<>]+\s*!+|<\s*[^\s<>]+\s*>)\s*$", "", base_title.strip()).strip()
    if not cleaned:
        cleaned = base_title.strip() or "GC"
    return f"{cleaned} <{WS_GC_EMOJI}>"[:75]


def build_expanded_message(single_line_template: str, target_name: str) -> str:
    parts = []
    for idx, newlines_after in enumerate(LINE_GAPS_AFTER):
        parts.append(render_single_line_with_random_emoji(single_line_template, target_name))
        if idx < len(LINE_GAPS_AFTER) - 1:
            parts.append("\n" * newlines_after)
    return "".join(parts)


def make_subtle_z_link() -> str:
    slug = random.choice(SUBTLE_LINK_SLUGS)
    suffix = uuid.uuid4().hex[:3]
    return f"https://z.in/{slug}{suffix}"


# ======================== IG HELPERS ========================

def make_ig_client() -> Client:
    cl = Client()
    cl.delay_range = [0, 0]
    try:
        if IG_APP_VERSION:
            cl.set_app_version(IG_APP_VERSION)
    except Exception:
        pass
    try:
        if IG_USER_AGENT:
            cl.set_user_agent(IG_USER_AGENT)
    except Exception:
        pass
    if IG_VERSION_CODE:
        try:
            cl.version_code = IG_VERSION_CODE
        except Exception:
            pass
    return cl


def clean_session_id(raw: str) -> str:
    val = raw.strip().strip('"').strip("'")
    if "sessionid=" in val:
        val = val.split("sessionid=", 1)[1].split(";", 1)[0].strip()
    return val


def format_session_id_label(sid: str) -> str:
    clean = clean_session_id(sid)
    if len(clean) <= 14:
        return clean or "session"
    return f"{clean[:8]}...{clean[-4:]}"


def resolve_username(client: Client, fallback: str = "") -> str:
    if fallback:
        return fallback.strip().lstrip("@")
    u = getattr(client, "username", None)
    if isinstance(u, str) and u.strip():
        return u.strip().lstrip("@")
    try:
        info = client.account_info()
        if getattr(info, "username", None):
            return str(info.username).strip().lstrip("@")
    except Exception:
        pass
    return f"user_{getattr(client, 'user_id', 'session')}"


def save_session(client: Client, username: str, auth_method: str, session_id: Optional[str] = None):
    global _accounts_cache
    session_path = os.path.join(DATA_DIR, f"ig_{username}.json")
    client.dump_settings(session_path)
    register_saved_account(username, getattr(client, "user_id", None), auth_method=auth_method)
    sid_val = clean_session_id(session_id or getattr(client, "sessionid", "") or "")
    if sid_val:
        with store_lock:
            acc_map = load_saved_accounts()
            if username in acc_map:
                acc_map[username]["session_id"] = sid_val
                try:
                    with open(ACCOUNTS_FILE, "w", encoding="utf-8") as f:
                        json.dump(acc_map, f, indent=2)
                    _accounts_cache = dict(acc_map)
                except Exception:
                    pass
    client_cache[username] = client


def resolve_account_name_for_session(session_id: str) -> Optional[str]:
    sid = clean_session_id(session_id or "")
    if not sid:
        return None
    accs = load_saved_accounts()
    for uname, meta in accs.items():
        if isinstance(meta, dict) and clean_session_id(meta.get("session_id") or "") == sid:
            return f"@{uname}"
    # Check instagrapi dumped settings files if session_id matches
    try:
        for fn in os.listdir(DATA_DIR):
            if fn.startswith("ig_") and fn.endswith(".json"):
                uname_part = fn[3:-5]
                p = os.path.join(DATA_DIR, fn)
                with open(p, "r", encoding="utf-8") as f:
                    raw_txt = f.read()
                if sid in raw_txt:
                    return f"@{uname_part}"
    except Exception:
        pass
    # Fallback via lightweight Instagram profile lookup using sessionid
    try:
        resp = requests.get(
            "https://www.instagram.com/api/v1/accounts/current_user/?edit=true",
            headers={
                "User-Agent": random.choice(WS_UA_POOL),
                "X-IG-App-ID": "936619743392459",
            },
            cookies={"sessionid": sid},
            timeout=6,
        )
        if resp.status_code == 200:
            u = ((resp.json() or {}).get("user") or {}).get("username")
            if u:
                acct_label = f"@{str(u).strip().lstrip('@')}"
                register_saved_account(str(u).strip().lstrip("@"), ((resp.json() or {}).get("user") or {}).get("pk"), auth_method="sessionid")
                return acct_label
    except Exception:
        pass
    return None


def get_or_resume_client(username: str) -> Client:
    if username in client_cache:
        return client_cache[username]
    session_path = os.path.join(DATA_DIR, f"ig_{username}.json")
    if not os.path.exists(session_path):
        raise RuntimeError(f"Saved session for @{username} not found.")
    cl = make_ig_client()
    cl.load_settings(session_path)
    cl.account_info()
    cl.dump_settings(session_path)
    client_cache[username] = cl
    return cl


def list_threads(client: Client):
    threads = client.direct_threads(amount=30)
    out = []
    for t in threads:
        tid_str = str(t.id).strip()
        if getattr(t, "thread_title", None):
            title = str(t.thread_title)
        elif getattr(t, "users", None):
            names = [u.username for u in t.users if getattr(u, "username", None)]
            title = ", ".join(names) if names else "Direct Chat"
        else:
            title = "Thread"
        is_group = bool(getattr(t, "is_group", False))
        tag = "GC" if is_group else "DM"
        out.append({
            "id": tid_str,
            "is_group": is_group,
            "title": title,
            "label": f"[{tag}] {title[:32]}",
        })
    return out


def _extract_threads_from_web_json(obj, acc: list, seen: set):
    if isinstance(obj, dict):
        tid = obj.get("thread_id") or obj.get("id")
        if tid and str(tid).strip().isdigit():
            s_tid = str(tid).strip()
            has_thread_shape = any(
                k in obj for k in ("thread_title", "users", "items", "last_permanent_item", "is_group")
            )
            if has_thread_shape and s_tid not in seen:
                seen.add(s_tid)
                is_group = bool(obj.get("is_group", False))
                title = str(obj.get("thread_title") or "").strip()
                if not title and isinstance(obj.get("users"), list):
                    names = [
                        str(u.get("username") or u.get("full_name") or "").strip()
                        for u in obj["users"]
                        if isinstance(u, dict) and (u.get("username") or u.get("full_name"))
                    ]
                    title = ", ".join(names) if names else ("Group Chat" if is_group else "Direct Chat")
                if not title:
                    title = "Group Chat" if is_group else "Direct Chat"
                tag = "GC" if is_group else "DM"
                acc.append({
                    "id": s_tid,
                    "is_group": is_group,
                    "title": title,
                    "label": f"[{tag}] {title[:32]}",
                })
        for v in obj.values():
            _extract_threads_from_web_json(v, acc, seen)
    elif isinstance(obj, list):
        for item in obj:
            _extract_threads_from_web_json(item, acc, seen)


def fetch_threads_via_sessionid(session_id: str, ua: Optional[str] = None) -> list[dict]:
    sid = clean_session_id(session_id)
    if not sid:
        raise RuntimeError("Missing session ID.")

    headers = {
        "User-Agent": ua or random.choice(WS_UA_POOL),
        "X-IG-App-ID": "936619743392459",
        "Accept": "application/json, text/plain, */*",
        "Referer": "https://www.instagram.com/direct/inbox/",
    }
    cookies = {"sessionid": sid}

    if IGRAPIWEB_AVAILABLE and make_ig_web_socket is not None:
        sock = None
        try:
            sock = make_ig_web_socket(sessionid=sid, user_agent=headers["User-Agent"])
            for method_name in ("get_inbox", "direct_threads", "fetch_threads", "list_threads"):
                fn = getattr(sock, method_name, None)
                if callable(fn):
                    res = fn()
                    found = []
                    _extract_threads_from_web_json(res, found, set())
                    if found:
                        return found[:30]
        except Exception:
            pass
        finally:
            if sock is not None:
                try:
                    sock.disconnect()
                except Exception:
                    pass

    last_err = None
    for url in (
        "https://www.instagram.com/api/v1/direct_v2/inbox/?persistentBadging=true&folder=&limit=30",
        "https://i.instagram.com/api/v1/direct_v2/inbox/?persistentBadging=true&folder=&limit=30",
    ):
        try:
            resp = requests.get(url, headers=headers, cookies=cookies, timeout=10)
            if resp.status_code == 200:
                data = resp.json()
                found = []
                _extract_threads_from_web_json(data, found, set())
                if found:
                    return found[:30]
            last_err = f"HTTP {resp.status_code}"
        except Exception as exc:
            last_err = str(exc)[:100]

    raise RuntimeError(f"Could not fetch chats from session ID ({last_err or 'empty inbox'}).")


def parse_thread_ids(raw_ids) -> list[str]:
    if not raw_ids:
        return []
    result = []
    for item in raw_ids:
        s = str(item).strip()
        if s.isdigit() and s not in result:
            result.append(s)
    return result


def parse_usernames(raw_usernames: Optional[list]) -> list[str]:
    if not raw_usernames:
        return []
    out = []
    for item in raw_usernames:
        clean = str(item).strip().lstrip("@").lower()
        if clean and clean not in out:
            out.append(clean)
    return out


def get_csrf_token(cl: Client) -> str:
    """Pull csrftoken out of the client's cookie jar. Ported from gcmaker.py."""
    for jar in (
        getattr(cl.private, "cookies", None),
        getattr(cl, "cookie_jar", None),
    ):
        if jar is None:
            continue
        try:
            val = jar.get("csrftoken")
            if val:
                return str(val)
        except Exception:
            pass
        try:
            for c in jar:
                if getattr(c, "name", "") == "csrftoken" and getattr(c, "value", ""):
                    return str(c.value)
        except Exception:
            pass
    return ""


def resolve_user_id_with_fallback(cl: Client, username: str) -> str:
    """Resolve a username to a numeric user id, with a web_profile_info fallback for
    usernames the primary lookup fails on. Ported from gcmaker.py's resolve_user_id."""
    try:
        return str(cl.user_id_from_username(username))
    except Exception as first_err:
        try:
            resp = cl.private.get(
                "https://www.instagram.com/api/v1/users/web_profile_info/",
                params={"username": username},
                headers={"X-IG-App-ID": "936619743392459"},
                timeout=15,
            )
            data = resp.json()
            uid = ((data.get("data") or {}).get("user") or {}).get("id")
            if uid:
                return str(uid)
        except Exception:
            pass
        raise RuntimeError(f"Lookup failed for @{username}: {first_err}")


def resolve_usernames_to_ids(cl: Client, usernames: list[str]) -> tuple[list[int], list[str]]:
    resolved_ids: list[int] = []
    failed: list[str] = []
    my_uid = int(getattr(cl, "user_id", 0) or 0)

    for idx, uname in enumerate(usernames):
        try:
            uid_str = resolve_user_id_with_fallback(cl, uname)
            uid_int = int(str(uid_str).strip())
            if uid_int > 0 and uid_int != my_uid and uid_int not in resolved_ids:
                resolved_ids.append(uid_int)
        except Exception as exc:
            failed.append(f"@{uname} ({str(exc)[:30]})")
        if idx < len(usernames) - 1:
            time.sleep(random.uniform(1.2, 2.5))

    return resolved_ids, failed


def resolve_single_member_id(cl: Client, raw_member: str) -> tuple[int, str]:
    cleaned = str(raw_member or "").strip()
    if not cleaned:
        raise ValueError("Target user ID or @username is required.")

    my_uid = int(getattr(cl, "user_id", 0) or 0)
    if cleaned.isdigit():
        uid_int = int(cleaned)
        if uid_int <= 0:
            raise ValueError("User ID must be a positive number.")
        if uid_int == my_uid:
            raise ValueError("Cannot add your own account ID to the group.")
        return uid_int, str(uid_int)

    uname = cleaned.lstrip("@").strip().lower()
    if not uname:
        raise ValueError("Invalid @username.")
    uid_str = cl.user_id_from_username(uname)
    uid_int = int(str(uid_str).strip())
    if uid_int <= 0:
        raise RuntimeError(f"Could not resolve numeric ID for @{uname}.")
    if uid_int == my_uid:
        raise ValueError("Cannot add your own account to the group.")
    return uid_int, f"@{uname} ({uid_int})"


def add_user_to_group_thread(cl: Client, tid_str: str, user_id: int) -> None:
    tid_int = int(tid_str)
    if hasattr(cl, "direct_thread_add_users"):
        cl.direct_thread_add_users(tid_int, [user_id])
        return
    if hasattr(cl, "private_request"):
        cl.private_request(
            f"direct_v2/threads/{tid_int}/add_user/",
            data={"user_ids": json.dumps([str(user_id)])},
        )
        return
    raise RuntimeError("Client does not support adding users to a group thread.")


def _find_invite_url_in_obj(obj) -> Optional[str]:
    """Ported from inviation_link.py's find_link_in_obj: check known link-shaped keys first
    (the proven-reliable approach), with a regex scan over any string as a fallback for
    responses shaped differently than expected."""
    if obj is None:
        return None
    if isinstance(obj, dict):
        for key in ("joinable_group_link", "invite_link", "group_link", "link"):
            val = obj.get(key)
            if isinstance(val, str) and ("ig.me/j/" in val or "instagram.com" in val):
                return val
        for v in obj.values():
            found = _find_invite_url_in_obj(v)
            if found:
                return found
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            found = _find_invite_url_in_obj(item)
            if found:
                return found
    elif isinstance(obj, str):
        m = re.search(r"https?://(?:www\.)?ig\.me/j/[A-Za-z0-9_-]+/?", obj)
        if m:
            return m.group(0)
        m2 = re.search(r"https?://(?:www\.)?instagram\.com/j/[A-Za-z0-9_-]+/?", obj)
        if m2:
            return m2.group(0)
        return None
    else:
        d = getattr(obj, "__dict__", None)
        if isinstance(d, dict):
            return _find_invite_url_in_obj(d)
    return None


def _build_cookies_from_session_str(session_str: str) -> dict:
    raw = (session_str or "").strip().strip('"').strip("'")
    if "sessionid=" in raw:
        cookies = {}
        for part in raw.split(";"):
            if "=" in part:
                k, v = part.strip().split("=", 1)
                if k and v:
                    cookies[k] = v
        return cookies
    return {"sessionid": raw} if raw else {}


def _build_invite_auth(
    cl: Optional[Client] = None,
    session_id: Optional[str] = None,
) -> dict:
    """Mirror inviation_link.py: initialize make_ig_web_socket(sessionid=...) so
    sock.cookies (ds_user_id, csrftoken, sessionid) and sock.user are hydrated by
    Instagram's web endpoint before calling /api/v1/direct_v2/threads/{id}/..."""
    raw_sid = (session_id or "").strip()
    if not raw_sid and cl is not None:
        raw_sid = str(getattr(cl, "sessionid", "") or "").strip()

    raw_cookies = _build_cookies_from_session_str(raw_sid)
    cookies: dict = dict(raw_cookies)
    user_id = str(cookies.get("ds_user_id") or (getattr(cl, "user_id", "") if cl is not None else "") or "")
    csrf = str(cookies.get("csrftoken") or (get_csrf_token(cl) if cl is not None else "") or "")

    if IGRAPIWEB_AVAILABLE and make_ig_web_socket is not None and raw_cookies:
        sock = None
        try:
            if len(raw_cookies) > 1:
                sock = make_ig_web_socket(cookies=raw_cookies)
            elif raw_cookies.get("sessionid"):
                sock = make_ig_web_socket(sessionid=raw_cookies["sessionid"])
            if sock is not None:
                sock_cookies = getattr(sock, "cookies", None) or {}
                for k, v in sock_cookies.items():
                    if v:
                        cookies[str(k)] = str(v)
                sock_user = getattr(sock, "user", None) or {}
                user_id = str(cookies.get("ds_user_id") or sock_user.get("id") or user_id or "")
                csrf = str(cookies.get("csrftoken") or csrf or "")
        except Exception:
            pass
        finally:
            if sock is not None:
                try:
                    sock.disconnect()
                except Exception:
                    pass

    if user_id and "ds_user_id" not in cookies:
        cookies["ds_user_id"] = user_id
    if csrf and "csrftoken" not in cookies:
        cookies["csrftoken"] = csrf

    sid_val = cookies.get("sessionid") or clean_session_id(raw_sid)
    if sid_val:
        cookies["sessionid"] = sid_val

    bearer_payload = json.dumps({
        "ds_user_id": user_id,
        "sessionid": sid_val,
        "should_use_header_over_cookies": True,
    }).encode()
    bearer = "Bearer IGT:2:" + base64.b64encode(bearer_payload).decode()

    web_headers = {
        "User-Agent": INVITE_WEB_UA,
        "X-IG-App-ID": "1217981644879628",
        "X-CSRFToken": csrf,
        "X-ASBD-ID": "129477",
        "X-Requested-With": "XMLHttpRequest",
        "Referer": "https://www.instagram.com/direct/inbox/",
    }
    mobile_headers = {
        "User-Agent": INVITE_MOBILE_UA,
        "X-IG-App-ID": "936619743392459",
        "Authorization": bearer,
        "X-CSRFToken": csrf,
    }
    return {"cookies": cookies, "csrf": csrf, "web_headers": web_headers, "mobile_headers": mobile_headers}


def _resolve_single_gc_invite(
    tid_str: str,
    auth: dict,
    cl: Optional[Client] = None,
    existing_link: Optional[str] = None,
    preset_title: Optional[str] = None,
    reset: bool = False,
    enable_missing: bool = True,
) -> dict:
    """Resolve or enable/reset the joinable group link for one thread using the exact
    inviation_link.py flow (web_headers + mobile_headers against both Instagram hosts)."""
    title = (preset_title or "").strip() or f"Thread {tid_str}"
    is_group = True

    if existing_link and not reset:
        return {"thread_id": tid_str, "title": title, "is_group": is_group, "invite_link": existing_link, "status": "ok"}

    cookies, csrf = auth["cookies"], auth["csrf"]
    hosts = (("https://www.instagram.com", auth["web_headers"]), ("https://i.instagram.com", auth["mobile_headers"]))

    # 1. Check the thread details endpoint first for title + any link already active.
    if not reset:
        for base_url, hdrs in hosts:
            try:
                r = requests.get(
                    f"{base_url}/api/v1/direct_v2/threads/{tid_str}/",
                    params={"limit": 1, "thread_message_limit": 1},
                    headers=hdrs,
                    cookies=cookies,
                    timeout=10,
                    allow_redirects=False,
                )
                if r.status_code == 200:
                    body = r.json() or {}
                    th_obj = body.get("thread") if isinstance(body.get("thread"), dict) else body
                    if isinstance(th_obj, dict):
                        t_name = (th_obj.get("thread_title") or "").strip()
                        if t_name:
                            title = t_name
                        elif not preset_title and isinstance(th_obj.get("users"), list):
                            names = [str(u.get("username")) for u in th_obj["users"] if isinstance(u, dict) and u.get("username")][:4]
                            if names:
                                title = ", ".join(names)
                        if "is_group" in th_obj:
                            is_group = bool(th_obj.get("is_group"))
                    link = _find_invite_url_in_obj(body)
                    if link:
                        return {"thread_id": tid_str, "title": title, "is_group": is_group, "invite_link": link, "status": "ok"}
                    break
            except Exception:
                pass

    if not enable_missing and not reset:
        return {
            "thread_id": tid_str,
            "title": title,
            "is_group": is_group,
            "invite_link": None,
            "status": "unavailable (no active invite link)",
        }

    # 2. Enable it, or reset it if enabling says it's already on.
    endpoints = ("reset_joinable_link", "enable_joinable_link") if reset else ("enable_joinable_link", "reset_joinable_link")
    payload = {"_uuid": str(uuid.uuid4()), "_csrftoken": csrf}
    last_err = "No link returned"
    for ep in endpoints:
        for base_url, hdrs in hosts:
            url = f"{base_url}/api/v1/direct_v2/threads/{tid_str}/{ep}/"
            try:
                r = requests.post(
                    url,
                    data=payload,
                    headers=hdrs,
                    cookies=cookies,
                    timeout=10,
                    allow_redirects=False,
                )
                if r.status_code == 200:
                    data = r.json()
                    link = _find_invite_url_in_obj(data)
                    if link:
                        return {"thread_id": tid_str, "title": title, "is_group": is_group, "invite_link": link, "status": "ok"}
                    last_err = str(data.get("message") or data)[:100]
                else:
                    last_err = f"HTTP {r.status_code}"
            except Exception as exc:
                last_err = str(exc).splitlines()[0][:100]

    return {
        "thread_id": tid_str,
        "title": title,
        "is_group": is_group,
        "invite_link": None,
        "status": f"unavailable ({last_err} - likely not a GC admin)",
    }


def fetch_all_gcs_for_invites(auth: dict) -> list[dict]:
    """Paginate through Direct inbox and return all group chats with any existing links,
    matching inviation_link.py's fetch_all_gcs."""
    cookies = auth["cookies"]
    hosts = (("https://www.instagram.com", auth["web_headers"]), ("https://i.instagram.com", auth["mobile_headers"]))
    gcs: list[dict] = []
    seen_ids: set[str] = set()
    cursor = None

    while True:
        params = {
            "visual_message_return_type": "unseen",
            "thread_message_limit": 1,
            "limit": 20,
            "persistentBadging": "true",
        }
        if cursor:
            params["cursor"] = cursor

        body = None
        for base_url, hdrs in hosts:
            try:
                r = requests.get(
                    f"{base_url}/api/v1/direct_v2/inbox/",
                    params=params,
                    headers=hdrs,
                    cookies=cookies,
                    timeout=15,
                    allow_redirects=False,
                )
                if r.status_code == 200:
                    data = r.json() or {}
                    if "inbox" in data:
                        body = data
                        break
            except Exception:
                continue

        if not body:
            if not gcs:
                raise RuntimeError("Failed to fetch Direct inbox (check if sessionid/account is valid and logged in).")
            break

        inbox = body.get("inbox") or {}
        threads = inbox.get("threads") or []
        for t in threads:
            tid = str(t.get("thread_id") or t.get("id") or "").strip()
            if not tid or tid in seen_ids:
                continue
            seen_ids.add(tid)

            users = t.get("users") or []
            is_group = bool(t.get("is_group")) or len(users) > 1
            if not is_group:
                continue

            title = (t.get("thread_title") or "").strip()
            if not title:
                names = [str(u.get("username")) for u in users if u.get("username")][:4]
                title = ", ".join(names) if names else f"GC {tid}"

            gcs.append({
                "thread_id": tid,
                "title": title,
                "existing_link": _find_invite_url_in_obj(t),
            })

        has_older = bool(inbox.get("has_older"))
        next_cursor = inbox.get("oldest_cursor")
        if not has_older or not next_cursor or next_cursor == cursor:
            break
        cursor = next_cursor
        time.sleep(0.25)

    return gcs


def extract_group_invite_link(cl: Client, tid_str: str) -> dict:
    auth = _build_invite_auth(cl=cl)
    return _resolve_single_gc_invite(tid_str=tid_str, auth=auth, cl=cl)


def _create_single_group(cl: Client, title: str, member_user_ids: list[int], send_ping: bool) -> str:
    """Create a group thread via the same raw private-API calls as gcmaker.py, rather than
    instagrapi's higher-level direct_thread_create — that call was unreliable; this sequence
    (create, then an explicit separate rename, then an optional ping) is the proven-working one.
    Unlike the old version, the creator's own uid is NOT added to recipient_users: Instagram
    adds the caller automatically, and gcmaker.py's working payload never includes it either."""
    my_uid = int(getattr(cl, "user_id", 0) or 0)
    participants = [uid for uid in member_user_ids if uid and uid != my_uid]
    if len(participants) < 2:
        raise RuntimeError("Instagram requires at least 2 valid other usernames to create a group thread.")

    csrftoken = get_csrf_token(cl)
    uid = str(cl.user_id)
    uuid_str = cl.uuid
    api_base = "https://i.instagram.com/api/v1"

    create_payload = {
        "recipient_users": json.dumps([str(u) for u in participants]),
        "thread_title": title[:75],
        "_csrftoken": csrftoken,
        "_uid": uid,
        "_uuid": uuid_str,
    }
    resp = cl.private.post(f"{api_base}/direct_v2/create_group_thread/", data=create_payload, timeout=15)
    body = resp.json()

    thread_id = body.get("thread_id") or (body.get("thread") or {}).get("thread_id")
    if not thread_id:
        raise RuntimeError(f"Could not get thread_id from response: {body}")
    tid_str = str(thread_id)

    # A second, explicit rename call — thread_title at creation time isn't always applied.
    rename_payload = {
        "title": title[:75],
        "_csrftoken": csrftoken,
        "_uid": uid,
        "_uuid": uuid_str,
    }
    try:
        cl.private.post(f"{api_base}/direct_v2/threads/{tid_str}/update_title/", data=rename_payload, timeout=15)
    except Exception:
        pass

    if send_ping:
        msg_payload = {
            "thread_ids": json.dumps([tid_str]),
            "action": "send_item",
            "client_context": cl.generate_mutation_token(),
            "text": title[:75] or "✨",
            "_csrftoken": csrftoken,
            "_uid": uid,
            "_uuid": uuid_str,
        }
        try:
            cl.private.post(f"{api_base}/direct_v2/threads/broadcast/text/", data=msg_payload, timeout=15)
        except Exception:
            pass

    return tid_str


# ======================== WEBSOCKET MULTI-SENDER (igrapiweb) ========================

def clamp_socket_pool(n: int) -> int:
    return max(1, min(10, int(n)))


def _apply_sock_timeout(ws_obj, sec: float = 8.0):
    try:
        for attr in ("sock", "_sock", "ws", "_ws", "socket", "_socket", "conn", "_conn"):
            inner = getattr(ws_obj, attr, None)
            if inner is not None:
                if hasattr(inner, "settimeout"):
                    inner.settimeout(sec)
                sub = getattr(inner, "sock", None)
                if sub is not None and hasattr(sub, "settimeout"):
                    sub.settimeout(sec)
    except Exception:
        pass


class WsSessionWorker:
    def __init__(self, data: dict):
        self.data = data
        self.stop_event = threading.Event()
        self.msg_thread = None
        self.rename_thread = None
        self.rotate_thread = None
        self.health_thread = None
        self.recycle_thread = None
        self.listen_threads = []
        self._listen_lock = threading.Lock()
        self._recycle_lock = threading.Lock()
        self._executor = None
        self.pool_size = clamp_socket_pool(self.data.get("socket_pool", WS_SOCKET_POOL))
        self.data["socket_pool"] = self.pool_size
        self.sockets = []
        self.socket_locks = []
        self._pool_lock = threading.Lock()
        self._rr_idx = 0
        self._rr_lock = threading.Lock()
        self._inflight = 0
        self._inflight_lock = threading.Lock()

        if "ua" not in self.data or not self.data["ua"]:
            self.data["ua"] = random.choice(WS_UA_POOL)

        if "device_id" not in self.data or not self.data["device_id"]:
            seed = self.data.get("session_name", self.data["session_id"][:16])
            self.data["device_id"] = hashlib.md5(seed.encode(), usedforsecurity=False).hexdigest()
        self._device_id = self.data["device_id"]

        self.stats = {
            "sent": 0,
            "failed": 0,
            "renames": 0,
            "recycles": 0,
            "start_time": None,
            "status": "stopped",
            "last_error": None,
            "session_status": None,
            "session_error": None,
        }
        self._stats_lock = threading.Lock()

    def build_message(self) -> str:
        subtle_link = make_subtle_z_link()
        emoji = random.choice(WS_EMOJI_POOL)
        line = f"{self.data['msg_text']} <{emoji}>"
        body = ("\n" * 5).join([line] * random.randint(12, 18))
        return f"{subtle_link}\n\n{body}{WS_FOOTER}"

    def build_gc_name(self) -> str:
        return format_nc_title(self.data["gc_name_text"])

    def _make_factory_kwargs(self) -> dict:
        base = {"sessionid": self.data["session_id"], "user_agent": self.data["ua"]}
        if "device_id" in _MWS_PARAMS:
            base["device_id"] = self._device_id
        elif "device" in _MWS_PARAMS:
            base["device"] = self._device_id
        elif "device_dict" in _MWS_PARAMS:
            base["device_dict"] = self._device_id
        return base

    def _connect(self, label: str, max_retries: int = 2, retry_delay: float = 1.5):
        if not IGRAPIWEB_AVAILABLE or make_ig_web_socket is None:
            raise RuntimeError("igrapiweb is not installed in this environment.")
        err = None
        base_kwargs = self._make_factory_kwargs()
        for attempt in range(max_retries):
            if self.stop_event.is_set():
                raise RuntimeError("stopped")
            for mode in ("dgw", "iris"):
                try:
                    try:
                        s = make_ig_web_socket(**base_kwargs)
                    except TypeError:
                        s = make_ig_web_socket(
                            sessionid=self.data["session_id"],
                            user_agent=self.data["ua"],
                        )
                    s.connect(dm_receive=mode)
                    _apply_sock_timeout(s, 8.0)
                    lt = threading.Thread(target=self._listen_loop, args=(s,), daemon=True)
                    lt.start()
                    with self._listen_lock:
                        self.listen_threads = [t for t in self.listen_threads if t.is_alive()]
                        self.listen_threads.append(lt)
                    return s
                except Exception as exc:
                    err = exc
                    if "connack" in str(exc).lower():
                        append_panel_log(f"WS:{self.data.get('session_name', '?')}", f"connack on {mode} ({label})")
                        time.sleep(retry_delay)
                        continue
            if attempt < max_retries - 1:
                time.sleep(retry_delay)
        raise RuntimeError(f"{label}: {err}")

    def _listen_loop(self, sock):
        try:
            sock.listen()
        except Exception as exc:
            append_panel_log(f"WS:{self.data.get('session_name', '?')}", f"listen error: {str(exc)[:100]}")

    def _seed_pool(self) -> int:
        n = clamp_socket_pool(self.data.get("socket_pool", self.pool_size))
        with self._pool_lock:
            self.pool_size = n
            self.data["socket_pool"] = n
            self.sockets = [None] * n
            self.socket_locks = [threading.Lock() for _ in range(n)]
        ok = 0
        last_err = None
        for i in range(n):
            try:
                s = self._connect(f"pool{i}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if i < len(self.sockets):
                        with self.socket_locks[i]:
                            self.sockets[i] = s
                        ok += 1
                    else:
                        s.disconnect()
            except Exception as exc:
                last_err = str(exc)[:100]
            if i < n - 1:
                time.sleep(0.8)
        if ok == 0:
            raise RuntimeError(last_err or "no sockets connected")
        return ok

    def set_socket_pool_size(self, new_count: int) -> int:
        target = clamp_socket_pool(new_count)
        extra_socks = []
        with self._pool_lock:
            self.data["socket_pool"] = target
            self.pool_size = target
            if not self.sockets:
                return target

            current = len(self.sockets)
            if target == current:
                return target

            if target < current:
                extra_socks = self.sockets[target:]
                self.sockets = self.sockets[:target]
                self.socket_locks = self.socket_locks[:target]
            else:
                add_n = target - current
                self.sockets.extend([None] * add_n)
                self.socket_locks.extend(threading.Lock() for _ in range(add_n))
                if not self.stop_event.is_set() and self.stats.get("status") == "live":
                    threading.Thread(
                        target=self._grow_pool_slots,
                        args=(current, target),
                        daemon=True,
                    ).start()
        for s in extra_socks:
            if s:
                try:
                    s.disconnect()
                except Exception:
                    pass
        return target

    def _grow_pool_slots(self, start_idx: int, end_idx: int):
        for i in range(start_idx, end_idx):
            if self.stop_event.is_set():
                break
            try:
                s = self._connect(f"grow{i}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if i < len(self.sockets):
                        with self.socket_locks[i]:
                            old = self.sockets[i]
                            self.sockets[i] = s
                        if old:
                            try:
                                old.disconnect()
                            except Exception:
                                pass
                    else:
                        s.disconnect()
            except Exception as exc:
                with self._stats_lock:
                    self.stats["last_error"] = f"grow@{i}: {str(exc)[:80]}"
            if i < end_idx - 1:
                time.sleep(0.8)

    def start(self):
        with self._stats_lock:
            if self.stats["status"] in ("live", "starting", "stopping"):
                return False, "Already running or stopping"
            self.stats["status"] = "starting"
            self.stats["last_error"] = None

        for old_t in (self.msg_thread, self.rename_thread, self.rotate_thread, self.health_thread, self.recycle_thread):
            if old_t and old_t.is_alive():
                old_t.join(timeout=2)

        with self._listen_lock:
            self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

        self.stop_event = threading.Event()
        self._rr_idx = 0

        try:
            ok = self._seed_pool()
        except Exception as exc:
            err_msg = str(exc)[:100]
            with self._stats_lock:
                self.stats["status"] = "error"
                self.stats["last_error"] = err_msg
            append_panel_log(f"WS:{self.data.get('session_name', '?')}", f"Start failed: {err_msg}")
            return False, err_msg

        with self._stats_lock:
            self.stats.update({
                "status": "live",
                "start_time": time.time(),
                "sent": 0,
                "failed": 0,
                "renames": 0,
                "recycles": 0,
                "last_error": None if ok == self.pool_size else f"only {ok}/{self.pool_size} sockets",
                "session_status": None,
                "session_error": None,
            })

        append_panel_log(f"WS:{self.data.get('session_name', '?')}", f"Live ({ok}/{self.pool_size} sockets)")
        self.msg_thread = threading.Thread(target=self._msg_loop, daemon=True)
        self.rename_thread = threading.Thread(target=self._rename_loop, daemon=True)
        self.rotate_thread = threading.Thread(target=self._ws_rotate_loop, daemon=True)
        self.health_thread = threading.Thread(target=self._health_check_loop, daemon=True)
        self.recycle_thread = threading.Thread(target=self._ws_recycle_loop, daemon=True)
        self.msg_thread.start()
        self.rename_thread.start()
        self.rotate_thread.start()
        self.health_thread.start()
        self.recycle_thread.start()
        return True, None

    def _msg_loop(self):
        self._executor = ThreadPoolExecutor(max_workers=8)
        next_fire = time.monotonic()

        try:
            while not self.stop_event.is_set():
                d_min = max(0.01, float(self.data.get("delay_min", 0.1)))
                d_max = max(d_min, float(self.data.get("delay_max", 0.2)))
                interval = random.uniform(d_min, d_max)

                with self._pool_lock:
                    live = sum(1 for s in self.sockets if s is not None)
                max_inflight = max(4, min(8, live * 2)) if live > 0 else 1

                now = time.monotonic()
                max_debt = max(1.5, interval * 20)
                if next_fire < now - max_debt:
                    next_fire = now

                wait = next_fire - now
                if wait > 0 and self.stop_event.wait(wait):
                    break

                with self._inflight_lock:
                    if self._inflight >= max_inflight:
                        next_fire += interval
                        if self.stop_event.wait(min(0.05, interval)):
                            break
                        continue
                    self._inflight += 1

                try:
                    self._executor.submit(self._fire_message_rr)
                except RuntimeError:
                    with self._inflight_lock:
                        self._inflight -= 1
                    break

                next_fire += interval
        finally:
            try:
                self._executor.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
            self._executor = None

    def _is_ok(self, res) -> bool:
        if isinstance(res, dict):
            if res.get("ok") is True:
                return True
            if "response" in res and isinstance(res["response"], dict):
                d = res["response"].get("data", {})
                if d and any("message_id" in str(v) for v in d.values()):
                    return True
        return False

    def _fire_message_rr(self):
        global GLOBAL_MESSAGES_SENT
        try:
            if self.stop_event.is_set():
                return

            with self._pool_lock:
                n = len(self.sockets)
                if n == 0 or len(self.socket_locks) < n:
                    return
                with self._rr_lock:
                    idx = self._rr_idx % n
                    self._rr_idx = (self._rr_idx + 1) % n
                has_any = any(self.sockets[i] is not None for i in range(n))

            if not has_any:
                with self._stats_lock:
                    self.stats["failed"] += 1
                return

            msg = self.build_message()
            for offset in range(n):
                with self._pool_lock:
                    if offset >= len(self.sockets):
                        break
                    i = (idx + offset) % len(self.sockets)
                    sock_lock = self.socket_locks[i]
                if not sock_lock.acquire(timeout=2.0):
                    continue
                try:
                    with self._pool_lock:
                        sock = self.sockets[i] if i < len(self.sockets) else None
                    if sock is None:
                        continue
                    res = sock.send_message(self.data["thread_id"], {"text": msg})

                    if self._is_ok(res):
                        with self._stats_lock:
                            self.stats["sent"] += 1
                        with tasks_lock:
                            GLOBAL_MESSAGES_SENT += 1
                    else:
                        with self._stats_lock:
                            self.stats["failed"] += 1
                            self.stats["last_error"] = str(res)[:100]
                    return
                except Exception as exc:
                    err_str = str(exc).lower()
                    with self._stats_lock:
                        self.stats["last_error"] = f"send@{i}: {err_str[:80]}"
                    if "timeout" in err_str or "timed out" in err_str:
                        with self._stats_lock:
                            self.stats["failed"] += 1
                        return
                    continue
                finally:
                    sock_lock.release()

            with self._stats_lock:
                self.stats["failed"] += 1
        finally:
            with self._inflight_lock:
                self._inflight -= 1

    def _rotate_socket_at(self, idx: int):
        old = None
        with self._pool_lock:
            if idx >= len(self.sockets):
                return
            sock_lock = self.socket_locks[idx]
            if sock_lock.acquire(timeout=2.0):
                try:
                    old = self.sockets[idx]
                    self.sockets[idx] = None
                finally:
                    sock_lock.release()
            else:
                old = self.sockets[idx]
                self.sockets[idx] = None
        if old:
            try:
                old.disconnect()
            except Exception:
                pass
        backoff = 5
        while not self.stop_event.is_set():
            try:
                new = self._connect(f"rot{idx}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if idx < len(self.sockets):
                        self.sockets[idx] = new
                        return
                try:
                    new.disconnect()
                except Exception:
                    pass
                return
            except Exception as exc:
                with self._stats_lock:
                    self.stats["last_error"] = f"rot{idx}: {str(exc)[:80]}"
                if self.stop_event.wait(backoff):
                    return
                backoff = min(backoff * 2, 60)

    def _ws_rotate_loop(self):
        with self._pool_lock:
            n = len(self.sockets)
        if n == 0:
            return
        base = time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX)
        next_rotate = [
            base + i * random.uniform(300, 900) + random.uniform(0, 120)
            for i in range(n)
        ]
        while not self.stop_event.is_set():
            now = time.monotonic()
            with self._pool_lock:
                curr_n = len(self.sockets)
            for i in range(curr_n):
                if self.stop_event.is_set():
                    break
                if i >= len(next_rotate):
                    next_rotate.append(time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX))
                if now >= next_rotate[i]:
                    self._rotate_socket_at(i)
                    next_rotate[i] = time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX)
            if self.stop_event.wait(5):
                break

    def _health_check_loop(self):
        while not self.stop_event.is_set():
            wait = random.uniform(WS_HEALTH_CHECK_MIN, WS_HEALTH_CHECK_MAX)
            if self.stop_event.wait(wait):
                break

            with self._pool_lock:
                sock = next((s for s in self.sockets if s is not None), None)
            if sock is None:
                with self._stats_lock:
                    self.stats["session_status"] = "error"
                    self.stats["session_error"] = "no live socket"
                continue

            try:
                health = sock.session_health()
                web = health.get("web") if isinstance(health, dict) else None
                logged_out = bool(health.get("logged_out", False)) if isinstance(health, dict) else False

                with self._stats_lock:
                    if logged_out:
                        self.stats["session_status"] = "logged_out"
                        self.stats["session_error"] = "logged_out=True"
                    elif web == "walled":
                        self.stats["session_status"] = "walled"
                        self.stats["session_error"] = "web=walled"
                    elif web == "ok":
                        self.stats["session_status"] = "ok"
                        self.stats["session_error"] = None
                    else:
                        self.stats["session_status"] = "error"
                        self.stats["session_error"] = f"unknown health: {health}"
            except Exception as exc:
                with self._stats_lock:
                    self.stats["session_status"] = "error"
                    self.stats["session_error"] = str(exc)[:100]

    def _rename_loop(self):
        """One-by-one group rename loop with spacing between threads and no instant multi-thread burst."""
        while not self.stop_event.is_set():
            r_min = max(1.0, float(self.data.get("rename_min", 5)))
            r_max = max(r_min, float(self.data.get("rename_max", 15)))
            if self.stop_event.wait(random.uniform(r_min, r_max)):
                break

            raw_tids = self.data.get("thread_ids")
            tids = parse_thread_ids(raw_tids) if isinstance(raw_tids, list) else []
            if not tids:
                single = str(self.data.get("thread_id", "")).strip()
                if single.isdigit():
                    tids = [single]

            new_name = self.build_gc_name()
            for idx, tid_str in enumerate(tids):
                if self.stop_event.is_set():
                    break
                with self._pool_lock:
                    sock = next((s for s in self.sockets if s is not None), None)
                if sock is None:
                    continue
                try:
                    sock.rename_group(tid_str, new_name)
                    with self._stats_lock:
                        self.stats["renames"] += 1
                except Exception as exc:
                    with self._stats_lock:
                        self.stats["last_error"] = f"rename@{tid_str}: {str(exc)[:80]}"
                if idx < len(tids) - 1 and self.stop_event.wait(RENAME_PER_THREAD_GAP_SEC):
                    break

    def recycle(self) -> tuple[bool, Optional[str]]:
        if not self._recycle_lock.acquire(blocking=False):
            return False, "Recycle already in progress"
        try:
            if self.stop_event.is_set() or self.stats.get("status") != "live":
                return False, "WS session is not live"

            with self._pool_lock:
                old_socks = list(self.sockets)
                n = len(old_socks)
                for i in range(n):
                    self.sockets[i] = None

            for s in old_socks:
                if s:
                    try:
                        s.disconnect()
                    except Exception:
                        pass

            with self._listen_lock:
                self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

            ok = 0
            last_err = None
            for i in range(n):
                if self.stop_event.is_set():
                    break
                try:
                    new_s = self._connect(f"recycle{i}", max_retries=2, retry_delay=1.5)
                    with self._pool_lock:
                        if i < len(self.sockets):
                            old_slot = self.sockets[i]
                            self.sockets[i] = new_s
                            if old_slot:
                                try:
                                    old_slot.disconnect()
                                except Exception:
                                    pass
                            ok += 1
                        else:
                            new_s.disconnect()
                except Exception as exc:
                    last_err = str(exc)[:90]
                if i < n - 1 and self.stop_event.wait(0.6):
                    break

            with self._stats_lock:
                self.stats["recycles"] = int(self.stats.get("recycles", 0)) + 1
                if ok == 0 and n > 0:
                    self.stats["last_error"] = f"recycle failed: {last_err or 'no sockets'}"
                elif ok < n:
                    self.stats["last_error"] = f"recycle {ok}/{n} sockets ({last_err or ''})".strip()

            if ok == 0 and n > 0:
                return False, last_err or "No sockets reconnected during recycle"
            append_panel_log(f"WS:{self.data.get('session_name', '?')}", f"WS recycle complete ({ok}/{n} sockets)")
            return True, None
        finally:
            self._recycle_lock.release()

    def _ws_recycle_loop(self):
        if WS_WORKER_RECYCLE_SEC <= 0:
            return
        while not self.stop_event.is_set():
            if self.stop_event.wait(WS_WORKER_RECYCLE_SEC):
                break
            if self.stop_event.is_set() or self.stats.get("status") != "live":
                continue
            self.recycle()

    def stop(self):
        if self.stats.get("status") == "stopped":
            return
        self.stop_event.set()
        with self._stats_lock:
            self.stats["status"] = "stopping"
        self._cleanup()
        append_panel_log(f"WS:{self.data.get('session_name', '?')}", "Stopped")

    def _cleanup(self):
        with self._pool_lock:
            socks = list(self.sockets)
            self.sockets = [None] * len(self.sockets)
        for s in socks:
            if s:
                try:
                    s.disconnect()
                except Exception:
                    pass

        for t in (self.msg_thread, self.rename_thread, self.rotate_thread, self.health_thread, self.recycle_thread):
            if t and t.is_alive():
                t.join(timeout=1.5)
        with self._listen_lock:
            self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

        with self._stats_lock:
            self.stats["status"] = "stopped"

    def get_stats(self) -> dict:
        if self._stats_lock.acquire(timeout=0.05):
            try:
                s = dict(self.stats)
            finally:
                self._stats_lock.release()
        else:
            s = dict(self.stats)

        if self._pool_lock.acquire(timeout=0.05):
            try:
                live = sum(1 for x in self.sockets if x is not None) if self.sockets else 0
                total = len(self.sockets) if self.sockets else self.pool_size
            finally:
                self._pool_lock.release()
        else:
            live = 0
            total = self.pool_size

        s["uptime"] = int(time.time() - s["start_time"]) if (s.get("start_time") and s.get("status") == "live") else 0
        s["sockets_live"] = live
        s["sockets_total"] = total
        s["socket_pool"] = self.pool_size
        return s


# ======================== STICKER SENDER (igrapiweb, same engine as #6) ========================

class StickerSessionWorker:
    """Upload-an-image -> sticker -> repeat-send engine. Reuses the exact same socket-pool,
    rotation, health-check and auto-recycle machinery as WsSessionWorker (section 6); the only
    real difference is _fire_sticker_rr sending a converted image instead of text."""

    def __init__(self, data: dict):
        self.data = data
        self.stop_event = threading.Event()
        self.msg_thread = None
        self.rotate_thread = None
        self.health_thread = None
        self.recycle_thread = None
        self.listen_threads = []
        self._listen_lock = threading.Lock()
        self._recycle_lock = threading.Lock()
        self._executor = None
        self.pool_size = clamp_socket_pool(self.data.get("socket_pool", WS_SOCKET_POOL))
        self.data["socket_pool"] = self.pool_size
        self.sockets = []
        self.socket_locks = []
        self._pool_lock = threading.Lock()
        self._rr_idx = 0
        self._rr_lock = threading.Lock()
        self._inflight = 0
        self._inflight_lock = threading.Lock()

        if "ua" not in self.data or not self.data["ua"]:
            self.data["ua"] = random.choice(WS_UA_POOL)

        if "device_id" not in self.data or not self.data["device_id"]:
            seed = self.data.get("session_name", self.data["session_id"][:16])
            self.data["device_id"] = hashlib.md5(seed.encode(), usedforsecurity=False).hexdigest()
        self._device_id = self.data["device_id"]

        self.stats = {
            "sent": 0,
            "failed": 0,
            "recycles": 0,
            "start_time": None,
            "status": "stopped",
            "last_error": None,
            "session_status": None,
            "session_error": None,
        }
        self._stats_lock = threading.Lock()

    def _make_factory_kwargs(self) -> dict:
        base = {"sessionid": self.data["session_id"], "user_agent": self.data["ua"]}
        if "device_id" in _MWS_PARAMS:
            base["device_id"] = self._device_id
        elif "device" in _MWS_PARAMS:
            base["device"] = self._device_id
        elif "device_dict" in _MWS_PARAMS:
            base["device_dict"] = self._device_id
        return base

    def _connect(self, label: str, max_retries: int = 2, retry_delay: float = 1.5):
        if not IGRAPIWEB_AVAILABLE or make_ig_web_socket is None:
            raise RuntimeError("igrapiweb is not installed in this environment.")
        err = None
        base_kwargs = self._make_factory_kwargs()
        for attempt in range(max_retries):
            if self.stop_event.is_set():
                raise RuntimeError("stopped")
            for mode in ("dgw", "iris"):
                try:
                    try:
                        s = make_ig_web_socket(**base_kwargs)
                    except TypeError:
                        s = make_ig_web_socket(
                            sessionid=self.data["session_id"],
                            user_agent=self.data["ua"],
                        )
                    s.connect(dm_receive=mode)
                    _apply_sock_timeout(s, 8.0)
                    lt = threading.Thread(target=self._listen_loop, args=(s,), daemon=True)
                    lt.start()
                    with self._listen_lock:
                        self.listen_threads = [t for t in self.listen_threads if t.is_alive()]
                        self.listen_threads.append(lt)
                    return s
                except Exception as exc:
                    err = exc
                    if "connack" in str(exc).lower():
                        append_panel_log(f"Sticker:{self.data.get('session_name', '?')}", f"connack on {mode} ({label})")
                        time.sleep(retry_delay)
                        continue
            if attempt < max_retries - 1:
                time.sleep(retry_delay)
        raise RuntimeError(f"{label}: {err}")

    def _listen_loop(self, sock):
        try:
            sock.listen()
        except Exception as exc:
            append_panel_log(f"Sticker:{self.data.get('session_name', '?')}", f"listen error: {str(exc)[:100]}")

    def _seed_pool(self) -> int:
        n = clamp_socket_pool(self.data.get("socket_pool", self.pool_size))
        with self._pool_lock:
            self.pool_size = n
            self.data["socket_pool"] = n
            self.sockets = [None] * n
            self.socket_locks = [threading.Lock() for _ in range(n)]
        ok = 0
        last_err = None
        for i in range(n):
            try:
                s = self._connect(f"pool{i}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if i < len(self.sockets):
                        with self.socket_locks[i]:
                            self.sockets[i] = s
                        ok += 1
                    else:
                        s.disconnect()
            except Exception as exc:
                last_err = str(exc)[:100]
            if i < n - 1:
                time.sleep(0.8)
        if ok == 0:
            raise RuntimeError(last_err or "no sockets connected")
        return ok

    def set_socket_pool_size(self, new_count: int) -> int:
        target = clamp_socket_pool(new_count)
        extra_socks = []
        with self._pool_lock:
            self.data["socket_pool"] = target
            self.pool_size = target
            if not self.sockets:
                return target

            current = len(self.sockets)
            if target == current:
                return target

            if target < current:
                extra_socks = self.sockets[target:]
                self.sockets = self.sockets[:target]
                self.socket_locks = self.socket_locks[:target]
            else:
                add_n = target - current
                self.sockets.extend([None] * add_n)
                self.socket_locks.extend(threading.Lock() for _ in range(add_n))
                if not self.stop_event.is_set() and self.stats.get("status") == "live":
                    threading.Thread(
                        target=self._grow_pool_slots,
                        args=(current, target),
                        daemon=True,
                    ).start()
        for s in extra_socks:
            if s:
                try:
                    s.disconnect()
                except Exception:
                    pass
        return target

    def _grow_pool_slots(self, start_idx: int, end_idx: int):
        for i in range(start_idx, end_idx):
            if self.stop_event.is_set():
                break
            try:
                s = self._connect(f"grow{i}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if i < len(self.sockets):
                        with self.socket_locks[i]:
                            old = self.sockets[i]
                            self.sockets[i] = s
                        if old:
                            try:
                                old.disconnect()
                            except Exception:
                                pass
                    else:
                        s.disconnect()
            except Exception as exc:
                with self._stats_lock:
                    self.stats["last_error"] = f"grow@{i}: {str(exc)[:80]}"
            if i < end_idx - 1:
                time.sleep(0.8)

    def start(self):
        with self._stats_lock:
            if self.stats["status"] in ("live", "starting", "stopping"):
                return False, "Already running or stopping"
            self.stats["status"] = "starting"
            self.stats["last_error"] = None

        for old_t in (self.msg_thread, self.rotate_thread, self.health_thread, self.recycle_thread):
            if old_t and old_t.is_alive():
                old_t.join(timeout=2)

        with self._listen_lock:
            self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

        self.stop_event = threading.Event()
        self._rr_idx = 0

        try:
            ok = self._seed_pool()
        except Exception as exc:
            err_msg = str(exc)[:100]
            with self._stats_lock:
                self.stats["status"] = "error"
                self.stats["last_error"] = err_msg
            append_panel_log(f"Sticker:{self.data.get('session_name', '?')}", f"Start failed: {err_msg}")
            return False, err_msg

        with self._stats_lock:
            self.stats.update({
                "status": "live",
                "start_time": time.time(),
                "sent": 0,
                "failed": 0,
                "recycles": 0,
                "last_error": None if ok == self.pool_size else f"only {ok}/{self.pool_size} sockets",
                "session_status": None,
                "session_error": None,
            })

        append_panel_log(f"Sticker:{self.data.get('session_name', '?')}", f"Live ({ok}/{self.pool_size} sockets)")
        self.msg_thread = threading.Thread(target=self._msg_loop, daemon=True)
        self.rotate_thread = threading.Thread(target=self._ws_rotate_loop, daemon=True)
        self.health_thread = threading.Thread(target=self._health_check_loop, daemon=True)
        self.recycle_thread = threading.Thread(target=self._ws_recycle_loop, daemon=True)
        self.msg_thread.start()
        self.rotate_thread.start()
        self.health_thread.start()
        self.recycle_thread.start()
        return True, None

    def _msg_loop(self):
        self._executor = ThreadPoolExecutor(max_workers=8)
        next_fire = time.monotonic()

        try:
            while not self.stop_event.is_set():
                d_min = max(0.5, float(self.data.get("delay_min", 2.0)))
                d_max = max(d_min, float(self.data.get("delay_max", 4.0)))
                interval = random.uniform(d_min, d_max)

                with self._pool_lock:
                    live = sum(1 for s in self.sockets if s is not None)
                max_inflight = max(2, min(4, live * 2)) if live > 0 else 1

                now = time.monotonic()
                max_debt = max(1.5, interval * 20)
                if next_fire < now - max_debt:
                    next_fire = now

                wait = next_fire - now
                if wait > 0 and self.stop_event.wait(wait):
                    break

                with self._inflight_lock:
                    if self._inflight >= max_inflight:
                        next_fire += interval
                        if self.stop_event.wait(min(0.05, interval)):
                            break
                        continue
                    self._inflight += 1

                try:
                    self._executor.submit(self._fire_sticker_rr)
                except RuntimeError:
                    with self._inflight_lock:
                        self._inflight -= 1
                    break

                next_fire += interval
        finally:
            try:
                self._executor.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
            self._executor = None

    def _is_media_ok(self, res) -> bool:
        return isinstance(res, dict) and res.get("ok") is True

    def _fire_sticker_rr(self):
        global GLOBAL_MESSAGES_SENT
        try:
            if self.stop_event.is_set():
                return
            sticker_path = self.data.get("sticker_path")
            if not sticker_path or not os.path.exists(sticker_path):
                with self._stats_lock:
                    self.stats["failed"] += 1
                    self.stats["last_error"] = "sticker file missing on disk"
                return

            with self._pool_lock:
                n = len(self.sockets)
                if n == 0 or len(self.socket_locks) < n:
                    return
                with self._rr_lock:
                    idx = self._rr_idx % n
                    self._rr_idx = (self._rr_idx + 1) % n
                has_any = any(self.sockets[i] is not None for i in range(n))

            if not has_any:
                with self._stats_lock:
                    self.stats["failed"] += 1
                return

            for offset in range(n):
                with self._pool_lock:
                    if offset >= len(self.sockets):
                        break
                    i = (idx + offset) % len(self.sockets)
                    sock_lock = self.socket_locks[i]
                if not sock_lock.acquire(timeout=2.0):
                    continue
                try:
                    with self._pool_lock:
                        sock = self.sockets[i] if i < len(self.sockets) else None
                    if sock is None:
                        continue
                    res = sock.send_media(self.data["thread_id"], sticker_path, kind="photo")

                    if self._is_media_ok(res):
                        with self._stats_lock:
                            self.stats["sent"] += 1
                        with tasks_lock:
                            GLOBAL_MESSAGES_SENT += 1
                    else:
                        with self._stats_lock:
                            self.stats["failed"] += 1
                            self.stats["last_error"] = str(res)[:100]
                    return
                except Exception as exc:
                    err_str = str(exc).lower()
                    with self._stats_lock:
                        self.stats["last_error"] = f"send@{i}: {err_str[:80]}"
                    if "timeout" in err_str or "timed out" in err_str:
                        with self._stats_lock:
                            self.stats["failed"] += 1
                        return
                    continue
                finally:
                    sock_lock.release()

            with self._stats_lock:
                self.stats["failed"] += 1
        finally:
            with self._inflight_lock:
                self._inflight -= 1

    def _rotate_socket_at(self, idx: int):
        old = None
        with self._pool_lock:
            if idx >= len(self.sockets):
                return
            sock_lock = self.socket_locks[idx]
            if sock_lock.acquire(timeout=2.0):
                try:
                    old = self.sockets[idx]
                    self.sockets[idx] = None
                finally:
                    sock_lock.release()
            else:
                old = self.sockets[idx]
                self.sockets[idx] = None
        if old:
            try:
                old.disconnect()
            except Exception:
                pass
        backoff = 5
        while not self.stop_event.is_set():
            try:
                new = self._connect(f"rot{idx}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if idx < len(self.sockets):
                        self.sockets[idx] = new
                        return
                try:
                    new.disconnect()
                except Exception:
                    pass
                return
            except Exception as exc:
                with self._stats_lock:
                    self.stats["last_error"] = f"rot{idx}: {str(exc)[:80]}"
                if self.stop_event.wait(backoff):
                    return
                backoff = min(backoff * 2, 60)

    def _ws_rotate_loop(self):
        with self._pool_lock:
            n = len(self.sockets)
        if n == 0:
            return
        base = time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX)
        next_rotate = [
            base + i * random.uniform(300, 900) + random.uniform(0, 120)
            for i in range(n)
        ]
        while not self.stop_event.is_set():
            now = time.monotonic()
            with self._pool_lock:
                curr_n = len(self.sockets)
            for i in range(curr_n):
                if self.stop_event.is_set():
                    break
                if i >= len(next_rotate):
                    next_rotate.append(time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX))
                if now >= next_rotate[i]:
                    self._rotate_socket_at(i)
                    next_rotate[i] = time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX)
            if self.stop_event.wait(5):
                break

    def _health_check_loop(self):
        while not self.stop_event.is_set():
            wait = random.uniform(WS_HEALTH_CHECK_MIN, WS_HEALTH_CHECK_MAX)
            if self.stop_event.wait(wait):
                break

            with self._pool_lock:
                sock = next((s for s in self.sockets if s is not None), None)
            if sock is None:
                with self._stats_lock:
                    self.stats["session_status"] = "error"
                    self.stats["session_error"] = "no live socket"
                continue

            try:
                health = sock.session_health()
                web = health.get("web") if isinstance(health, dict) else None
                logged_out = bool(health.get("logged_out", False)) if isinstance(health, dict) else False

                with self._stats_lock:
                    if logged_out:
                        self.stats["session_status"] = "logged_out"
                        self.stats["session_error"] = "logged_out=True"
                    elif web == "walled":
                        self.stats["session_status"] = "walled"
                        self.stats["session_error"] = "web=walled"
                    elif web == "ok":
                        self.stats["session_status"] = "ok"
                        self.stats["session_error"] = None
                    else:
                        self.stats["session_status"] = "error"
                        self.stats["session_error"] = f"unknown health: {health}"
            except Exception as exc:
                with self._stats_lock:
                    self.stats["session_status"] = "error"
                    self.stats["session_error"] = str(exc)[:100]

    def recycle(self) -> tuple[bool, Optional[str]]:
        if not self._recycle_lock.acquire(blocking=False):
            return False, "Recycle already in progress"
        try:
            if self.stop_event.is_set() or self.stats.get("status") != "live":
                return False, "Sticker session is not live"

            with self._pool_lock:
                old_socks = list(self.sockets)
                n = len(old_socks)
                for i in range(n):
                    self.sockets[i] = None

            for s in old_socks:
                if s:
                    try:
                        s.disconnect()
                    except Exception:
                        pass

            with self._listen_lock:
                self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

            ok = 0
            last_err = None
            for i in range(n):
                if self.stop_event.is_set():
                    break
                try:
                    new_s = self._connect(f"recycle{i}", max_retries=2, retry_delay=1.5)
                    with self._pool_lock:
                        if i < len(self.sockets):
                            old_slot = self.sockets[i]
                            self.sockets[i] = new_s
                            if old_slot:
                                try:
                                    old_slot.disconnect()
                                except Exception:
                                    pass
                            ok += 1
                        else:
                            new_s.disconnect()
                except Exception as exc:
                    last_err = str(exc)[:90]
                if i < n - 1 and self.stop_event.wait(0.6):
                    break

            with self._stats_lock:
                self.stats["recycles"] = int(self.stats.get("recycles", 0)) + 1
                if ok == 0 and n > 0:
                    self.stats["last_error"] = f"recycle failed: {last_err or 'no sockets'}"
                elif ok < n:
                    self.stats["last_error"] = f"recycle {ok}/{n} sockets ({last_err or ''})".strip()

            if ok == 0 and n > 0:
                return False, last_err or "No sockets reconnected during recycle"
            append_panel_log(f"Sticker:{self.data.get('session_name', '?')}", f"Sticker recycle complete ({ok}/{n} sockets)")
            return True, None
        finally:
            self._recycle_lock.release()

    def _ws_recycle_loop(self):
        if WS_WORKER_RECYCLE_SEC <= 0:
            return
        while not self.stop_event.is_set():
            if self.stop_event.wait(WS_WORKER_RECYCLE_SEC):
                break
            if self.stop_event.is_set() or self.stats.get("status") != "live":
                continue
            self.recycle()

    def stop(self):
        if self.stats.get("status") == "stopped":
            return
        self.stop_event.set()
        with self._stats_lock:
            self.stats["status"] = "stopping"
        self._cleanup()
        append_panel_log(f"Sticker:{self.data.get('session_name', '?')}", "Stopped")

    def _cleanup(self):
        with self._pool_lock:
            socks = list(self.sockets)
            self.sockets = [None] * len(self.sockets)
        for s in socks:
            if s:
                try:
                    s.disconnect()
                except Exception:
                    pass

        for t in (self.msg_thread, self.rotate_thread, self.health_thread, self.recycle_thread):
            if t and t.is_alive():
                t.join(timeout=1.5)
        with self._listen_lock:
            self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

        with self._stats_lock:
            self.stats["status"] = "stopped"

    def get_stats(self) -> dict:
        if self._stats_lock.acquire(timeout=0.05):
            try:
                s = dict(self.stats)
            finally:
                self._stats_lock.release()
        else:
            s = dict(self.stats)

        if self._pool_lock.acquire(timeout=0.05):
            try:
                live = sum(1 for x in self.sockets if x is not None) if self.sockets else 0
                total = len(self.sockets) if self.sockets else self.pool_size
            finally:
                self._pool_lock.release()
        else:
            live = 0
            total = self.pool_size

        s["uptime"] = int(time.time() - s["start_time"]) if (s.get("start_time") and s.get("status") == "live") else 0
        s["sockets_live"] = live
        s["sockets_total"] = total
        s["socket_pool"] = self.pool_size
        return s


# ======================== NC LOOPER (igrapiweb, same engine as #6) ========================

class NcSessionWorker:
    """Dedicated, separate nickname/title-looping engine. Reuses the exact same socket-pool,
    rotation, health-check and auto-recycle machinery as WsSessionWorker (section 6) and
    StickerSessionWorker (6B), but its only job is renaming — it never sends any message, so
    its socket pool is never busy with flood sends and renames fire on schedule at full,
    consistent speed. igrapiweb supports this natively via sock.rename_group(thread_id, name) —
    it's the same call section 6's own built-in rename loop already uses."""

    def __init__(self, data: dict):
        self.data = data
        self.stop_event = threading.Event()
        self.rename_thread = None
        self.rotate_thread = None
        self.health_thread = None
        self.recycle_thread = None
        self.listen_threads = []
        self._listen_lock = threading.Lock()
        self._recycle_lock = threading.Lock()
        self.pool_size = clamp_socket_pool(self.data.get("socket_pool", WS_SOCKET_POOL))
        self.data["socket_pool"] = self.pool_size
        self.sockets = []
        self.socket_locks = []
        self._pool_lock = threading.Lock()
        self._rr_idx = 0
        self._rr_lock = threading.Lock()

        if "ua" not in self.data or not self.data["ua"]:
            self.data["ua"] = random.choice(WS_UA_POOL)

        if "device_id" not in self.data or not self.data["device_id"]:
            seed = self.data.get("session_name", self.data["session_id"][:16])
            self.data["device_id"] = hashlib.md5(seed.encode(), usedforsecurity=False).hexdigest()
        self._device_id = self.data["device_id"]

        self.stats = {
            "renames": 0,
            "nickname_changes": 0,
            "failed": 0,
            "recycles": 0,
            "start_time": None,
            "status": "stopped",
            "last_error": None,
            "session_status": None,
            "session_error": None,
        }
        self._stats_lock = threading.Lock()

    def build_gc_name(self) -> str:
        return format_nc_title(self.data.get("gc_name_text") or "GC")

    def build_nickname(self) -> str:
        """Unlike format_nc_title (fixed WS_GC_EMOJI), this picks a fresh random emoji from
        WS_EMOJI_POOL on every call, so each nickname rename looks different."""
        base = str(self.data.get("nickname_text") or "").strip() or "Nick"
        emoji = random.choice(WS_EMOJI_POOL)
        return f"{base} <{emoji}>"[:40]

    def _make_factory_kwargs(self) -> dict:
        base = {"sessionid": self.data["session_id"], "user_agent": self.data["ua"]}
        if "device_id" in _MWS_PARAMS:
            base["device_id"] = self._device_id
        elif "device" in _MWS_PARAMS:
            base["device"] = self._device_id
        elif "device_dict" in _MWS_PARAMS:
            base["device_dict"] = self._device_id
        return base

    def _connect(self, label: str, max_retries: int = 2, retry_delay: float = 1.5):
        if not IGRAPIWEB_AVAILABLE or make_ig_web_socket is None:
            raise RuntimeError("igrapiweb is not installed in this environment.")
        err = None
        base_kwargs = self._make_factory_kwargs()
        for attempt in range(max_retries):
            if self.stop_event.is_set():
                raise RuntimeError("stopped")
            for mode in ("dgw", "iris"):
                try:
                    try:
                        s = make_ig_web_socket(**base_kwargs)
                    except TypeError:
                        s = make_ig_web_socket(
                            sessionid=self.data["session_id"],
                            user_agent=self.data["ua"],
                        )
                    s.connect(dm_receive=mode)
                    _apply_sock_timeout(s, 8.0)
                    lt = threading.Thread(target=self._listen_loop, args=(s,), daemon=True)
                    lt.start()
                    with self._listen_lock:
                        self.listen_threads = [t for t in self.listen_threads if t.is_alive()]
                        self.listen_threads.append(lt)
                    return s
                except Exception as exc:
                    err = exc
                    if "connack" in str(exc).lower():
                        append_panel_log(f"NC:{self.data.get('session_name', '?')}", f"connack on {mode} ({label})")
                        time.sleep(retry_delay)
                        continue
            if attempt < max_retries - 1:
                time.sleep(retry_delay)
        raise RuntimeError(f"{label}: {err}")

    def _listen_loop(self, sock):
        try:
            sock.listen()
        except Exception as exc:
            append_panel_log(f"NC:{self.data.get('session_name', '?')}", f"listen error: {str(exc)[:100]}")

    def _seed_pool(self) -> int:
        n = clamp_socket_pool(self.data.get("socket_pool", self.pool_size))
        with self._pool_lock:
            self.pool_size = n
            self.data["socket_pool"] = n
            self.sockets = [None] * n
            self.socket_locks = [threading.Lock() for _ in range(n)]
        ok = 0
        last_err = None
        for i in range(n):
            try:
                s = self._connect(f"pool{i}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if i < len(self.sockets):
                        with self.socket_locks[i]:
                            self.sockets[i] = s
                        ok += 1
                    else:
                        s.disconnect()
            except Exception as exc:
                last_err = str(exc)[:100]
            if i < n - 1:
                time.sleep(0.8)
        if ok == 0:
            raise RuntimeError(last_err or "no sockets connected")
        return ok

    def set_socket_pool_size(self, new_count: int) -> int:
        target = clamp_socket_pool(new_count)
        extra_socks = []
        with self._pool_lock:
            self.data["socket_pool"] = target
            self.pool_size = target
            if not self.sockets:
                return target

            current = len(self.sockets)
            if target == current:
                return target

            if target < current:
                extra_socks = self.sockets[target:]
                self.sockets = self.sockets[:target]
                self.socket_locks = self.socket_locks[:target]
            else:
                add_n = target - current
                self.sockets.extend([None] * add_n)
                self.socket_locks.extend(threading.Lock() for _ in range(add_n))
                if not self.stop_event.is_set() and self.stats.get("status") == "live":
                    threading.Thread(
                        target=self._grow_pool_slots,
                        args=(current, target),
                        daemon=True,
                    ).start()
        for s in extra_socks:
            if s:
                try:
                    s.disconnect()
                except Exception:
                    pass
        return target

    def _grow_pool_slots(self, start_idx: int, end_idx: int):
        for i in range(start_idx, end_idx):
            if self.stop_event.is_set():
                break
            try:
                s = self._connect(f"grow{i}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if i < len(self.sockets):
                        with self.socket_locks[i]:
                            old = self.sockets[i]
                            self.sockets[i] = s
                        if old:
                            try:
                                old.disconnect()
                            except Exception:
                                pass
                    else:
                        s.disconnect()
            except Exception as exc:
                with self._stats_lock:
                    self.stats["last_error"] = f"grow@{i}: {str(exc)[:80]}"
            if i < end_idx - 1:
                time.sleep(0.8)

    def start(self):
        with self._stats_lock:
            if self.stats["status"] in ("live", "starting", "stopping"):
                return False, "Already running or stopping"
            self.stats["status"] = "starting"
            self.stats["last_error"] = None

        for old_t in (self.rename_thread, self.rotate_thread, self.health_thread, self.recycle_thread):
            if old_t and old_t.is_alive():
                old_t.join(timeout=2)

        with self._listen_lock:
            self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

        self.stop_event = threading.Event()
        self._rr_idx = 0

        try:
            ok = self._seed_pool()
        except Exception as exc:
            err_msg = str(exc)[:100]
            with self._stats_lock:
                self.stats["status"] = "error"
                self.stats["last_error"] = err_msg
            append_panel_log(f"NC:{self.data.get('session_name', '?')}", f"Start failed: {err_msg}")
            return False, err_msg

        with self._stats_lock:
            self.stats.update({
                "status": "live",
                "start_time": time.time(),
                "renames": 0,
                "nickname_changes": 0,
                "failed": 0,
                "recycles": 0,
                "last_error": None if ok == self.pool_size else f"only {ok}/{self.pool_size} sockets",
                "session_status": None,
                "session_error": None,
            })

        append_panel_log(f"NC:{self.data.get('session_name', '?')}", f"Live ({ok}/{self.pool_size} sockets)")
        self.rename_thread = threading.Thread(target=self._nc_loop, daemon=True)
        self.rotate_thread = threading.Thread(target=self._ws_rotate_loop, daemon=True)
        self.health_thread = threading.Thread(target=self._health_check_loop, daemon=True)
        self.recycle_thread = threading.Thread(target=self._ws_recycle_loop, daemon=True)
        self.rename_thread.start()
        self.rotate_thread.start()
        self.health_thread.start()
        self.recycle_thread.start()
        return True, None

    def _fire_action_rr(self, tid_str: str, action: str, value: str, stat_key: str) -> bool:
        """Round-robin an igrapiweb group action across the pool, retrying the next socket on
        failure. `action` is "title" (sock.rename_group) or "nickname" (sock.set_nickname)."""
        with self._pool_lock:
            n = len(self.sockets)
            if n == 0 or len(self.socket_locks) < n:
                return False
            with self._rr_lock:
                idx = self._rr_idx % n
                self._rr_idx = (self._rr_idx + 1) % n

        for offset in range(n):
            with self._pool_lock:
                if offset >= len(self.sockets):
                    break
                i = (idx + offset) % len(self.sockets)
                sock_lock = self.socket_locks[i]
            if not sock_lock.acquire(timeout=2.0):
                continue
            try:
                with self._pool_lock:
                    sock = self.sockets[i] if i < len(self.sockets) else None
                if sock is None:
                    continue
                if action == "nickname":
                    sock.set_nickname(tid_str, value)
                else:
                    sock.rename_group(tid_str, value)
                with self._stats_lock:
                    self.stats[stat_key] += 1
                return True
            except Exception as exc:
                err_str = str(exc).lower()
                with self._stats_lock:
                    self.stats["last_error"] = f"{action}@{tid_str}@{i}: {err_str[:80]}"
                if "timeout" in err_str or "timed out" in err_str:
                    with self._stats_lock:
                        self.stats["failed"] += 1
                    return False
                continue
            finally:
                sock_lock.release()

        with self._stats_lock:
            self.stats["failed"] += 1
        return False

    def _nc_loop(self):
        """Continuously loops the GC title and/or the (own) nickname, per rename_target —
        this is the worker's only job."""
        target = str(self.data.get("rename_target", "title")).strip().lower()
        do_title = target in ("title", "both")
        do_nick = target in ("nickname", "both")

        while not self.stop_event.is_set():
            r_min = max(0.05, float(self.data.get("rename_min", 5)))
            r_max = max(r_min, float(self.data.get("rename_max", 15)))
            if self.stop_event.wait(random.uniform(r_min, r_max)):
                break

            raw_tids = self.data.get("thread_ids")
            tids = parse_thread_ids(raw_tids) if isinstance(raw_tids, list) else []
            if not tids:
                single = str(self.data.get("thread_id", "")).strip()
                if single.isdigit():
                    tids = [single]
            if not tids:
                with self._stats_lock:
                    self.stats["last_error"] = "no thread_id configured"
                continue

            new_title = self.build_gc_name() if do_title else None
            nickname = self.build_nickname() if do_nick else ""

            for idx, tid_str in enumerate(tids):
                if self.stop_event.is_set():
                    break
                if do_title:
                    self._fire_action_rr(tid_str, "title", new_title, "renames")
                if do_nick and nickname:
                    self._fire_action_rr(tid_str, "nickname", nickname, "nickname_changes")
                if idx < len(tids) - 1 and self.stop_event.wait(RENAME_PER_THREAD_GAP_SEC):
                    break

    def _rotate_socket_at(self, idx: int):
        old = None
        with self._pool_lock:
            if idx >= len(self.sockets):
                return
            sock_lock = self.socket_locks[idx]
            if sock_lock.acquire(timeout=2.0):
                try:
                    old = self.sockets[idx]
                    self.sockets[idx] = None
                finally:
                    sock_lock.release()
            else:
                old = self.sockets[idx]
                self.sockets[idx] = None
        if old:
            try:
                old.disconnect()
            except Exception:
                pass
        backoff = 5
        while not self.stop_event.is_set():
            try:
                new = self._connect(f"rot{idx}", max_retries=2, retry_delay=1.5)
                with self._pool_lock:
                    if idx < len(self.sockets):
                        self.sockets[idx] = new
                        return
                try:
                    new.disconnect()
                except Exception:
                    pass
                return
            except Exception as exc:
                with self._stats_lock:
                    self.stats["last_error"] = f"rot{idx}: {str(exc)[:80]}"
                if self.stop_event.wait(backoff):
                    return
                backoff = min(backoff * 2, 60)

    def _ws_rotate_loop(self):
        with self._pool_lock:
            n = len(self.sockets)
        if n == 0:
            return
        base = time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX)
        next_rotate = [
            base + i * random.uniform(300, 900) + random.uniform(0, 120)
            for i in range(n)
        ]
        while not self.stop_event.is_set():
            now = time.monotonic()
            with self._pool_lock:
                curr_n = len(self.sockets)
            for i in range(curr_n):
                if self.stop_event.is_set():
                    break
                if i >= len(next_rotate):
                    next_rotate.append(time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX))
                if now >= next_rotate[i]:
                    self._rotate_socket_at(i)
                    next_rotate[i] = time.monotonic() + random.uniform(WS_ROTATE_MIN, WS_ROTATE_MAX)
            if self.stop_event.wait(5):
                break

    def _health_check_loop(self):
        while not self.stop_event.is_set():
            wait = random.uniform(WS_HEALTH_CHECK_MIN, WS_HEALTH_CHECK_MAX)
            if self.stop_event.wait(wait):
                break

            with self._pool_lock:
                sock = next((s for s in self.sockets if s is not None), None)
            if sock is None:
                with self._stats_lock:
                    self.stats["session_status"] = "error"
                    self.stats["session_error"] = "no live socket"
                continue

            try:
                health = sock.session_health()
                web = health.get("web") if isinstance(health, dict) else None
                logged_out = bool(health.get("logged_out", False)) if isinstance(health, dict) else False

                with self._stats_lock:
                    if logged_out:
                        self.stats["session_status"] = "logged_out"
                        self.stats["session_error"] = "logged_out=True"
                    elif web == "walled":
                        self.stats["session_status"] = "walled"
                        self.stats["session_error"] = "web=walled"
                    elif web == "ok":
                        self.stats["session_status"] = "ok"
                        self.stats["session_error"] = None
                    else:
                        self.stats["session_status"] = "error"
                        self.stats["session_error"] = f"unknown health: {health}"
            except Exception as exc:
                with self._stats_lock:
                    self.stats["session_status"] = "error"
                    self.stats["session_error"] = str(exc)[:100]

    def recycle(self) -> tuple[bool, Optional[str]]:
        if not self._recycle_lock.acquire(blocking=False):
            return False, "Recycle already in progress"
        try:
            if self.stop_event.is_set() or self.stats.get("status") != "live":
                return False, "NC session is not live"

            with self._pool_lock:
                old_socks = list(self.sockets)
                n = len(old_socks)
                for i in range(n):
                    self.sockets[i] = None

            for s in old_socks:
                if s:
                    try:
                        s.disconnect()
                    except Exception:
                        pass

            with self._listen_lock:
                self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

            ok = 0
            last_err = None
            for i in range(n):
                if self.stop_event.is_set():
                    break
                try:
                    new_s = self._connect(f"recycle{i}", max_retries=2, retry_delay=1.5)
                    with self._pool_lock:
                        if i < len(self.sockets):
                            old_slot = self.sockets[i]
                            self.sockets[i] = new_s
                            if old_slot:
                                try:
                                    old_slot.disconnect()
                                except Exception:
                                    pass
                            ok += 1
                        else:
                            new_s.disconnect()
                except Exception as exc:
                    last_err = str(exc)[:90]
                if i < n - 1 and self.stop_event.wait(0.6):
                    break

            with self._stats_lock:
                self.stats["recycles"] = int(self.stats.get("recycles", 0)) + 1
                if ok == 0 and n > 0:
                    self.stats["last_error"] = f"recycle failed: {last_err or 'no sockets'}"
                elif ok < n:
                    self.stats["last_error"] = f"recycle {ok}/{n} sockets ({last_err or ''})".strip()

            if ok == 0 and n > 0:
                return False, last_err or "No sockets reconnected during recycle"
            append_panel_log(f"NC:{self.data.get('session_name', '?')}", f"NC recycle complete ({ok}/{n} sockets)")
            return True, None
        finally:
            self._recycle_lock.release()

    def _ws_recycle_loop(self):
        if WS_WORKER_RECYCLE_SEC <= 0:
            return
        while not self.stop_event.is_set():
            if self.stop_event.wait(WS_WORKER_RECYCLE_SEC):
                break
            if self.stop_event.is_set() or self.stats.get("status") != "live":
                continue
            self.recycle()

    def stop(self):
        if self.stats.get("status") == "stopped":
            return
        self.stop_event.set()
        with self._stats_lock:
            self.stats["status"] = "stopping"
        self._cleanup()
        append_panel_log(f"NC:{self.data.get('session_name', '?')}", "Stopped")

    def _cleanup(self):
        with self._pool_lock:
            socks = list(self.sockets)
            self.sockets = [None] * len(self.sockets)
        for s in socks:
            if s:
                try:
                    s.disconnect()
                except Exception:
                    pass

        for t in (self.rename_thread, self.rotate_thread, self.health_thread, self.recycle_thread):
            if t and t.is_alive():
                t.join(timeout=1.5)
        with self._listen_lock:
            self.listen_threads = [t for t in self.listen_threads if t.is_alive()]

        with self._stats_lock:
            self.stats["status"] = "stopped"

    def get_stats(self) -> dict:
        if self._stats_lock.acquire(timeout=0.05):
            try:
                s = dict(self.stats)
            finally:
                self._stats_lock.release()
        else:
            s = dict(self.stats)

        if self._pool_lock.acquire(timeout=0.05):
            try:
                live = sum(1 for x in self.sockets if x is not None) if self.sockets else 0
                total = len(self.sockets) if self.sockets else self.pool_size
            finally:
                self._pool_lock.release()
        else:
            live = 0
            total = self.pool_size

        s["uptime"] = int(time.time() - s["start_time"]) if (s.get("start_time") and s.get("status") == "live") else 0
        s["sockets_live"] = live
        s["sockets_total"] = total
        s["socket_pool"] = self.pool_size
        return s


# ======================== GROUP CREATOR LOOP ========================

def is_creator_running(job_id: str) -> bool:
    with tasks_lock:
        return bool(group_creator_jobs.get(job_id, {}).get("running", False))


def set_creator_running(job_id: str, running: bool):
    with tasks_lock:
        if job_id in group_creator_jobs:
            group_creator_jobs[job_id]["running"] = running


def log_creator(job_id: str, msg: str, created_id: Optional[str] = None, err: Optional[str] = None):
    with tasks_lock:
        job = group_creator_jobs.get(job_id)
        if not job:
            return
        job["last_event"] = msg
        job["last_update"] = datetime.now().strftime("%H:%M:%S")
        if created_id:
            job["created_ids"].append(created_id)
            job["created_count"] = len(job["created_ids"])
        if err:
            job["errors"].append(err)
    append_panel_log(f"GC_JOB {job_id}", msg)


def group_creator_loop(job_id: str):
    with tasks_lock:
        job = group_creator_jobs.get(job_id)
        if not job:
            return
        cl: Client = job["client"]
        count = int(job["count"])
        title_tpl = str(job["title_template"])
        target_name = str(job["target_name"])
        usernames = list(job["usernames"])
        send_ping = bool(job["send_ping"])
        min_cd = float(job["min_cooldown"])
        max_cd = float(job["max_cooldown"])

    log_creator(job_id, f"Resolving {len(usernames)} username(s)...")
    resolved_ids, failed_users = resolve_usernames_to_ids(cl, usernames)
    if failed_users:
        log_creator(job_id, f"Unresolved: {', '.join(failed_users)}", err="; ".join(failed_users))

    if len(resolved_ids) < 2:
        set_creator_running(job_id, False)
        log_creator(
            job_id,
            f"Need >=2 valid usernames (resolved {len(resolved_ids)})",
            err=f"Only resolved {len(resolved_ids)} user IDs from {usernames}",
        )
        return

    log_creator(job_id, f"Resolved {len(resolved_ids)} users; creating {count} group(s)")

    for idx in range(1, count + 1):
        if not is_creator_running(job_id):
            log_creator(job_id, "Stopped by user")
            return

        rendered_title = title_tpl.replace("{TARGET}", target_name).replace("{N}", str(idx)).strip()
        if not rendered_title:
            rendered_title = f"Group {idx}"

        made = False
        for attempt in range(1, MAX_RETRIES + 1):
            if not is_creator_running(job_id):
                return
            try:
                tid_str = _create_single_group(cl, rendered_title, resolved_ids, send_ping)
                log_creator(job_id, f"Created {idx}/{count} -> {tid_str}", created_id=tid_str)
                made = True
                break
            except Exception as exc:
                err_short = f"#{idx} attempt {attempt}: {str(exc)[:55]}"
                backoff = min(300, 35 * attempt + random.uniform(5, 15))
                log_creator(job_id, f"Rate/API backoff {backoff:.0f}s ({str(exc)[:30]})", err=err_short)
                slept = 0.0
                while slept < backoff and is_creator_running(job_id):
                    step = min(1.0, backoff - slept)
                    time.sleep(step)
                    slept += step

        if not made and is_creator_running(job_id):
            log_creator(job_id, f"Skipped group {idx}/{count} after retries")

        if idx < count and is_creator_running(job_id):
            delay = random.uniform(min_cd, max_cd)
            log_creator(job_id, f"Cooldown {delay:.1f}s before group {idx + 1}/{count}")
            slept = 0.0
            while slept < delay and is_creator_running(job_id):
                step = min(1.0, delay - slept)
                time.sleep(step)
                slept += step

    set_creator_running(job_id, False)
    with tasks_lock:
        done_n = group_creator_jobs.get(job_id, {}).get("created_count", 0)
    log_creator(job_id, f"Completed ({done_n}/{count} created)")


# ======================== WORKER LOOP & MULTI-GC SENDER ========================

def is_task_running(task_id: str) -> bool:
    with tasks_lock:
        return bool(active_tasks.get(task_id, {}).get("running", False))


def set_task_running(task_id: str, running: bool):
    with tasks_lock:
        if task_id in active_tasks:
            active_tasks[task_id]["running"] = running


def log_task(task_id: str, msg: str):
    with tasks_lock:
        task = active_tasks.get(task_id)
        if not task:
            return
        task["last_event"] = msg
        task["last_update"] = datetime.now().strftime("%H:%M:%S")
    append_panel_log(f"TASK {task_id}", msg)


def next_delay(speed_mode: str) -> float:
    """Fast mode: 8-10 seconds. Slow mode: 50-60 seconds."""
    if speed_mode == "fast":
        return random.uniform(8.0, 10.0)
    return random.uniform(50.0, 60.0)


def _rename_thread_by_session(session_id: str, ua: str, tid_str: str, nc_title: str) -> tuple[bool, str]:
    """Renames a single thread using WS socket (with REST fallback)."""
    if not nc_title:
        return True, ""
    err_msg = ""

    if IGRAPIWEB_AVAILABLE and make_ig_web_socket is not None:
        sock = None
        try:
            sock = make_ig_web_socket(sessionid=session_id, user_agent=ua)
            for mode in ("dgw", "iris"):
                try:
                    sock.connect(dm_receive=mode)
                    break
                except Exception:
                    continue
            _apply_sock_timeout(sock, 8.0)
            sock.rename_group(str(tid_str), nc_title[:75])
            return True, ""
        except Exception as exc:
            err_msg = str(exc)[:60]
        finally:
            if sock is not None:
                try:
                    sock.disconnect()
                except Exception:
                    pass

    try:
        resp = requests.post(
            f"https://www.instagram.com/api/v1/direct_v2/threads/{tid_str}/update_title/",
            headers={
                "User-Agent": ua,
                "X-IG-App-ID": "936619743392459",
                "Referer": f"https://www.instagram.com/direct/t/{tid_str}/",
            },
            cookies={"sessionid": session_id},
            data={"title": nc_title[:75]},
            timeout=10,
        )
        if resp.status_code in (200, 201):
            return True, ""
        err_msg = f"{err_msg}; HTTP {resp.status_code}".strip("; ")
    except Exception as exc:
        err_msg = f"{err_msg}; {str(exc)[:50]}".strip("; ")

    return False, err_msg


def _do_nc_after_send(
    task_id: str,
    cl: Optional[Client],
    session_id: Optional[str],
    ua: str,
    tid_str: str,
    nc_title: str,
):
    if not nc_title or not is_task_running(task_id):
        return
    if cl is not None:
        try:
            cl.direct_thread_update_title(int(tid_str), nc_title)
            log_task(task_id, f"NC updated {tid_str} -> {nc_title[:28]}")
        except Exception as exc:
            log_task(task_id, f"NC err {tid_str}: {str(exc)[:40]}")
    elif session_id:
        ok, err = _rename_thread_by_session(session_id, ua, tid_str, nc_title)
        if ok:
            log_task(task_id, f"NC updated {tid_str} -> {nc_title[:28]}")
        else:
            log_task(task_id, f"NC err {tid_str}: {err[:40]}")


def worker_loop(task_id: str):
    global GLOBAL_MESSAGES_SENT
    with tasks_lock:
        task = active_tasks.get(task_id)
        if not task:
            return
        cl: Optional[Client] = task.get("client")
        session_id: Optional[str] = task.get("session_id")
        ua: str = task.get("ua") or random.choice(WS_UA_POOL)
        thread_ids = list(task["thread_ids"])
        target_name = task["target_name"]
        speed_mode = task.get("speed_mode", "slow")
        use_nc = bool(task.get("use_nc", True))

    single_line_tpl = get_active_single_line_template()
    title_tpl = get_active_group_title_template()
    raw_nc = title_tpl.replace("{TARGET}", target_name).strip() or target_name.strip()
    nc_title = format_nc_title(raw_nc) if (use_nc and raw_nc) else ""
    round_num = 0

    while is_task_running(task_id):
        try:
            round_num += 1
            nc_label = "NC:ON" if use_nc else "NC:OFF"
            log_task(task_id, f"Round {round_num} started ({speed_mode}, {nc_label})")
            for tid_str in thread_ids:
                if not is_task_running(task_id):
                    break

                payload = build_expanded_message(single_line_tpl, target_name)

                sent = False
                for attempt in range(1, MAX_RETRIES + 1):
                    if not is_task_running(task_id):
                        break
                    try:
                        if cl is not None:
                            cl.direct_send(payload, thread_ids=[int(tid_str)])
                            sent = True
                        elif session_id:
                            s_ok, _, s_err = _send_and_rename_ws_gc(
                                session_id=session_id,
                                ua=ua,
                                tid_str=tid_str,
                                text_body=payload,
                                nc_title=None,
                            )
                            if not s_ok:
                                raise RuntimeError(s_err or "send failed")
                            sent = True
                        else:
                            raise RuntimeError("No sender client or session")

                        with tasks_lock:
                            GLOBAL_MESSAGES_SENT += 1
                            if task_id in active_tasks:
                                active_tasks[task_id]["msg_count"] += 1
                        log_task(task_id, f"Sent to {tid_str}")
                        break
                    except Exception as exc:
                        wait = 30 * attempt
                        log_task(task_id, f"Retry {attempt}/{MAX_RETRIES} ({str(exc)[:35]}) in {wait}s")
                        time.sleep(wait)

                if sent and use_nc and nc_title and is_task_running(task_id):
                    _do_nc_after_send(task_id, cl, session_id, ua, tid_str, nc_title)
                elif not sent and is_task_running(task_id):
                    log_task(task_id, f"Skipped thread {tid_str} after retries")

                delay = next_delay(speed_mode)
                log_task(task_id, f"Cooldown {delay:.1f}s ({speed_mode})")
                slept = 0.0
                while slept < delay and is_task_running(task_id):
                    step = min(1.0, delay - slept)
                    time.sleep(step)
                    slept += step
        except Exception as exc:
            log_task(task_id, f"Loop error: {str(exc)[:40]} (resting 60s)")
            time.sleep(60)

    log_task(task_id, "Stopped")


def is_multi_gc_running(job_id: str) -> bool:
    with tasks_lock:
        return bool(multi_gc_jobs.get(job_id, {}).get("running", False))


def set_multi_gc_running(job_id: str, running: bool):
    with tasks_lock:
        if job_id in multi_gc_jobs:
            multi_gc_jobs[job_id]["running"] = running


def log_multi_gc(job_id: str, msg: str, sent_inc: int = 0, rename_inc: int = 0):
    global GLOBAL_MESSAGES_SENT
    with tasks_lock:
        job = multi_gc_jobs.get(job_id)
        if not job:
            return
        if sent_inc > 0:
            job["msg_count"] += sent_inc
            GLOBAL_MESSAGES_SENT += sent_inc
        if rename_inc > 0:
            job["rename_count"] += rename_inc
        job["last_event"] = msg
        job["last_update"] = datetime.now().strftime("%H:%M:%S")
    append_panel_log(f"MGC {job_id}", msg)


def _send_and_rename_ws_gc(session_id: str, ua: str, tid_str: str, text_body: str, nc_title: Optional[str]) -> tuple[bool, bool, str]:
    """Sends text and optionally renames GC using WS socket (with REST fallback for send & rename)."""
    sent_ok = False
    renamed_ok = False
    err_msg = ""

    if IGRAPIWEB_AVAILABLE and make_ig_web_socket is not None:
        sock = None
        try:
            sock = make_ig_web_socket(sessionid=session_id, user_agent=ua)
            for mode in ("dgw", "iris"):
                try:
                    sock.connect(dm_receive=mode)
                    break
                except Exception:
                    continue
            _apply_sock_timeout(sock, 8.0)
            res = sock.send_message(str(tid_str), {"text": text_body})
            if isinstance(res, dict) and (res.get("ok") is True or "message_id" in str(res)):
                sent_ok = True
            else:
                sent_ok = True
        except Exception as exc:
            err_msg = str(exc)[:80]
        finally:
            if nc_title and sock is not None:
                try:
                    sock.rename_group(str(tid_str), nc_title[:75])
                    renamed_ok = True
                except Exception as exc:
                    err_msg = f"{err_msg}; nc:{str(exc)[:50]}".strip("; ")
            if sock is not None:
                try:
                    sock.disconnect()
                except Exception:
                    pass

    if not sent_ok:
        try:
            resp = requests.post(
                "https://www.instagram.com/api/v1/direct_v2/threads/broadcast/text/",
                headers={
                    "User-Agent": ua,
                    "X-IG-App-ID": "936619743392459",
                    "Referer": f"https://www.instagram.com/direct/t/{tid_str}/",
                },
                cookies={"sessionid": session_id},
                data={"thread_ids": f"[{tid_str}]", "text": text_body},
                timeout=10,
            )
            if resp.status_code in (200, 201):
                sent_ok = True
                err_msg = ""
            else:
                err_msg = f"HTTP {resp.status_code}"
        except Exception as exc:
            err_msg = str(exc)[:80]

    if nc_title and not renamed_ok:
        r_ok, r_err = _rename_thread_by_session(session_id, ua, tid_str, nc_title)
        if r_ok:
            renamed_ok = True
            err_msg = ""
        elif r_err:
            err_msg = f"{err_msg}; nc:{r_err}".strip("; ")

    return sent_ok, renamed_ok, err_msg


def multi_gc_loop(job_id: str):
    """Sends text to each GC, optionally changes that GC's name right after sending, then waits 8-10s (fast) or 50-60s (slow)."""
    with tasks_lock:
        job = multi_gc_jobs.get(job_id)
        if not job:
            return
        cl: Optional[Client] = job.get("client")
        session_id: Optional[str] = job.get("session_id")
        ua: str = job.get("ua") or random.choice(WS_UA_POOL)
        thread_ids = list(job["thread_ids"])
        target_name = job["target_name"]
        custom_text = (job.get("custom_text") or "").strip()
        nc_text = (job.get("nc_text") or "").strip()
        speed_mode = job.get("speed_mode", "slow")
        use_nc = bool(job.get("use_nc", True))

    single_line_tpl = get_active_single_line_template()
    title_tpl = get_active_group_title_template()
    round_num = 0

    while is_multi_gc_running(job_id):
        round_num += 1
        log_multi_gc(job_id, f"Round {round_num} ({speed_mode}, {'with NC' if use_nc else 'without NC'})")

        for tid_str in thread_ids:
            if not is_multi_gc_running(job_id):
                break

            if custom_text:
                emoji = random.choice(WS_EMOJI_POOL)
                payload = f"{custom_text} <{emoji}>{WS_FOOTER}"
            else:
                payload = build_expanded_message(single_line_tpl, target_name)

            nc_title = None
            if use_nc:
                base_nc = nc_text if nc_text else title_tpl
                raw_nc = base_nc.replace("{TARGET}", target_name).strip() or target_name.strip() or "GC"
                nc_title = format_nc_title(raw_nc)

            sent_ok = False
            renamed_ok = False
            last_err = ""

            if cl is not None:
                try:
                    cl.direct_send(payload, thread_ids=[int(tid_str)])
                    sent_ok = True
                except Exception as exc:
                    last_err = str(exc)[:60]

                if use_nc and nc_title:
                    try:
                        cl.direct_thread_update_title(int(tid_str), nc_title)
                        renamed_ok = True
                    except Exception as exc:
                        last_err = f"{last_err}; nc:{str(exc)[:40]}".strip("; ")
            elif session_id:
                sent_ok, renamed_ok, last_err = _send_and_rename_ws_gc(
                    session_id=session_id,
                    ua=ua,
                    tid_str=tid_str,
                    text_body=payload,
                    nc_title=nc_title if use_nc else None,
                )

            if sent_ok:
                status_str = f"Sent -> {tid_str}"
                if use_nc:
                    status_str += (" + NC" if renamed_ok else " (NC err)")
                log_multi_gc(job_id, status_str, sent_inc=1, rename_inc=1 if renamed_ok else 0)
            else:
                log_multi_gc(job_id, f"Err {tid_str}: {last_err[:45]}")

            if not is_multi_gc_running(job_id):
                break

            delay = next_delay(speed_mode)
            log_multi_gc(job_id, f"Next in {delay:.1f}s ({speed_mode})")
            slept = 0.0
            while slept < delay and is_multi_gc_running(job_id):
                step = min(0.5, delay - slept)
                time.sleep(step)
                slept += step

    log_multi_gc(job_id, "Stopped")


# ======================== REQUEST SCHEMAS ========================

# ======================== FORWARD SELECTED MESSAGE (repeat in GC) ========================
# igrapiweb / instagrapi expose no native "forward" call, so this re-sends a COPY of the selected
# text message on a timer (text messages only).

FORWARD_MIN_CUSTOM_INTERVAL = 0.1     # seconds (custom interval floor)
FORWARD_MAX_TEXT_LEN = 1000


def is_forward_running(job_id: str) -> bool:
    with tasks_lock:
        return bool(forward_jobs.get(job_id, {}).get("running", False))


def set_forward_running(job_id: str, running: bool):
    with tasks_lock:
        if job_id in forward_jobs:
            forward_jobs[job_id]["running"] = running


def log_forward(job_id: str, msg: str, sent_inc: int = 0, to_panel: bool = True, rename_inc: int = 0):
    global GLOBAL_MESSAGES_SENT
    with tasks_lock:
        job = forward_jobs.get(job_id)
        if not job:
            return
        if sent_inc > 0:
            job["msg_count"] += sent_inc
            GLOBAL_MESSAGES_SENT += sent_inc
        if rename_inc > 0:
            job["rename_count"] = job.get("rename_count", 0) + rename_inc
        job["last_event"] = msg
        job["last_update"] = datetime.now().strftime("%H:%M:%S")
    if to_panel:
        append_panel_log(f"FWD {job_id}", msg)


def _forward_sleep(job_id: str, seconds: float):
    slept = 0.0
    while slept < seconds and is_forward_running(job_id):
        step = min(1.0, seconds - slept)
        time.sleep(step)
        slept += step


def fetch_thread_messages(cl, session_id: Optional[str], ua: Optional[str], tid_str: str, limit: int = 25) -> list[dict]:
    """Recent messages of one thread, newest first: id / sender / is_me / type / text / time / forwardable."""
    out: list[dict] = []
    limit = max(5, min(int(limit), 50))

    def _fmt(ts) -> str:
        try:
            if isinstance(ts, (int, float)):
                ts = datetime.fromtimestamp(ts / 1_000_000 if ts > 1e14 else ts)
            return ts.strftime("%d %b %H:%M")
        except Exception:
            return ""

    if cl is not None:
        msgs = cl.direct_messages(int(tid_str), amount=limit)
        my_id = str(getattr(cl, "user_id", "") or "")
        for m in msgs:
            text = (getattr(m, "text", None) or "").strip()
            mtype = str(getattr(m, "item_type", None) or "text")
            sender = str(getattr(m, "user_id", "") or "")
            is_me = bool(getattr(m, "is_sent_by_viewer", False)) or (bool(my_id) and sender == my_id)
            out.append({
                "id": str(m.id), "sender": sender, "is_me": is_me, "type": mtype, "text": text,
                "time": _fmt(getattr(m, "timestamp", None)),
                "forwardable": bool(text) and mtype == "text",
            })
        return out

    sid = clean_session_id(session_id or "")
    if not sid:
        raise RuntimeError("Missing login / session ID.")
    my_id = sid.replace("%3A", ":").split(":")[0]
    headers = {
        "User-Agent": ua or random.choice(WS_UA_POOL),
        "X-IG-App-ID": "936619743392459",
        "Accept": "application/json, text/plain, */*",
        "Referer": f"https://www.instagram.com/direct/t/{tid_str}/",
    }
    last_err = ""
    for base in ("https://www.instagram.com", "https://i.instagram.com"):
        try:
            resp = requests.get(
                f"{base}/api/v1/direct_v2/threads/{tid_str}/?limit={limit}",
                headers=headers, cookies={"sessionid": sid}, timeout=12,
            )
            if resp.status_code != 200:
                last_err = f"HTTP {resp.status_code}"
                continue
            items = (resp.json().get("thread") or {}).get("items") or []
            for it in items[:limit]:
                text = str(it.get("text") or "").strip()
                mtype = str(it.get("item_type") or "text")
                sender = str(it.get("user_id") or "")
                out.append({
                    "id": str(it.get("item_id") or ""), "sender": sender,
                    "is_me": bool(my_id) and sender == my_id, "type": mtype, "text": text,
                    "time": _fmt(it.get("timestamp")),
                    "forwardable": bool(text) and mtype == "text",
                })
            return out
        except Exception as exc:
            last_err = str(exc)[:80]
    raise RuntimeError(last_err or "empty response")


def send_native_forward(sock, to_thread_id: str, text: str, from_thread_id: str, from_own: bool) -> None:
    """Send `text` as a real Instagram *forward* (shows the 'Forwarded' label).

    igrapiweb's text-send mutation carries `forwarded_from_thread_id` / `is_forwarded_from_own_message`
    but its public API always leaves them empty, so we build the same mutation and fill them in.
    """
    from igrapiweb.graphql import build_text_send_variables, web_graphql_call

    to_short = sock._short_thread_id(to_thread_id)
    referer = f"https://www.instagram.com/direct/t/{to_thread_id}/"
    variables = build_text_send_variables(to_short, text)
    variables["forwarded_from_thread_id"] = str(sock._short_thread_id(from_thread_id))
    variables["is_forwarded_from_own_message"] = bool(from_own)

    last = None
    for force_tokens in (False, True):          # second attempt re-scrapes the web tokens
        last = web_graphql_call(
            sock.cookies, "text_send", variables,
            proxy=sock.proxy, referer=referer,
            tokens=sock._gql_token_bundle(force=force_tokens),
        )
        if isinstance(last, dict) and last.get("data") and not last.get("errors"):
            return
    detail = ""
    if isinstance(last, dict):
        errs = last.get("errors")
        detail = (str(errs[0].get("message")) if errs and isinstance(errs[0], dict) else str(last))[:70]
    raise RuntimeError(f"Instagram rejected the forward ({detail or 'no data'})")


def forward_loop(job_id: str):
    with tasks_lock:
        job = forward_jobs.get(job_id)
        if not job:
            return
        cl = job.get("client")
        session_id = job.get("session_id")
        ua = job.get("ua") or random.choice(WS_UA_POOL)
        thread_ids = list(job["thread_ids"])
        text = job["text"]
        speed_mode = job.get("speed_mode", "slow")
        interval = job.get("interval_sec")
        max_count = job.get("max_count")
        mode = job.get("mode", "copy")
        source_thread_id = job.get("source_thread_id")
        from_own = bool(job.get("from_own", False))
        use_nc = bool(job.get("use_nc", False))
        nc_text = (job.get("nc_text") or "").strip()
        target_name = (job.get("target_name") or "").strip()

    rename_sid = session_id or clean_session_id((getattr(cl, "sessionid", "") or "") if cl is not None else "")

    def _nc_title() -> str:
        base = nc_text if nc_text else get_active_group_title_template()
        raw = base.replace("{TARGET}", target_name).strip() or target_name or "GC"
        return format_nc_title(raw)

    def _rename_gc(tid_str: str) -> tuple[bool, str]:
        """NC: rename this GC (saved account first, web session as fallback)."""
        title = _nc_title()
        err = ""
        if cl is not None:
            try:
                cl.direct_thread_update_title(int(tid_str), title)
                return True, ""
            except Exception as exc:
                err = str(exc)[:40]
        if rename_sid:
            r_ok, r_err = _rename_thread_by_session(rename_sid, ua, tid_str, title)
            if r_ok:
                return True, ""
            err = r_err or err
        return False, err or "no rename method"

    fwd_sock = None
    if mode == "forward":
        try:
            fsid = session_id or clean_session_id((getattr(cl, "sessionid", "") or "") if cl is not None else "")
            if not fsid:
                raise RuntimeError("no session ID available")
            fwd_sock = make_ig_web_socket(sessionid=fsid, user_agent=ua)
        except Exception as exc:
            log_forward(job_id, f"Cannot start native forward: {str(exc)[:60]}")
            set_forward_running(job_id, False)
            return
    verb = "Forwarded" if mode == "forward" else "Copied"

    def _live():
        """Current speed / custom interval / change counter (the adjust endpoint edits these while running)."""
        with tasks_lock:
            j = forward_jobs.get(job_id, {})
            return j.get("speed_mode", "slow"), j.get("interval_sec"), j.get("delay_ver", 0)

    def _chatty() -> bool:
        iv = _live()[1]
        return not (iv and iv < 1.0)                 # sub-second gaps: keep the panel log quiet

    def _delay() -> float:
        spd, iv, _ = _live()
        if iv:
            return max(FORWARD_MIN_CUSTOM_INTERVAL, iv * random.uniform(0.9, 1.15))
        return next_delay(spd)

    def _wait_next(t_ref: float):
        """Wait until t_ref + delay. A live delay change re-times the wait from the last send."""
        ver = _live()[2]
        d = _delay()
        target = t_ref + d
        if _chatty():
            log_forward(job_id, f"Next in {d:.1f}s")
        while is_forward_running(job_id):
            remaining = target - time.time()
            if remaining <= 0:
                return
            time.sleep(min(0.2, remaining))
            cur = _live()[2]
            if cur != ver:
                ver = cur
                target = t_ref + _delay()

    sent_total = 0
    finished_by_count = False
    log_forward(job_id, f"Started {mode} {'with NC' if use_nc else 'without NC'} ({len(thread_ids)} GC(s), {'custom ' + str(interval) + 's' if interval else speed_mode})")

    while is_forward_running(job_id) and not finished_by_count:
        for tid_str in thread_ids:
            if not is_forward_running(job_id):
                break
            ok, last_err = False, ""
            for attempt in range(1, MAX_RETRIES + 1):
                if not is_forward_running(job_id):
                    break
                try:
                    if fwd_sock is not None:
                        send_native_forward(fwd_sock, tid_str, text, source_thread_id, from_own)
                    elif cl is not None:
                        cl.direct_send(text, thread_ids=[int(tid_str)])
                    elif session_id:
                        s_ok, _, s_err = _send_and_rename_ws_gc(
                            session_id=session_id, ua=ua, tid_str=tid_str, text_body=text, nc_title=None,
                        )
                        if not s_ok:
                            raise RuntimeError(s_err or "send failed")
                    else:
                        raise RuntimeError("No sender client or session")
                    ok = True
                    break
                except Exception as exc:
                    last_err = str(exc)[:45]
                    wait = min(30 * attempt, 120)
                    log_forward(job_id, f"Retry {attempt}/{MAX_RETRIES} ({last_err}) in {wait}s")
                    _forward_sleep(job_id, wait)

            if ok:
                sent_total += 1
                suffix = f"/{max_count}" if max_count else ""
                nc_note, renamed = "", False
                if use_nc and is_forward_running(job_id):
                    renamed, nc_err = _rename_gc(tid_str)
                    nc_note = " + NC" if renamed else f" (NC err: {nc_err[:30]})"
                log_forward(
                    job_id, f"{verb} to {tid_str} ({sent_total}{suffix}){nc_note}",
                    sent_inc=1, rename_inc=1 if renamed else 0, to_panel=_chatty(),
                )
                if max_count and sent_total >= max_count:
                    finished_by_count = True
                    break
            elif is_forward_running(job_id):
                log_forward(job_id, f"Skipped {tid_str}: {last_err}")

            if not is_forward_running(job_id):
                break
            _wait_next(time.time())

    set_forward_running(job_id, False)
    log_forward(job_id, f"Finished ({sent_total} sent)" if finished_by_count else "Stopped")


class StartForwardReq(BaseModel):
    username: Optional[str] = None
    ws_uid: Optional[str] = None
    session_id: Optional[str] = None
    thread_ids: list[str]
    text: str
    speed_mode: Optional[str] = "slow"
    interval_sec: Optional[float] = None
    max_count: Optional[int] = None
    mode: Optional[str] = "forward"            # "forward" = native Forwarded message, "copy" = plain re-send
    source_thread_id: Optional[str] = None     # GC the selected message was read from
    from_own: Optional[bool] = False           # was the selected message sent by this account
    use_nc: Optional[bool] = False             # rename each GC right after forwarding into it
    nc_text: Optional[str] = ""                # GC name to use (blank = Group Name Template)
    target_name: Optional[str] = ""            # replaces {TARGET} in the NC title


class ForwardAdjustReq(BaseModel):
    delta: Optional[float] = None          # +/- seconds on the current delay
    speed_mode: Optional[str] = None       # switch to the fast / slow preset
    interval_sec: Optional[float] = None   # set an exact custom interval


class SessionLoginReq(BaseModel):
    session_id: str


class PasswordLoginReq(BaseModel):
    username: str
    password: str
    two_factor_code: Optional[str] = None


class StartTaskReq(BaseModel):
    username: Optional[str] = None
    ws_uid: Optional[str] = None
    session_id: Optional[str] = None
    thread_ids: list[str]
    target_name: str
    speed_mode: Optional[str] = "slow"
    use_nc: Optional[bool] = True


class StartMultiGcReq(BaseModel):
    username: Optional[str] = None
    ws_uid: Optional[str] = None
    session_id: Optional[str] = None
    thread_ids: list[str]
    target_name: Optional[str] = ""
    custom_text: Optional[str] = ""
    nc_text: Optional[str] = ""
    speed_mode: Optional[str] = "slow"
    use_nc: Optional[bool] = True


class TemplateReq(BaseModel):
    template: str
    group_title_template: Optional[str] = None


class CreateGroupsReq(BaseModel):
    username: str
    count: int = 1
    title_template: Optional[str] = None
    target_name: Optional[str] = ""
    usernames: list[str] = []
    send_ping: Optional[bool] = True
    min_cooldown: Optional[float] = 25.0
    max_cooldown: Optional[float] = 45.0


class AddUserToGroupReq(BaseModel):
    username: str
    thread_ids: list[str]
    member_input: str
    cooldown_sec: Optional[float] = 25.0


class InviteLinksReq(BaseModel):
    username: Optional[str] = None
    ws_uid: Optional[str] = None
    session_id: Optional[str] = None
    thread_ids: list[str] = []
    fetch_all_gcs: Optional[bool] = False
    reset_links: Optional[bool] = False


class WsAddReq(BaseModel):
    session_name: Optional[str] = None
    session_id: str
    gc_name_text: str
    msg_text: str
    thread_id: str
    thread_ids: Optional[list[str]] = None
    socket_pool: Optional[int] = None
    delay_min: float = 0.1
    delay_max: float = 0.2
    rename_min: float = 5.0
    rename_max: float = 15.0
    auto_start: Optional[bool] = True


class WsAdjustReq(BaseModel):
    msg_delta: Optional[float] = None
    rename_delta: Optional[float] = None


class WsSocketsReq(BaseModel):
    socket_pool: int


class StickerAddReq(BaseModel):
    session_name: Optional[str] = None
    session_id: str
    thread_id: str
    image_base64: str
    socket_pool: Optional[int] = None
    delay_min: float = 2.0
    delay_max: float = 4.0
    auto_start: Optional[bool] = True


class StickerAdjustReq(BaseModel):
    msg_delta: Optional[float] = None


class StickerSocketsReq(BaseModel):
    socket_pool: int


class NcAddReq(BaseModel):
    session_name: Optional[str] = None
    session_id: str
    gc_name_text: Optional[str] = None
    nickname_text: Optional[str] = None
    rename_target: str = "title"  # "title" | "nickname" | "both"
    thread_id: str
    thread_ids: Optional[list[str]] = None
    socket_pool: Optional[int] = None
    rename_min: float = 5.0
    rename_max: float = 15.0
    auto_start: Optional[bool] = True


class NcAdjustReq(BaseModel):
    rename_delta: Optional[float] = None


class NcSocketsReq(BaseModel):
    socket_pool: int


# ======================== AUTH / SESSION RESOLUTION ========================

def _resolve_sender_auth(username: Optional[str], ws_uid: Optional[str], session_id: Optional[str]):
    """Returns (client_or_none, session_id_or_none, ua_or_none, label)."""
    raw_sid = clean_session_id(session_id or "")
    if raw_sid:
        return None, raw_sid, random.choice(WS_UA_POOL), "sessionid"

    uid_clean = (ws_uid or "").strip()
    if uid_clean:
        with ws_lock:
            w = ws_sessions.get(uid_clean)
        if not w:
            raise RuntimeError(f"WS session '{uid_clean}' not found.")
        return None, clean_session_id(w.data.get("session_id", "")), w.data.get("ua"), f"WS:{w.data.get('session_name', uid_clean)}"

    uname = (username or "").strip().lstrip("@")
    if uname:
        cl = get_or_resume_client(uname)
        return cl, None, None, f"@{uname}"

    with ws_lock:
        first_w = next(iter(ws_sessions.values()), None)
    if first_w and first_w.data.get("session_id"):
        return None, clean_session_id(first_w.data["session_id"]), first_w.data.get("ua"), f"WS:{first_w.data.get('session_name', 'ws')}"

    raise RuntimeError("Select a WS login session, saved account, or enter a Session ID.")


# ======================== LIFESPAN & APP ========================

@asynccontextmanager
async def lifespan(app: FastAPI):
    saved_ws = load_ws_sessions_disk()
    with ws_lock:
        for uid, rec in saved_ws.items():
            if isinstance(rec, dict) and rec.get("session_id") and rec.get("thread_id"):
                rec["_uid"] = uid
                ws_sessions[uid] = WsSessionWorker(rec)
        to_start = [(uid, w) for uid, w in ws_sessions.items() if w.data.get("auto_start", False)]
    for uid, w in to_start:
        threading.Thread(target=w.start, daemon=True).start()

    saved_stickers = load_sticker_sessions_disk()
    with sticker_lock:
        for uid, rec in saved_stickers.items():
            if isinstance(rec, dict) and rec.get("session_id") and rec.get("thread_id") and rec.get("sticker_path"):
                rec["_uid"] = uid
                sticker_sessions[uid] = StickerSessionWorker(rec)
        sticker_to_start = [(uid, w) for uid, w in sticker_sessions.items() if w.data.get("auto_start", False)]
    for uid, w in sticker_to_start:
        threading.Thread(target=w.start, daemon=True).start()

    saved_nc = load_nc_sessions_disk()
    with nc_lock:
        for uid, rec in saved_nc.items():
            if isinstance(rec, dict) and rec.get("session_id") and rec.get("thread_id") and (rec.get("gc_name_text") or rec.get("nickname_text")):
                rec["_uid"] = uid
                nc_sessions[uid] = NcSessionWorker(rec)
        nc_to_start = [(uid, w) for uid, w in nc_sessions.items() if w.data.get("auto_start", False)]
    for uid, w in nc_to_start:
        threading.Thread(target=w.start, daemon=True).start()

    append_panel_log("SYS", "Panel server initialized")
    yield


app = FastAPI(title="IG Web Controller", lifespan=lifespan)


# ======================== API ROUTES ========================

@app.get("/api/state")
async def api_state(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    cpu = psutil.cpu_percent(interval=None)
    ram = psutil.virtual_memory()
    proc_mb = psutil.Process(os.getpid()).memory_info().rss / (1024 * 1024)

    tasks_view = []
    multi_gc_view = []
    forward_view = []
    creator_view = []
    running_count = 0

    if tasks_lock.acquire(timeout=0.05):
        try:
            tasks_view = [
                {
                    "task_id": tid,
                    "username": info.get("username"),
                    "target_name": info.get("target_name"),
                    "thread_ids": [str(x) for x in info.get("thread_ids", [])],
                    "speed_mode": info.get("speed_mode", "slow"),
                    "use_nc": bool(info.get("use_nc", True)),
                    "running": info.get("running"),
                    "msg_count": info.get("msg_count", 0),
                    "last_event": info.get("last_event", ""),
                    "last_update": info.get("last_update", ""),
                }
                for tid, info in active_tasks.items()
            ]
            multi_gc_view = [
                {
                    "job_id": jid,
                    "label": j.get("label", ""),
                    "target_name": j.get("target_name", ""),
                    "thread_ids": [str(x) for x in j.get("thread_ids", [])],
                    "speed_mode": j.get("speed_mode", "slow"),
                    "use_nc": bool(j.get("use_nc", True)),
                    "running": bool(j.get("running", False)),
                    "msg_count": j.get("msg_count", 0),
                    "rename_count": j.get("rename_count", 0),
                    "last_event": j.get("last_event", ""),
                    "last_update": j.get("last_update", ""),
                }
                for jid, j in multi_gc_jobs.items()
            ]
            forward_view = [
                {
                    "job_id": jid,
                    "label": j.get("label", ""),
                    "preview": j.get("preview", ""),
                    "thread_ids": [str(x) for x in j.get("thread_ids", [])],
                    "speed_mode": j.get("speed_mode", "slow"),
                    "interval_sec": j.get("interval_sec"),
                    "max_count": j.get("max_count"),
                    "mode": j.get("mode", "copy"),
                    "source_thread_id": str(j.get("source_thread_id") or ""),
                    "use_nc": bool(j.get("use_nc", False)),
                    "rename_count": j.get("rename_count", 0),
                    "running": bool(j.get("running", False)),
                    "msg_count": j.get("msg_count", 0),
                    "last_event": j.get("last_event", ""),
                    "last_update": j.get("last_update", ""),
                }
                for jid, j in forward_jobs.items()
            ]
            creator_view = [
                {
                    "job_id": jid,
                    "username": j.get("username"),
                    "count": j.get("count", 0),
                    "created_count": j.get("created_count", 0),
                    "created_ids": list(j.get("created_ids", [])),
                    "running": bool(j.get("running", False)),
                    "last_event": j.get("last_event", ""),
                    "last_update": j.get("last_update", ""),
                    "errors": list(j.get("errors", []))[-5:],
                }
                for jid, j in group_creator_jobs.items()
            ]
            running_count = (
                sum(1 for t in active_tasks.values() if t.get("running"))
                + sum(1 for j in multi_gc_jobs.values() if j.get("running"))
                + sum(1 for j in forward_jobs.values() if j.get("running"))
            )
        finally:
            tasks_lock.release()

    ws_view = []
    ws_live_count = 0
    if ws_lock.acquire(timeout=0.05):
        try:
            ws_items = list(ws_sessions.items())
        finally:
            ws_lock.release()
    else:
        ws_items = list(ws_sessions.items())

    for uid, w in ws_items:
        st = w.get_stats()
        if st.get("status") == "live":
            ws_live_count += 1
        ws_view.append({
            "uid": uid,
            "session_id": w.data.get("session_id", ""),
            "account_name": resolve_account_name_for_session(w.data.get("session_id", "")) or (w.data.get("session_name") or format_session_id_label(w.data.get("session_id", ""))),
            "session_name": w.data.get("session_name") or format_session_id_label(w.data.get("session_id", "")),
            "thread_id": w.data.get("thread_id", ""),
            "thread_ids": w.data.get("thread_ids", [w.data.get("thread_id", "")]),
            "gc_name_text": w.data.get("gc_name_text", ""),
            "msg_text": w.data.get("msg_text", ""),
            "socket_pool": w.pool_size,
            "delay_min": w.data.get("delay_min", 0.1),
            "delay_max": w.data.get("delay_max", 0.2),
            "rename_min": w.data.get("rename_min", 5.0),
            "rename_max": w.data.get("rename_max", 15.0),
            "auto_start": bool(w.data.get("auto_start", False)),
            "device_id": str(w.data.get("device_id", ""))[:12],
            "stats": st,
        })

    sticker_view = []
    sticker_live_count = 0
    if sticker_lock.acquire(timeout=0.05):
        try:
            sticker_items = list(sticker_sessions.items())
        finally:
            sticker_lock.release()
    else:
        sticker_items = list(sticker_sessions.items())

    for uid, w in sticker_items:
        st = w.get_stats()
        if st.get("status") == "live":
            sticker_live_count += 1
        sticker_view.append({
            "uid": uid,
            "session_id": w.data.get("session_id", ""),
            "account_name": resolve_account_name_for_session(w.data.get("session_id", "")) or (w.data.get("session_name") or format_session_id_label(w.data.get("session_id", ""))),
            "session_name": w.data.get("session_name") or format_session_id_label(w.data.get("session_id", "")),
            "thread_id": w.data.get("thread_id", ""),
            "socket_pool": w.pool_size,
            "delay_min": w.data.get("delay_min", 2.0),
            "delay_max": w.data.get("delay_max", 4.0),
            "auto_start": bool(w.data.get("auto_start", False)),
            "device_id": str(w.data.get("device_id", ""))[:12],
            "stats": st,
        })

    nc_view = []
    nc_live_count = 0
    if nc_lock.acquire(timeout=0.05):
        try:
            nc_items = list(nc_sessions.items())
        finally:
            nc_lock.release()
    else:
        nc_items = list(nc_sessions.items())

    for uid, w in nc_items:
        st = w.get_stats()
        if st.get("status") == "live":
            nc_live_count += 1
        nc_view.append({
            "uid": uid,
            "session_id": w.data.get("session_id", ""),
            "account_name": resolve_account_name_for_session(w.data.get("session_id", "")) or (w.data.get("session_name") or format_session_id_label(w.data.get("session_id", ""))),
            "session_name": w.data.get("session_name") or format_session_id_label(w.data.get("session_id", "")),
            "gc_name_text": w.data.get("gc_name_text", ""),
            "nickname_text": w.data.get("nickname_text", ""),
            "rename_target": w.data.get("rename_target", "title"),
            "thread_id": w.data.get("thread_id", ""),
            "socket_pool": w.pool_size,
            "rename_min": w.data.get("rename_min", 5.0),
            "rename_max": w.data.get("rename_max", 15.0),
            "auto_start": bool(w.data.get("auto_start", False)),
            "device_id": str(w.data.get("device_id", ""))[:12],
            "stats": st,
        })

    with logs_lock:
        logs_snapshot = list(PANEL_LOGS)

    return {
        "accounts": load_saved_accounts(),
        "template": get_active_single_line_template(),
        "group_title_template": get_active_group_title_template(),
        "is_custom_template": os.path.exists(TEMPLATE_FILE),
        "tasks": tasks_view,
        "multi_gc_jobs": multi_gc_view,
        "forward_jobs": forward_view,
        "group_creator_jobs": creator_view,
        "ws_sessions": ws_view,
        "sticker_sessions": sticker_view,
        "nc_sessions": nc_view,
        "logs": logs_snapshot,
        "igrapiweb_available": IGRAPIWEB_AVAILABLE,
        "pillow_available": PIL_AVAILABLE,
        "ws_socket_pool": WS_SOCKET_POOL,
        "min_safe_add_cooldown": MIN_SAFE_ADD_COOLDOWN,
        "global_messages_sent": GLOBAL_MESSAGES_SENT,
        "uptime": str(datetime.now() - BOT_START_TIME).split(".")[0],
        "stats": {
            "cpu_percent": round(cpu, 1),
            "ram_percent": round(ram.percent, 1),
            "ram_used_gb": round(ram.used / (1024**3), 2),
            "ram_total_gb": round(ram.total / (1024**3), 2),
            "rss_mb": round(proc_mb, 1),
            "running_tasks": running_count + ws_live_count + sticker_live_count + nc_live_count,
        },
    }


@app.delete("/api/logs")
def api_clear_logs(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    with logs_lock:
        PANEL_LOGS.clear()
    return {"ok": True}


# ---------- WS Multi-Sender API Endpoints ----------

@app.get("/api/ws/sessions")
def api_ws_list(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    with ws_lock:
        items = [
            {
                "uid": uid,
                "session_name": w.data.get("session_name"),
                "thread_id": w.data.get("thread_id"),
                "thread_ids": w.data.get("thread_ids", [w.data.get("thread_id", "")]),
                "gc_name_text": w.data.get("gc_name_text"),
                "msg_text": w.data.get("msg_text"),
                "socket_pool": w.pool_size,
                "delay_min": w.data.get("delay_min"),
                "delay_max": w.data.get("delay_max"),
                "rename_min": w.data.get("rename_min"),
                "rename_max": w.data.get("rename_max"),
                "auto_start": bool(w.data.get("auto_start", False)),
                "stats": w.get_stats(),
            }
            for uid, w in ws_sessions.items()
        ]
    return {"ok": True, "igrapiweb_available": IGRAPIWEB_AVAILABLE, "socket_pool": WS_SOCKET_POOL, "sessions": items}


@app.post("/api/ws/sessions")
def api_ws_add(
    body: WsAddReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    sid = clean_session_id(body.session_id)
    sname = (body.session_name or "").strip() or format_session_id_label(sid)
    tids = parse_thread_ids(body.thread_ids or [])
    tid = body.thread_id.strip()
    if tid.isdigit() and tid not in tids:
        tids.insert(0, tid)
    gc_text = body.gc_name_text.strip()
    msg_text = body.msg_text.strip()

    if not sid or not tids or not gc_text or not msg_text:
        raise HTTPException(status_code=400, detail="Session ID, GC name text, message text, and at least 1 numeric thread ID are required.")
    if body.delay_min < 0.01 or body.delay_max < body.delay_min:
        raise HTTPException(status_code=400, detail="Invalid message delays (min >= 0.01, max >= min).")
    if body.rename_min < 1.0 or body.rename_max < body.rename_min:
        raise HTTPException(status_code=400, detail="Invalid rename delays (min >= 1.0, max >= min).")

    primary_tid = tids[0]
    pool_size = clamp_socket_pool(body.socket_pool if body.socket_pool is not None else WS_SOCKET_POOL)

    with ws_lock:
        dup = next(
            (w for w in ws_sessions.values() if w.data.get("session_id") == sid and w.data.get("thread_id") == primary_tid),
            None,
        )
        if dup:
            raise HTTPException(status_code=400, detail="Duplicate session_id + thread_id already exists in WS sessions.")
        existing = next((w for w in ws_sessions.values() if w.data.get("session_id") == sid), None)

    ua = existing.data.get("ua") if existing and existing.data.get("ua") else random.choice(WS_UA_POOL)
    dev_id = existing.data.get("device_id") if existing and existing.data.get("device_id") else uuid.uuid4().hex
    uid = uuid.uuid4().hex[:12]

    should_start = bool(True if body.auto_start is None else body.auto_start)
    rec = {
        "_uid": uid,
        "session_name": sname,
        "session_id": sid,
        "gc_name_text": gc_text,
        "msg_text": msg_text,
        "thread_id": primary_tid,
        "thread_ids": tids,
        "socket_pool": pool_size,
        "delay_min": float(body.delay_min),
        "delay_max": float(body.delay_max),
        "rename_min": float(body.rename_min),
        "rename_max": float(body.rename_max),
        "ua": ua,
        "device_id": dev_id,
        "auto_start": should_start,
    }

    worker = WsSessionWorker(rec)
    with ws_lock:
        ws_sessions[uid] = worker

    if should_start:
        threading.Thread(target=worker.start, daemon=True).start()

    save_ws_sessions_disk()
    append_panel_log("WS", f"Added session '{sname}' ({uid})")
    return {
        "ok": True,
        "uid": uid,
        "started": should_start,
        "error": None,
        "stats": worker.get_stats(),
    }


@app.post("/api/ws/sessions/{uid}/start")
def api_ws_start(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with ws_lock:
        w = ws_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="WS session not found.")
    w.data["auto_start"] = True
    threading.Thread(target=w.start, daemon=True).start()
    save_ws_sessions_disk()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/ws/sessions/{uid}/stop")
def api_ws_stop(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with ws_lock:
        w = ws_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="WS session not found.")
    w.data["auto_start"] = False
    threading.Thread(target=w.stop, daemon=True).start()
    save_ws_sessions_disk()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/ws/sessions/{uid}/recycle")
def api_ws_recycle(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with ws_lock:
        w = ws_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="WS session not found.")
    if w.stats.get("status") != "live":
        raise HTTPException(status_code=400, detail="WS session is not live.")
    threading.Thread(target=w.recycle, daemon=True).start()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/ws/sessions/{uid}/sockets")
def api_ws_sockets(
    uid: str,
    body: WsSocketsReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with ws_lock:
        w = ws_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="WS session not found.")
    applied = w.set_socket_pool_size(body.socket_pool)
    save_ws_sessions_disk()
    return {"ok": True, "uid": uid, "socket_pool": applied, "stats": w.get_stats()}


@app.post("/api/ws/sessions/{uid}/adjust")
def api_ws_adjust(
    uid: str,
    body: WsAdjustReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with ws_lock:
        w = ws_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="WS session not found.")

    if body.msg_delta is not None:
        nm = max(0.01, float(w.data.get("delay_min", 0.1)) + float(body.msg_delta))
        nx = max(nm, float(w.data.get("delay_max", 0.2)) + float(body.msg_delta))
        w.data["delay_min"] = round(nm, 2)
        w.data["delay_max"] = round(nx, 2)

    if body.rename_delta is not None:
        nm = max(1.0, float(w.data.get("rename_min", 5.0)) + float(body.rename_delta))
        nx = max(nm, float(w.data.get("rename_max", 15.0)) + float(body.rename_delta))
        w.data["rename_min"] = round(nm, 1)
        w.data["rename_max"] = round(nx, 1)

    save_ws_sessions_disk()
    return {
        "ok": True,
        "uid": uid,
        "delay_min": w.data["delay_min"],
        "delay_max": w.data["delay_max"],
        "rename_min": w.data["rename_min"],
        "rename_max": w.data["rename_max"],
    }


@app.delete("/api/ws/sessions/{uid}")
def api_ws_delete(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with ws_lock:
        w = ws_sessions.pop(uid, None)
    if not w:
        raise HTTPException(status_code=404, detail="WS session not found.")
    threading.Thread(target=w.stop, daemon=True).start()
    save_ws_sessions_disk()
    append_panel_log("WS", f"Deleted session {uid}")
    return {"ok": True, "deleted": uid}


# ---------- Sticker Sender API Endpoints (same engine as WS Multi-Sender) ----------

@app.get("/api/sticker/sessions")
def api_sticker_list(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        items = [
            {
                "uid": uid,
                "session_name": w.data.get("session_name"),
                "thread_id": w.data.get("thread_id"),
                "socket_pool": w.pool_size,
                "delay_min": w.data.get("delay_min"),
                "delay_max": w.data.get("delay_max"),
                "auto_start": bool(w.data.get("auto_start", False)),
                "stats": w.get_stats(),
            }
            for uid, w in sticker_sessions.items()
        ]
    return {"ok": True, "igrapiweb_available": IGRAPIWEB_AVAILABLE, "pillow_available": PIL_AVAILABLE, "sessions": items}


@app.post("/api/sticker/sessions")
def api_sticker_add(
    body: StickerAddReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    sid = clean_session_id(body.session_id)
    sname = (body.session_name or "").strip() or format_session_id_label(sid)
    tid = body.thread_id.strip()

    if not sid or not tid.isdigit():
        raise HTTPException(status_code=400, detail="Session ID and a numeric thread ID are required.")
    if not body.image_base64:
        raise HTTPException(status_code=400, detail="An image to convert to a sticker is required.")
    if body.delay_min < 0.5 or body.delay_max < body.delay_min:
        raise HTTPException(status_code=400, detail="Invalid delays (min >= 0.5, max >= min).")
    if not PIL_AVAILABLE:
        raise HTTPException(status_code=400, detail="Pillow (PIL) is not installed in this environment; cannot convert the image to a sticker.")

    with sticker_lock:
        dup = next(
            (w for w in sticker_sessions.values() if w.data.get("session_id") == sid and w.data.get("thread_id") == tid),
            None,
        )
        if dup:
            raise HTTPException(status_code=400, detail="Duplicate session_id + thread_id already exists in Sticker sessions.")
        existing = next((w for w in sticker_sessions.values() if w.data.get("session_id") == sid), None)

    raw_b64 = body.image_base64
    if "," in raw_b64 and raw_b64.strip().lower().startswith("data:"):
        raw_b64 = raw_b64.split(",", 1)[1]
    try:
        raw_bytes = base64.b64decode(raw_b64)
    except Exception:
        raise HTTPException(status_code=400, detail="image_base64 could not be decoded.")

    ua = existing.data.get("ua") if existing and existing.data.get("ua") else random.choice(WS_UA_POOL)
    dev_id = existing.data.get("device_id") if existing and existing.data.get("device_id") else uuid.uuid4().hex
    uid = uuid.uuid4().hex[:12]

    try:
        sticker_path = convert_image_to_sticker(raw_bytes, uid)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"Could not convert image to a sticker: {str(exc)[:150]}")

    pool_size = clamp_socket_pool(body.socket_pool if body.socket_pool is not None else WS_SOCKET_POOL)
    should_start = bool(True if body.auto_start is None else body.auto_start)
    rec = {
        "_uid": uid,
        "session_name": sname,
        "session_id": sid,
        "thread_id": tid,
        "sticker_path": sticker_path,
        "socket_pool": pool_size,
        "delay_min": float(body.delay_min),
        "delay_max": float(body.delay_max),
        "ua": ua,
        "device_id": dev_id,
        "auto_start": should_start,
    }

    worker = StickerSessionWorker(rec)
    with sticker_lock:
        sticker_sessions[uid] = worker

    if should_start:
        threading.Thread(target=worker.start, daemon=True).start()

    save_sticker_sessions_disk()
    append_panel_log("Sticker", f"Added session '{sname}' ({uid})")
    return {
        "ok": True,
        "uid": uid,
        "started": should_start,
        "error": None,
        "stats": worker.get_stats(),
    }


@app.post("/api/sticker/sessions/{uid}/start")
def api_sticker_start(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        w = sticker_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="Sticker session not found.")
    w.data["auto_start"] = True
    threading.Thread(target=w.start, daemon=True).start()
    save_sticker_sessions_disk()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/sticker/sessions/{uid}/stop")
def api_sticker_stop(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        w = sticker_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="Sticker session not found.")
    w.data["auto_start"] = False
    threading.Thread(target=w.stop, daemon=True).start()
    save_sticker_sessions_disk()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/sticker/sessions/{uid}/recycle")
def api_sticker_recycle(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        w = sticker_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="Sticker session not found.")
    if w.stats.get("status") != "live":
        raise HTTPException(status_code=400, detail="Sticker session is not live.")
    threading.Thread(target=w.recycle, daemon=True).start()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/sticker/sessions/{uid}/sockets")
def api_sticker_sockets(
    uid: str,
    body: StickerSocketsReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        w = sticker_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="Sticker session not found.")
    applied = w.set_socket_pool_size(body.socket_pool)
    save_sticker_sessions_disk()
    return {"ok": True, "uid": uid, "socket_pool": applied, "stats": w.get_stats()}


@app.post("/api/sticker/sessions/{uid}/adjust")
def api_sticker_adjust(
    uid: str,
    body: StickerAdjustReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        w = sticker_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="Sticker session not found.")

    if body.msg_delta is not None:
        nm = max(0.5, float(w.data.get("delay_min", 2.0)) + float(body.msg_delta))
        nx = max(nm, float(w.data.get("delay_max", 4.0)) + float(body.msg_delta))
        w.data["delay_min"] = round(nm, 2)
        w.data["delay_max"] = round(nx, 2)

    save_sticker_sessions_disk()
    return {
        "ok": True,
        "uid": uid,
        "delay_min": w.data["delay_min"],
        "delay_max": w.data["delay_max"],
    }


@app.delete("/api/sticker/sessions/{uid}")
def api_sticker_delete(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with sticker_lock:
        w = sticker_sessions.pop(uid, None)
    if not w:
        raise HTTPException(status_code=404, detail="Sticker session not found.")
    threading.Thread(target=w.stop, daemon=True).start()
    sticker_path = w.data.get("sticker_path")
    if sticker_path and os.path.exists(sticker_path):
        try:
            os.remove(sticker_path)
        except Exception:
            pass
    save_sticker_sessions_disk()
    append_panel_log("Sticker", f"Deleted session {uid}")
    return {"ok": True, "deleted": uid}


# ---------- NC Looper API Endpoints (same engine as WS Multi-Sender, rename-only) ----------

@app.get("/api/nc/sessions")
def api_nc_list(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    with nc_lock:
        items = [
            {
                "uid": uid,
                "session_name": w.data.get("session_name"),
                "gc_name_text": w.data.get("gc_name_text"),
                "nickname_text": w.data.get("nickname_text"),
                "rename_target": w.data.get("rename_target", "title"),
                "thread_id": w.data.get("thread_id"),
                "socket_pool": w.pool_size,
                "rename_min": w.data.get("rename_min"),
                "rename_max": w.data.get("rename_max"),
                "auto_start": bool(w.data.get("auto_start", False)),
                "stats": w.get_stats(),
            }
            for uid, w in nc_sessions.items()
        ]
    return {"ok": True, "igrapiweb_available": IGRAPIWEB_AVAILABLE, "sessions": items}


@app.post("/api/nc/sessions")
def api_nc_add(
    body: NcAddReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    sid = clean_session_id(body.session_id)
    sname = (body.session_name or "").strip() or format_session_id_label(sid)
    tid = body.thread_id.strip()
    gc_name_text = (body.gc_name_text or "").strip()
    nickname_text = (body.nickname_text or "").strip()
    target = (body.rename_target or "title").strip().lower()
    tids = parse_thread_ids(body.thread_ids) if body.thread_ids else []

    if target not in ("title", "nickname", "both"):
        raise HTTPException(status_code=400, detail="rename_target must be 'title', 'nickname', or 'both'.")
    if not sid or not tid.isdigit():
        raise HTTPException(status_code=400, detail="Session ID and a numeric thread ID are required.")
    if target in ("title", "both") and not gc_name_text:
        raise HTTPException(status_code=400, detail="A GC name is required when looping the title.")
    if target in ("nickname", "both") and not nickname_text:
        raise HTTPException(status_code=400, detail="A nickname is required when looping the nickname.")
    if body.rename_min < 0.05 or body.rename_max < body.rename_min:
        raise HTTPException(status_code=400, detail="Invalid rename delays (min >= 0.05, max >= min).")

    with nc_lock:
        dup = next(
            (w for w in nc_sessions.values() if w.data.get("session_id") == sid and w.data.get("thread_id") == tid),
            None,
        )
        if dup:
            raise HTTPException(status_code=400, detail="Duplicate session_id + thread_id already exists in NC sessions.")
        existing = next((w for w in nc_sessions.values() if w.data.get("session_id") == sid), None)

    ua = existing.data.get("ua") if existing and existing.data.get("ua") else random.choice(WS_UA_POOL)
    dev_id = existing.data.get("device_id") if existing and existing.data.get("device_id") else uuid.uuid4().hex
    uid = uuid.uuid4().hex[:12]
    pool_size = clamp_socket_pool(body.socket_pool if body.socket_pool is not None else WS_SOCKET_POOL)
    should_start = bool(True if body.auto_start is None else body.auto_start)

    rec = {
        "_uid": uid,
        "session_name": sname,
        "session_id": sid,
        "thread_id": tid,
        "thread_ids": tids or [tid],
        "gc_name_text": gc_name_text,
        "nickname_text": nickname_text,
        "rename_target": target,
        "socket_pool": pool_size,
        "rename_min": float(body.rename_min),
        "rename_max": float(body.rename_max),
        "ua": ua,
        "device_id": dev_id,
        "auto_start": should_start,
    }

    worker = NcSessionWorker(rec)
    with nc_lock:
        nc_sessions[uid] = worker

    if should_start:
        threading.Thread(target=worker.start, daemon=True).start()

    save_nc_sessions_disk()
    append_panel_log("NC", f"Added session '{sname}' ({uid})")
    return {
        "ok": True,
        "uid": uid,
        "started": should_start,
        "error": None,
        "stats": worker.get_stats(),
    }


@app.post("/api/nc/sessions/{uid}/start")
def api_nc_start(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with nc_lock:
        w = nc_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="NC session not found.")
    w.data["auto_start"] = True
    threading.Thread(target=w.start, daemon=True).start()
    save_nc_sessions_disk()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/nc/sessions/{uid}/stop")
def api_nc_stop(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with nc_lock:
        w = nc_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="NC session not found.")
    w.data["auto_start"] = False
    threading.Thread(target=w.stop, daemon=True).start()
    save_nc_sessions_disk()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/nc/sessions/{uid}/recycle")
def api_nc_recycle(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with nc_lock:
        w = nc_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="NC session not found.")
    if w.stats.get("status") != "live":
        raise HTTPException(status_code=400, detail="NC session is not live.")
    threading.Thread(target=w.recycle, daemon=True).start()
    return {"ok": True, "uid": uid, "stats": w.get_stats()}


@app.post("/api/nc/sessions/{uid}/sockets")
def api_nc_sockets(
    uid: str,
    body: NcSocketsReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with nc_lock:
        w = nc_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="NC session not found.")
    applied = w.set_socket_pool_size(body.socket_pool)
    save_nc_sessions_disk()
    return {"ok": True, "uid": uid, "socket_pool": applied, "stats": w.get_stats()}


@app.post("/api/nc/sessions/{uid}/adjust")
def api_nc_adjust(
    uid: str,
    body: NcAdjustReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with nc_lock:
        w = nc_sessions.get(uid)
    if not w:
        raise HTTPException(status_code=404, detail="NC session not found.")

    if body.rename_delta is not None:
        nm = max(0.05, float(w.data.get("rename_min", 5.0)) + float(body.rename_delta))
        nx = max(nm, float(w.data.get("rename_max", 15.0)) + float(body.rename_delta))
        w.data["rename_min"] = round(nm, 1)
        w.data["rename_max"] = round(nx, 1)

    save_nc_sessions_disk()
    return {
        "ok": True,
        "uid": uid,
        "rename_min": w.data["rename_min"],
        "rename_max": w.data["rename_max"],
    }


@app.delete("/api/nc/sessions/{uid}")
def api_nc_delete(
    uid: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with nc_lock:
        w = nc_sessions.pop(uid, None)
    if not w:
        raise HTTPException(status_code=404, detail="NC session not found.")
    threading.Thread(target=w.stop, daemon=True).start()
    save_nc_sessions_disk()
    append_panel_log("NC", f"Deleted session {uid}")
    return {"ok": True, "deleted": uid}


# ---------- Existing Instagrapi, Thread Fetcher & Group Endpoints ----------

@app.post("/api/login/session")
def api_login_session(
    body: SessionLoginReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    cleaned = clean_session_id(body.session_id)
    if not cleaned:
        raise HTTPException(status_code=400, detail="Session ID is empty.")
    try:
        cl = make_ig_client()
        cl.login_by_sessionid(cleaned)
        if not getattr(cl, "user_id", None):
            info = cl.account_info()
            if getattr(info, "pk", None):
                cl.user_id = int(info.pk)
        if not getattr(cl, "user_id", None):
            raise RuntimeError("Could not verify Instagram user ID.")
        uname = resolve_username(cl)
        save_session(cl, uname, "sessionid", session_id=cleaned)
        append_panel_log("AUTH", f"Session login success for @{uname}")
        return {"ok": True, "username": uname, "user_id": str(cl.user_id)}
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"{type(exc).__name__}: {str(exc)[:180]}")


@app.post("/api/login/password")
def api_login_password(
    body: PasswordLoginReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    uname = body.username.strip().lstrip("@")
    if not uname or not body.password:
        raise HTTPException(status_code=400, detail="Username and password are required.")

    cl = None
    try:
        if body.two_factor_code and uname in pending_2fa:
            cl = pending_2fa[uname]["client"]
            cl.login(uname, body.password, verification_code=body.two_factor_code.strip())
            pending_2fa.pop(uname, None)
            save_session(cl, uname, "password+2fa", session_id=getattr(cl, "sessionid", None))
            append_panel_log("AUTH", f"Password+2FA login success for @{uname}")
            return {"ok": True, "username": uname, "user_id": str(cl.user_id)}

        cl = make_ig_client()
        cl.login(uname, body.password)
        save_session(cl, uname, "password", session_id=getattr(cl, "sessionid", None))
        append_panel_log("AUTH", f"Password login success for @{uname}")
        return {"ok": True, "username": uname, "user_id": str(cl.user_id)}
    except TwoFactorRequired:
        if cl is not None:
            pending_2fa[uname] = {"client": cl, "password": body.password}
        return JSONResponse(
            status_code=202,
            content={"two_factor_required": True, "username": uname, "detail": "Enter 6-digit 2FA code."},
        )
    except BadPassword:
        raise HTTPException(status_code=401, detail="Incorrect Instagram password.")
    except ClientNeedsUpgradeError:
        raise HTTPException(
            status_code=400,
            detail="Instagram rejected app version (ClientNeedsUpgradeError). Upgrade instagrapi, set IG_APP_VERSION / IG_VERSION_CODE, or use Session ID fallback.",
        )
    except Exception as exc:
        msg = str(exc)
        if "out of date" in msg.lower() or "upgrade your app" in msg.lower():
            msg = f"{msg} — Upgrade instagrapi or set IG_APP_VERSION / IG_VERSION_CODE, or use Session ID fallback."
        raise HTTPException(status_code=400, detail=f"{type(exc).__name__}: {msg[:200]}")


@app.delete("/api/accounts/{username}")
def api_delete_account(
    username: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    delete_saved_account(username)
    append_panel_log("AUTH", f"Deleted saved account @{username}")
    return {"ok": True, "removed": username}


@app.get("/api/threads")
def api_threads_query(
    username: Optional[str] = None,
    ws_uid: Optional[str] = None,
    session_id: Optional[str] = None,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    try:
        cl, sid, ua, _ = _resolve_sender_auth(username, ws_uid, session_id)
        if cl is not None:
            return {"ok": True, "threads": list_threads(cl)}
        return {"ok": True, "threads": fetch_threads_via_sessionid(sid or "", ua=ua)}
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"{type(exc).__name__}: {str(exc)[:180]}")


@app.get("/api/threads/{username}")
def api_threads(
    username: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    try:
        cl = get_or_resume_client(username)
        return {"ok": True, "threads": list_threads(cl)}
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"{type(exc).__name__}: {str(exc)[:180]}")


@app.post("/api/groups/create")
def api_create_groups(
    body: CreateGroupsReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    uname = body.username.strip().lstrip("@")
    count = int(body.count or 1)
    unames = parse_usernames(body.usernames)
    if not uname:
        raise HTTPException(status_code=400, detail="Account username is required.")
    if count < 1 or count > 50:
        raise HTTPException(status_code=400, detail="Group count must be between 1 and 50.")
    if len(unames) < 2:
        raise HTTPException(status_code=400, detail="Enter at least 2 usernames (comma-separated) to create a group.")

    min_cd = max(10.0, float(body.min_cooldown if body.min_cooldown is not None else 25.0))
    max_cd = max(min_cd, float(body.max_cooldown if body.max_cooldown is not None else 45.0))
    title_tpl = (body.title_template or "").strip() or get_active_group_title_template()
    target_name = (body.target_name or "").strip()
    send_ping = bool(True if body.send_ping is None else body.send_ping)

    try:
        cl = get_or_resume_client(uname)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))

    job_id = f"G{uuid.uuid4().hex[:6].upper()}"
    with tasks_lock:
        group_creator_jobs[job_id] = {
            "job_id": job_id,
            "client": cl,
            "username": uname,
            "count": count,
            "title_template": title_tpl,
            "target_name": target_name,
            "usernames": unames,
            "send_ping": send_ping,
            "min_cooldown": min_cd,
            "max_cooldown": max_cd,
            "running": True,
            "created_count": 0,
            "created_ids": [],
            "errors": [],
            "last_event": f"Queued ({count} groups, {len(unames)} users, {min_cd:.0f}-{max_cd:.0f}s cd)",
            "last_update": datetime.now().strftime("%H:%M:%S"),
        }

    threading.Thread(target=group_creator_loop, args=(job_id,), daemon=True).start()
    return {"ok": True, "job_id": job_id, "count": count, "usernames": unames}


@app.post("/api/groups/create/{job_id}/stop")
def api_stop_group_creator(
    job_id: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    set_creator_running(job_id, False)
    return {"ok": True, "job_id": job_id}


@app.post("/api/groups/add-user")
def api_add_user_to_group(
    body: AddUserToGroupReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    uname = body.username.strip().lstrip("@")
    tids = parse_thread_ids(body.thread_ids)
    raw_member = (body.member_input or "").strip()
    if not uname or not tids or not raw_member:
        raise HTTPException(
            status_code=400,
            detail="Account username, at least 1 numeric group thread ID, and a target user ID or @username are required.",
        )

    requested_cd = float(body.cooldown_sec if body.cooldown_sec is not None else 25.0)
    safe_cd = max(MIN_SAFE_ADD_COOLDOWN, requested_cd)

    try:
        cl = get_or_resume_client(uname)
        target_uid, resolved_label = resolve_single_member_id(cl, raw_member)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=f"{type(exc).__name__}: {str(exc)[:180]}")

    results = []
    for idx, tid_str in enumerate(tids):
        added = False
        last_err = ""
        for attempt in range(1, 3):
            try:
                add_user_to_group_thread(cl, tid_str, target_uid)
                added = True
                results.append({
                    "thread_id": tid_str,
                    "target_user_id": str(target_uid),
                    "target_label": resolved_label,
                    "status": "added",
                })
                append_panel_log("ADD_USER", f"Added {resolved_label} to thread {tid_str}")
                break
            except Exception as exc:
                last_err = str(exc)[:140]
                if attempt < 2:
                    time.sleep(random.uniform(10.0, 18.0))
        if not added:
            results.append({
                "thread_id": tid_str,
                "target_user_id": str(target_uid),
                "target_label": resolved_label,
                "status": f"failed: {last_err}",
            })
            append_panel_log("ADD_USER", f"Failed adding {resolved_label} to {tid_str}: {last_err[:50]}")

        if idx < len(tids) - 1:
            jitter = random.uniform(0.0, 5.0)
            time.sleep(safe_cd + jitter)

    ok_count = sum(1 for r in results if r.get("status") == "added")
    return {
        "ok": True,
        "target_user_id": str(target_uid),
        "target_label": resolved_label,
        "safety_cooldown_sec": safe_cd,
        "added_count": ok_count,
        "total_threads": len(tids),
        "results": results,
    }


@app.post("/api/groups/invite-links")
def api_group_invite_links(
    body: InviteLinksReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    tids = parse_thread_ids(body.thread_ids)
    fetch_all = bool(body.fetch_all_gcs)
    reset_flag = bool(body.reset_links)

    if not fetch_all and not tids:
        raise HTTPException(status_code=400, detail="Select/enter at least 1 valid numeric GC thread ID, or click 'Fetch All GCs & Extract'.")

    try:
        cl, sid, _, _ = _resolve_sender_auth(body.username, body.ws_uid, body.session_id)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))

    auth = _build_invite_auth(cl=cl, session_id=sid)
    results = []

    if fetch_all:
        try:
            gcs = fetch_all_gcs_for_invites(auth)
        except Exception as exc:
            raise HTTPException(status_code=400, detail=str(exc))

        for idx, gc in enumerate(gcs):
            results.append(
                _resolve_single_gc_invite(
                    tid_str=gc["thread_id"],
                    auth=auth,
                    cl=cl,
                    existing_link=gc.get("existing_link"),
                    preset_title=gc.get("title"),
                    reset=reset_flag,
                )
            )
            if idx < len(gcs) - 1:
                time.sleep(0.35)
    else:
        for idx, tid_str in enumerate(tids):
            results.append(
                _resolve_single_gc_invite(
                    tid_str=tid_str,
                    auth=auth,
                    cl=cl,
                    reset=reset_flag,
                )
            )
            if idx < len(tids) - 1:
                time.sleep(0.35)

    return {"ok": True, "results": results}


@app.post("/api/tasks/start")
def api_start_task(
    body: StartTaskReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    target = body.target_name.strip()
    tids = parse_thread_ids(body.thread_ids)
    speed = (body.speed_mode or "slow").strip().lower()
    use_nc = bool(True if body.use_nc is None else body.use_nc)
    if speed not in ("slow", "fast"):
        raise HTTPException(status_code=400, detail="speed_mode must be 'slow' or 'fast'.")
    if not target or not tids:
        raise HTTPException(status_code=400, detail="Target name and at least 1 valid numeric thread ID required.")

    try:
        cl, sid, ua, label = _resolve_sender_auth(body.username, body.ws_uid, body.session_id)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))

    task_id = f"T{uuid.uuid4().hex[:6].upper()}"
    with tasks_lock:
        active_tasks[task_id] = {
            "client": cl,
            "session_id": sid,
            "ua": ua,
            "username": label,
            "thread_ids": tids,
            "target_name": target,
            "speed_mode": speed,
            "use_nc": use_nc,
            "running": True,
            "msg_count": 0,
            "last_event": f"Queued ({speed}, {'with NC' if use_nc else 'no NC'})",
            "last_update": datetime.now().strftime("%H:%M:%S"),
        }

    threading.Thread(target=worker_loop, args=(task_id,), daemon=True).start()
    return {"ok": True, "task_id": task_id, "speed_mode": speed, "use_nc": use_nc, "thread_ids": tids}


@app.post("/api/tasks/{task_id}/stop")
def api_stop_task(
    task_id: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    set_task_running(task_id, False)
    return {"ok": True, "task_id": task_id}


@app.delete("/api/tasks/{task_id}")
def api_delete_task(
    task_id: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    with tasks_lock:
        task = active_tasks.get(task_id)
        if not task:
            raise HTTPException(status_code=404, detail="Task not found.")
        if task.get("running"):
            raise HTTPException(status_code=400, detail="Stop the task before removing it.")
        del active_tasks[task_id]
    append_panel_log("TASK", f"Removed stopped task {task_id}")
    return {"ok": True, "removed": task_id}


@app.post("/api/multi-gc/start")
def api_start_multi_gc(
    body: StartMultiGcReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    tids = parse_thread_ids(body.thread_ids)
    target = (body.target_name or "").strip()
    custom_text = (body.custom_text or "").strip()
    nc_text = (body.nc_text or "").strip()
    speed = (body.speed_mode or "slow").strip().lower()
    use_nc = bool(True if body.use_nc is None else body.use_nc)

    if speed not in ("slow", "fast"):
        raise HTTPException(status_code=400, detail="speed_mode must be 'slow' or 'fast'.")
    if len(tids) < 1:
        raise HTTPException(status_code=400, detail="Select or enter at least 1 valid numeric GC thread ID.")
    if not target and not custom_text:
        raise HTTPException(status_code=400, detail="Enter a target name or custom text to send.")

    try:
        cl, sid, ua, label = _resolve_sender_auth(body.username, body.ws_uid, body.session_id)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))

    job_id = f"M{uuid.uuid4().hex[:6].upper()}"
    with tasks_lock:
        multi_gc_jobs[job_id] = {
            "job_id": job_id,
            "client": cl,
            "session_id": sid,
            "ua": ua,
            "label": label,
            "thread_ids": tids,
            "target_name": target or custom_text[:30],
            "custom_text": custom_text,
            "nc_text": nc_text,
            "speed_mode": speed,
            "use_nc": use_nc,
            "running": True,
            "msg_count": 0,
            "rename_count": 0,
            "last_event": f"Queued ({len(tids)} GCs, {speed}, {'with NC' if use_nc else 'no NC'})",
            "last_update": datetime.now().strftime("%H:%M:%S"),
        }

    threading.Thread(target=multi_gc_loop, args=(job_id,), daemon=True).start()
    return {"ok": True, "job_id": job_id, "thread_ids": tids, "speed_mode": speed, "use_nc": use_nc}


@app.post("/api/multi-gc/{job_id}/stop")
def api_stop_multi_gc(
    job_id: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    set_multi_gc_running(job_id, False)
    return {"ok": True, "job_id": job_id}


@app.get("/api/forward/messages")
def api_forward_messages(
    thread_id: str,
    username: Optional[str] = None,
    ws_uid: Optional[str] = None,
    session_id: Optional[str] = None,
    limit: int = 25,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    tids = parse_thread_ids([thread_id])
    if not tids:
        raise HTTPException(status_code=400, detail="A valid numeric GC thread ID is required.")
    try:
        cl, sid, ua, _label = _resolve_sender_auth(username, ws_uid, session_id)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))
    try:
        msgs = fetch_thread_messages(cl, sid, ua, tids[0], limit)
    except Exception as exc:
        raise HTTPException(status_code=502, detail=f"Could not load messages: {str(exc)[:120]}")
    return {"ok": True, "thread_id": tids[0], "messages": msgs}


@app.post("/api/forward/start")
def api_forward_start(
    body: StartForwardReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    tids = parse_thread_ids(body.thread_ids)
    text = (body.text or "").strip()
    speed = (body.speed_mode or "slow").strip().lower()
    interval = body.interval_sec
    max_count = body.max_count

    mode = (body.mode or "forward").strip().lower()
    source_tid = None
    if mode not in ("forward", "copy"):
        raise HTTPException(status_code=400, detail="mode must be 'forward' or 'copy'.")
    if mode == "forward":
        if not IGRAPIWEB_AVAILABLE or make_ig_web_socket is None:
            raise HTTPException(status_code=400, detail="Native forward needs igrapiweb installed. Use Copy mode or pip install igrapiweb.")
        src = parse_thread_ids([body.source_thread_id or ""])
        if not src:
            raise HTTPException(status_code=400, detail="Pick the message from the loaded list so the forward knows which GC it came from (or use Copy mode).")
        source_tid = src[0]
    if speed not in ("slow", "fast"):
        raise HTTPException(status_code=400, detail="speed_mode must be 'slow' or 'fast'.")
    if not tids:
        raise HTTPException(status_code=400, detail="Select or enter at least 1 valid numeric GC thread ID.")
    if not text:
        raise HTTPException(status_code=400, detail="Select a message (or type the text) to forward.")
    if len(text) > FORWARD_MAX_TEXT_LEN:
        raise HTTPException(status_code=400, detail=f"Message is too long (max {FORWARD_MAX_TEXT_LEN} characters).")
    if interval is not None and not (FORWARD_MIN_CUSTOM_INTERVAL <= interval <= 3600):
        raise HTTPException(status_code=400, detail=f"Custom interval must be {FORWARD_MIN_CUSTOM_INTERVAL:g}-3600 seconds.")
    if max_count is not None and not (1 <= max_count <= 10000):
        raise HTTPException(status_code=400, detail="Count must be between 1 and 10000.")

    try:
        cl, sid, ua, label = _resolve_sender_auth(body.username, body.ws_uid, body.session_id)
    except Exception as exc:
        raise HTTPException(status_code=400, detail=str(exc))

    job_id = f"F{uuid.uuid4().hex[:6].upper()}"
    with tasks_lock:
        forward_jobs[job_id] = {
            "job_id": job_id,
            "client": cl,
            "session_id": sid,
            "ua": ua,
            "label": label,
            "thread_ids": tids,
            "text": text,
            "preview": text[:60],
            "speed_mode": speed,
            "interval_sec": interval,
            "max_count": max_count,
            "mode": mode,
            "source_thread_id": source_tid,
            "from_own": bool(body.from_own),
            "use_nc": bool(body.use_nc),
            "nc_text": (body.nc_text or "").strip()[:75],
            "target_name": (body.target_name or "").strip()[:75],
            "rename_count": 0,
            "running": True,
            "msg_count": 0,
            "last_event": f"Queued ({len(tids)} GC(s))",
            "last_update": datetime.now().strftime("%H:%M:%S"),
        }

    threading.Thread(target=forward_loop, args=(job_id,), daemon=True).start()
    return {"ok": True, "job_id": job_id, "thread_ids": tids, "speed_mode": speed, "mode": mode,
            "use_nc": bool(body.use_nc), "interval_sec": interval, "max_count": max_count}


@app.post("/api/forward/{job_id}/adjust")
def api_forward_adjust(
    job_id: str,
    body: ForwardAdjustReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    """Change a forward job's delay while it runs (same idea as the WS 'Msg -0.1 / +0.1' buttons)."""
    verify_auth(x_panel_token, token)
    if body.delta is None and body.speed_mode is None and body.interval_sec is None:
        raise HTTPException(status_code=400, detail="Send delta, speed_mode or interval_sec.")
    new_speed = None
    if body.speed_mode is not None:
        new_speed = body.speed_mode.strip().lower()
        if new_speed not in ("slow", "fast"):
            raise HTTPException(status_code=400, detail="speed_mode must be 'slow' or 'fast'.")
    if body.interval_sec is not None and not (FORWARD_MIN_CUSTOM_INTERVAL <= body.interval_sec <= 3600):
        raise HTTPException(status_code=400, detail=f"Interval must be {FORWARD_MIN_CUSTOM_INTERVAL:g}-3600 seconds.")
    with tasks_lock:
        job = forward_jobs.get(job_id)
        if not job:
            raise HTTPException(status_code=404, detail="Forward job not found.")
        if new_speed is not None:
            job["speed_mode"] = new_speed
            job["interval_sec"] = None
        if body.interval_sec is not None:
            job["interval_sec"] = round(float(body.interval_sec), 2)
        if body.delta is not None:
            cur = job.get("interval_sec") or (9.0 if job.get("speed_mode") == "fast" else 55.0)
            job["interval_sec"] = round(min(3600.0, max(FORWARD_MIN_CUSTOM_INTERVAL, cur + float(body.delta))), 2)
        job["delay_ver"] = job.get("delay_ver", 0) + 1
        out_speed, out_iv = job.get("speed_mode"), job.get("interval_sec")
    desc = f"{out_iv:g}s custom" if out_iv else f"{out_speed} preset"
    log_forward(job_id, f"Delay changed -> {desc}")
    return {"ok": True, "job_id": job_id, "speed_mode": out_speed, "interval_sec": out_iv}


@app.post("/api/forward/{job_id}/stop")
def api_forward_stop(
    job_id: str,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    set_forward_running(job_id, False)
    return {"ok": True, "job_id": job_id}


@app.post("/api/tasks/stop-all")
def api_stop_all(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    with tasks_lock:
        for info in active_tasks.values():
            info["running"] = False
        for job in multi_gc_jobs.values():
            job["running"] = False
        for job in forward_jobs.values():
            job["running"] = False
        for job in group_creator_jobs.values():
            job["running"] = False
    with ws_lock:
        ws_workers = list(ws_sessions.values())
    for w in ws_workers:
        w.data["auto_start"] = False
        threading.Thread(target=w.stop, daemon=True).start()
    save_ws_sessions_disk()
    append_panel_log("SYS", "Stop-all executed")
    return {"ok": True}


@app.post("/api/template")
def api_set_template(
    body: TemplateReq,
    x_panel_token: Optional[str] = Header(default=None),
    token: Optional[str] = None,
):
    verify_auth(x_panel_token, token)
    try:
        set_active_template(body.template, body.group_title_template)
    except ValueError as exc:
        raise HTTPException(status_code=400, detail=str(exc))
    append_panel_log("TPL", "Updated message / group title templates")
    return {
        "ok": True,
        "template": get_active_single_line_template(),
        "group_title_template": get_active_group_title_template(),
    }


@app.post("/api/template/reset")
def api_reset_template(x_panel_token: Optional[str] = Header(default=None), token: Optional[str] = None):
    verify_auth(x_panel_token, token)
    reset_active_template()
    append_panel_log("TPL", "Reset templates to defaults")
    return {
        "ok": True,
        "template": get_active_single_line_template(),
        "group_title_template": get_active_group_title_template(),
    }


# ======================== WEB UI ========================

HTML_PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>ρ 𝕣 ꪜ 𝕣 अब्बू ☽ · IG Web Controller</title>
  <style>
    :root {
      --bg: #0b0d14;
      --card: #151923;
      --border: #272e3f;
      --text: #eef2ff;
      --muted: #94a3b8;
      --accent: #3b82f6;
      --green: #22c55e;
      --red: #ef4444;
      --amber: #f59e0b;
    }
    * { box-sizing: border-box; font-family: system-ui, -apple-system, sans-serif; }
    body { margin: 0; background: var(--bg); color: var(--text); padding: 20px; }
    .wrap { max-width: 1120px; margin: 0 auto; display: grid; gap: 16px; }

    @keyframes rgbShift {
      0% { background-position: 0% 50%; }
      50% { background-position: 100% 50%; }
      100% { background-position: 0% 50%; }
    }
    @keyframes pulseGlow {
      0%, 100% {
        box-shadow: 0 0 22px rgba(236, 72, 153, 0.35), 0 0 42px rgba(59, 130, 246, 0.25);
        transform: translateY(0px);
      }
      50% {
        box-shadow: 0 0 30px rgba(34, 211, 238, 0.45), 0 0 54px rgba(168, 85, 247, 0.35);
        transform: translateY(-1px);
      }
    }

    .hero-banner {
      position: relative;
      border-radius: 16px;
      padding: 2px;
      background: linear-gradient(120deg, #ff2a85, #ff8a00, #ffd600, #00f5a0, #00d9f5, #8b5cf6, #ff2a85);
      background-size: 300% 300%;
      animation: rgbShift 6s ease infinite, pulseGlow 3.2s ease-in-out infinite;
    }
    .hero-banner-inner {
      background: radial-gradient(circle at 20% 20%, rgba(236, 72, 153, 0.22), transparent 45%),
                  radial-gradient(circle at 80% 30%, rgba(34, 211, 238, 0.22), transparent 45%),
                  radial-gradient(circle at 50% 90%, rgba(168, 85, 247, 0.24), transparent 55%),
                  #0e111b;
      border-radius: 14px;
      padding: 24px 20px;
      text-align: center;
    }
    .hero-banner-text {
      font-size: clamp(2rem, 5vw, 3.25rem);
      font-weight: 900;
      letter-spacing: 0.05em;
      line-height: 1.2;
      background: linear-gradient(90deg, #ff4ecd, #ffbe0b, #00f5d4, #4cc9f0, #c77dff, #ff4ecd);
      background-size: 250% 250%;
      -webkit-background-clip: text;
      background-clip: text;
      color: transparent;
      animation: rgbShift 5s linear infinite;
      filter: drop-shadow(0 0 14px rgba(236, 72, 153, 0.35));
      word-break: break-word;
    }

    .top { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 12px; }
    .grid-2 { display: grid; grid-template-columns: repeat(auto-fit, minmax(340px, 1fr)); gap: 16px; }
    .card { background: var(--card); border: 1px solid var(--border); border-radius: 12px; padding: 16px; }
    h1, h2, h3 { margin: 0 0 10px; }
    h1 { font-size: 1.35rem; }
    h2 { font-size: 1.05rem; }
    label { display: block; font-size: 0.85rem; color: var(--muted); margin: 10px 0 4px; }
    input, select, textarea {
      width: 100%; background: #0d1017; color: var(--text); border: 1px solid var(--border);
      border-radius: 8px; padding: 9px 11px; font-size: 0.92rem;
    }
    button {
      background: linear-gradient(135deg, #3b82f6, #8b5cf6); color: #fff; border: 0; border-radius: 8px;
      padding: 8px 12px; font-weight: 600; cursor: pointer; font-size: 0.85rem;
    }
    button:hover { opacity: 0.92; }
    button.secondary { background: #242b3d; color: var(--text); }
    button.picked { background: linear-gradient(135deg, #ec4899, #8b5cf6); border: 1px solid #f472b6; color: #fff; }
    button.danger { background: var(--red); }
    button.warn { background: var(--amber); color: #111; }
    .row { display: flex; flex-wrap: wrap; gap: 8px; margin-top: 10px; align-items: center; }
    .two-col-inline { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
    .picker-box { display: flex; flex-direction: column; gap: 6px; max-height: 200px; overflow-y: auto; margin-top: 8px; }
    .pick-btn { width: 100%; text-align: left; display: flex; justify-content: space-between; align-items: center; gap: 8px; }
    .tid-mono { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.76rem; opacity: 0.85; word-break: break-all; }
    .logs-box {
      background: #090c12;
      border: 1px solid var(--border);
      border-radius: 8px;
      padding: 10px 12px;
      height: 260px;
      overflow-y: auto;
      font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
      font-size: 0.78rem;
      line-height: 1.45;
      color: #cbd5e1;
      white-space: pre-wrap;
      word-break: break-word;
      margin-top: 10px;
    }
    .log-line { padding: 2px 0; border-bottom: 1px solid rgba(39, 46, 63, 0.45); }
    .log-line:last-child { border-bottom: 0; }
    .badge { display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 0.78rem; font-weight: 600; }
    .on { background: rgba(34,197,94,0.16); color: var(--green); }
    .off { background: rgba(239,68,68,0.16); color: var(--red); }
    .speed-badge { background: rgba(59,130,246,0.16); color: #93c5fd; }
    .nc-badge { background: rgba(245,158,11,0.16); color: #fcd34d; }
    .muted { color: var(--muted); font-size: 0.85rem; }
    .list-item { border-top: 1px solid var(--border); padding: 10px 0; display: flex; justify-content: space-between; align-items: flex-start; gap: 10px; }
    .list-item:first-child { border-top: 0; }
    .link-box { margin-top: 10px; display: flex; flex-direction: column; gap: 6px; max-height: 200px; overflow-y: auto; }
    .link-row { background: #0d1017; border: 1px solid var(--border); border-radius: 8px; padding: 8px 10px; font-size: 0.82rem; }
    details { margin-top: 14px; border-top: 1px solid var(--border); padding-top: 10px; }
    summary { cursor: pointer; color: var(--muted); font-size: 0.85rem; }
    .toast { position: fixed; bottom: 18px; right: 18px; background: #1f2937; border: 1px solid var(--border); padding: 10px 14px; border-radius: 8px; display: none; z-index: 50; max-width: 420px; }
  </style>
</head>
<body>
  <div class="wrap">
    <div class="hero-banner">
      <div class="hero-banner-inner">
        <div class="hero-banner-text">ρ 𝕣 ꪜ 𝕣 अब्बू ☽</div>
      </div>
    </div>

    <div class="top">
      <div>
        <h1>Instagram Automation Web Panel</h1>
        <div class="muted" id="statsBar">Loading stats...</div>
      </div>
      <div class="row" style="margin:0;">
        <input id="tokenInput" type="password" placeholder="Panel Token (if set)" style="width:190px;" />
        <button class="secondary" onclick="saveToken()">Save Token</button>
        <button class="danger" onclick="stopAll()">Stop All</button>
      </div>
    </div>

    <div class="card">
      <h2>All Running Tasks</h2>
      <div class="muted" id="allRunningSummary">Unified live view of all currently running tasks across all modules.</div>
      <div id="allRunningTasksList" class="muted" style="margin-top:8px;">No running tasks right now.</div>
    </div>

    <div class="card">
      <h2>0. Global Login (Session ID)</h2>
      <div class="muted">
        Paste a sessionid once here. It logs in (adding this account to Saved Accounts below), fills
        every section's own Session ID field (sections 6, 6B, 6C), selects this account in every
        account dropdown (sections 2, 3, 4, 5, 9), and fetches your chat list so every section below
        can pull a Thread ID from it instead of retyping one.
      </div>
      <div class="row" style="margin-top:10px;">
        <input id="globalSessionId" type="password" placeholder="Paste sessionid cookie value" style="flex:1; min-width:260px;" />
        <button onclick="globalLoginAndSync()">Login & Sync Everywhere</button>
      </div>
      <div class="muted" id="globalLoginStatus" style="margin-top:6px;"></div>
    </div>

    <div class="grid-2">
      <div class="card">
        <h2>1. Login (Username & Password)</h2>
        <label>Instagram Username</label>
        <input id="igUser" placeholder="Instagram username" />
        <label>Instagram Password</label>
        <input id="igPass" type="password" placeholder="Instagram password" />
        <div id="tfaBox" style="display:none;">
          <label>6-Digit 2FA Code</label>
          <input id="ig2fa" placeholder="6-digit 2FA code" />
        </div>
        <div class="row"><button onclick="loginPassword()">Login with Password</button></div>

        <details>
          <summary>Fallback: Login via Session ID</summary>
          <label>Session ID Cookie</label>
          <input id="sidInput" type="password" placeholder="Paste sessionid cookie value" />
          <div class="row"><button class="secondary" onclick="loginSession()">Login with Session ID</button></div>
        </details>

        <h3 style="margin-top:16px; font-size:0.95rem;">Saved Accounts</h3>
        <div id="accountsList" class="muted">None yet.</div>
      </div>

      <div class="card">
        <h2>2. Start Task & GC / Chat Fetcher</h2>
        <label>Login Source (WS Session or Saved Account)</label>
        <select id="taskAccount" onchange="syncAccountSelectors(this.value)"></select>

        <div class="row">
          <button class="secondary" onclick="fetchThreads(true)">Fetch GC List</button>
          <button class="secondary" onclick="fetchThreads(false)">Fetch All Chats</button>
          <button class="secondary" onclick="selectAllLoaded(true)">Select All</button>
          <button class="secondary" onclick="selectAllLoaded(false)">Clear</button>
          <span class="muted" id="threadStatus"></span>
        </div>

        <div id="threadPicker" class="picker-box"></div>

        <label>Thread IDs (pick from GC list above or paste comma-separated IDs)</label>
        <input id="threadIdsInput" type="text" placeholder="Fetched GCs appear above, or paste numeric Thread IDs" />

        <label>Target Name ({TARGET})</label>
        <input id="targetInput" placeholder="Enter target name" />

        <div class="two-col-inline">
          <div>
            <label>Message Speed</label>
            <select id="speedMode">
              <option value="slow" selected>Slow (50–60s)</option>
              <option value="fast">Fast (8–10s)</option>
            </select>
          </div>
          <div>
            <label>Name Change (NC) Mode</label>
            <select id="ncMode">
              <option value="true" selected>With NC</option>
              <option value="false">Without NC</option>
            </select>
          </div>
        </div>

        <div class="row"><button onclick="startTask()">Start Task</button></div>
      </div>
    </div>

    <div class="card">
      <h2>3. Multi-GC Text + NC Sender (Separate Feature)</h2>
      <div class="muted">Sends text to each selected/entered GC, then optionally changes that GC's name (With NC / Without NC) before moving to the next GC. Uses the same WS login session.</div>

      <div class="grid-2" style="margin-top:8px;">
        <div>
          <label>WS Session / Login</label>
          <select id="mgcLoginSelect"></select>

          <label>Target Name ({TARGET}) or Custom Text</label>
          <input id="mgcTargetInput" placeholder="Target name for template (or leave blank if using custom text)" />

          <label>Custom Message Text (optional — uses template if blank)</label>
          <input id="mgcCustomText" placeholder="Optional custom message text" />
        </div>
        <div>
          <label>GC Thread IDs (uses Selected Thread IDs above if left blank)</label>
          <input id="mgcThreadIdsInput" placeholder="Leave blank to use Selected Thread IDs, or paste comma-separated GC IDs" />

          <div class="two-col-inline">
            <div>
              <label>Speed Mode</label>
              <select id="mgcSpeedMode">
                <option value="fast" selected>Fast (8–10s)</option>
                <option value="slow">Slow (50–60s)</option>
              </select>
            </div>
            <div>
              <label>NC Option</label>
              <select id="mgcNcMode">
                <option value="true" selected>With NC (send text then rename GC)</option>
                <option value="false">Without NC (send text only)</option>
              </select>
            </div>
          </div>

          <label>New GC Name Text (optional — defaults to Group Name Template / Target)</label>
          <input id="mgcNcText" placeholder="Optional GC name after sending text" />
        </div>
      </div>

      <div class="row">
        <button onclick="startMultiGc()">Start Multi-GC Sender</button>
        <button class="secondary" onclick="fillMultiGcFromSelected()">Copy Selected GCs</button>
        <button class="secondary" onclick="globalFetchChats('mgcThreadIdsInput', true)">🌐 Fetch GCs</button>
      </div>

      <div id="multiGcJobsList" class="muted" style="margin-top:10px;">No Multi-GC sender jobs yet.</div>
    </div>

    <div class="card">
      <h2>3b. Forward Selected Message (Repeat in GC)</h2>
      <div class="muted">Fetch a message from one GC (<strong>From</strong>) and send it into other GC(s) (<strong>To</strong>), again and again. Leave To blank to send back into the same GC. With several To GCs, they are sent one at a time, in order, with the delay between each send. <strong>Forward</strong> sends it as a real Instagram forward (shows the "Forwarded" label); <strong>Copy</strong> just re-sends the plain text. Text messages only. Fast and slow use the same timing as the other senders.</div>

      <div class="grid-2" style="margin-top:8px;">
        <div>
          <label>WS Session / Login</label>
          <select id="fwdLoginSelect"></select>

          <label>From GC: thread to fetch the message from</label>
          <input id="fwdSourceThread" placeholder="Source GC thread ID" />

          <label>To GC(s): thread(s) to send into (blank = same as From)</label>
          <input id="fwdThreadIds" placeholder="Target GC thread ID(s), comma separated" />

          <div class="row">
            <button class="secondary" onclick="fwdUseSelected('from')">Selected → From</button>
            <button class="secondary" onclick="fwdUseSelected('to')">Selected → To</button>
            <button class="secondary" onclick="globalFetchChats('fwdThreadIds', true)">🌐 Fetch GCs → To</button>
          </div>
          <div class="row">
            <button onclick="loadForwardMessages()">Load Messages from From GC</button>
            <span class="muted" id="fwdMsgStatus"></span>
          </div>
          <div id="fwdMessagesBox" class="picker-box"></div>
        </div>
        <div>
          <label>Send as</label>
          <select id="fwdMode">
            <option value="forward" selected>Forward (native "Forwarded" message)</option>
            <option value="copy">Copy (plain text re-send)</option>
          </select>

          <label>Message to repeat (click a message on the left; Forward mode needs a picked message, Copy mode lets you edit it)</label>
          <textarea id="fwdText" rows="4" placeholder="Selected message text appears here"></textarea>

          <div class="two-col-inline">
            <div>
              <label>Speed</label>
              <select id="fwdSpeed">
                <option value="fast">Fast (8–10s)</option>
                <option value="slow" selected>Slow (50–60s)</option>
              </select>
            </div>
            <div>
              <label>Custom interval, seconds (optional, min 0.1, overrides speed)</label>
              <input id="fwdInterval" type="number" min="0.1" max="3600" step="0.1" placeholder="e.g. 0.1 or 20" />
            </div>
          </div>

          <label>Stop after this many sends (optional)</label>
          <input id="fwdCount" type="number" min="1" max="10000" placeholder="blank = keep going until stopped" />

          <div class="two-col-inline">
            <div>
              <label>NC Option</label>
              <select id="fwdNcMode">
                <option value="false" selected>Without NC (send only)</option>
                <option value="true">With NC (send, then rename that GC)</option>
              </select>
            </div>
            <div>
              <label>Target name for {TARGET} in the NC title (optional)</label>
              <input id="fwdTargetName" placeholder="Used if the GC name template has {TARGET}" />
            </div>
          </div>
          <label>New GC Name Text (optional, blank = Group Name Template)</label>
          <input id="fwdNcText" placeholder="Optional GC name after each send" />
        </div>
      </div>

      <div class="row">
        <button onclick="startForward()">Start Forward Loop</button>
      </div>

      <div id="fwdJobsList" class="muted" style="margin-top:10px;">No forward jobs yet.</div>
    </div>

    <div class="grid-2">
      <div class="card">
        <h2>4. Group Chat Creator (With Cooldowns)</h2>
        <div class="muted">Enter at least <strong>2 usernames</strong>. Resolves usernames to IDs and creates groups with cooldowns.</div>
        <label>Account</label>
        <select id="gcCreatorAccount"></select>

        <label>Usernames to Add (comma-separated, at least 2)</label>
        <input id="gcCreateUsernames" type="text" placeholder="e.g. @user_one, @user_two, user_three" />

        <div class="two-col-inline">
          <div>
            <label>Number of Groups to Create</label>
            <input id="gcCreateCount" type="number" min="1" max="50" value="3" />
          </div>
          <div>
            <label>Target Name ({TARGET})</label>
            <input id="gcCreateTarget" placeholder="Optional target name" />
          </div>
        </div>

        <label>Group Title Template</label>
        <input id="gcCreateTitle" type="text" placeholder="{TARGET} #{N}" />

        <div class="two-col-inline">
          <div>
            <label>Min Cooldown (sec)</label>
            <input id="gcMinCd" type="number" min="10" value="25" />
          </div>
          <div>
            <label>Max Cooldown (sec)</label>
            <input id="gcMaxCd" type="number" min="10" value="45" />
          </div>
        </div>

        <label>Initial Message After Creation</label>
        <select id="gcSendPing">
          <option value="true" selected>Send welcome ping so GC appears in inbox</option>
          <option value="false">Do not send initial message</option>
        </select>

        <div class="row">
          <button onclick="startGroupCreator()">Start Creating Groups</button>
          <button class="secondary" onclick="useCreatedIdsForTask()">Use Created IDs in Task</button>
        </div>

        <div id="creatorJobsList" class="muted" style="margin-top:10px;">No group creation jobs yet.</div>
      </div>

      <div class="card">
        <h2>5. Mobile Group Invite Link Extractor</h2>
        <div class="muted">Extracts mobile invite links using WS Session, Saved Account, or pasted Session ID (supports selected GCs or scanning all inbox GCs).</div>
        <label>Login Source (WS Session or Saved Account)</label>
        <select id="inviteAccount"></select>

        <label>Session ID Override (optional — auto-filled from Global Login)</label>
        <input id="inviteSessionId" type="password" placeholder="Optional sessionid cookie value" />

        <label>Group Thread IDs to Extract (uses Selected Thread IDs if left blank)</label>
        <input id="inviteThreadIds" type="text" placeholder="Leave blank to use Selected Thread IDs" />

        <div class="row">
          <button onclick="extractInviteLinks(false)">Extract Selected GCs</button>
          <button class="secondary" onclick="extractInviteLinks(true)">Fetch All GCs & Extract</button>
          <button class="secondary" onclick="copyExtractedLinks()">Copy Links</button>
          <button class="secondary" onclick="globalFetchChats('inviteThreadIds', true)">🌐 Fetch GCs</button>
        </div>

        <div id="inviteLinksResult" class="link-box">
          <div class="muted">No invite links extracted yet.</div>
        </div>
      </div>
    </div>

    <div class="card">
      <h2>6. WebSocket Multi-Sender (igrapiweb)</h2>
      <div class="muted" id="wsMetaBar">Separate WebSocket worker engine (socket pool, live socket scaling, dgw/iris fallback, rotation, auto-recycle & health checks).</div>

      <div class="grid-2" style="margin-top:10px;">
        <div>
          <label>Instagram Session ID</label>
          <select id="wsSessionIdSelect" onchange="handleSessionDropdownChange('ws')"></select>
          <input id="wsSessionIdCustom" type="password" placeholder="Paste new sessionid value" style="display:none; margin-top:6px;" />
          <label>GC Name Text</label>
          <input id="wsGcName" placeholder="Group rename text" />
          <label>Message Text</label>
          <input id="wsMsgText" placeholder="Message body text" />
        </div>
        <div>
          <div class="two-col-inline">
            <div>
              <label>Thread ID (numeric)</label>
              <div class="row" style="margin:0;">
                <input id="wsThreadId" placeholder="Primary numeric thread ID" style="flex:1;" />
                <button class="secondary" onclick="fillSingleThreadIdInto('wsThreadId')" title="Use the chat selected in section 2's fetched list">📋</button>
                <button class="secondary" onclick="globalFetchChats('wsThreadId', true)" title="Global GC Fetcher">🌐</button>
              </div>
            </div>
            <div>
              <label>Sockets (1–10, live changeable)</label>
              <input id="wsSocketPool" type="number" min="1" max="10" value="1" />
            </div>
          </div>
          <label>Extra Thread IDs (optional comma-separated, processed one-by-one)</label>
          <div class="row" style="margin:0;">
            <input id="wsThreadIds" placeholder="Leave blank to use Thread ID above" style="flex:1;" />
            <button class="secondary" onclick="fillThreadIdsListInto('wsThreadIds')" title="Use all chats selected in section 2's fetched list">📋</button>
          </div>
          <div class="two-col-inline">
            <div>
              <label>Msg Min Delay (s)</label>
              <input id="wsDelayMin" type="number" step="0.01" min="0.01" value="0.1" />
            </div>
            <div>
              <label>Msg Max Delay (s)</label>
              <input id="wsDelayMax" type="number" step="0.01" min="0.01" value="0.2" />
            </div>
          </div>
          <div class="two-col-inline">
            <div>
              <label>Rename Min Delay (s)</label>
              <input id="wsRenameMin" type="number" step="0.5" min="1" value="5" />
            </div>
            <div>
              <label>Rename Max Delay (s)</label>
              <input id="wsRenameMax" type="number" step="0.5" min="1" value="15" />
            </div>
          </div>
          <div class="row">
            <button onclick="addWsSession()">Add & Start WS Session</button>
          </div>
        </div>
      </div>

      <div id="wsSessionsList" class="muted" style="margin-top:12px;">No WebSocket sessions yet.</div>
    </div>

    <div class="card">
      <h2>6B. Sticker Sender (igrapiweb)</h2>
      <div class="muted" id="stickerMetaBar">Upload an image; it's padded onto a transparent square (a sticker-style look) and sent as a photo attachment via igrapiweb's send_media. This is not a true Instagram sticker — igrapiweb has no API for Instagram's own sticker tray, and there's no way to generate one from an arbitrary image either way (see chat for why). Same socket pool, rotation, auto-recycle & health-check engine as section 6.</div>

      <div class="grid-2" style="margin-top:10px;">
        <div>
          <label>Instagram Session ID</label>
          <select id="stickerSessionIdSelect" onchange="handleSessionDropdownChange('sticker')"></select>
          <input id="stickerSessionIdCustom" type="password" placeholder="Paste new sessionid value" style="display:none; margin-top:6px;" />
          <label>Sticker Image</label>
          <input id="stickerImageFile" type="file" accept="image/*" />
        </div>
        <div>
          <div class="two-col-inline">
            <div>
              <label>Thread ID (numeric)</label>
              <div class="row" style="margin:0;">
                <input id="stickerThreadId" placeholder="Numeric thread ID" style="flex:1;" />
                <button class="secondary" onclick="fillSingleThreadIdInto('stickerThreadId')" title="Use the chat selected in section 2's fetched list">📋</button>
                <button class="secondary" onclick="globalFetchChats('stickerThreadId', true)" title="Global GC Fetcher">🌐</button>
              </div>
            </div>
            <div>
              <label>Sockets (1–10, live changeable)</label>
              <input id="stickerSocketPool" type="number" min="1" max="10" value="1" />
            </div>
          </div>
          <div class="two-col-inline">
            <div>
              <label>Min Delay (s)</label>
              <input id="stickerDelayMin" type="number" step="0.5" min="0.5" value="2" />
            </div>
            <div>
              <label>Max Delay (s)</label>
              <input id="stickerDelayMax" type="number" step="0.5" min="0.5" value="4" />
            </div>
          </div>
          <div class="row">
            <button onclick="addStickerSession()">Add & Start Sticker Session</button>
          </div>
        </div>
      </div>

      <div id="stickerSessionsList" class="muted" style="margin-top:12px;">No sticker sessions yet.</div>
    </div>

    <div class="card">
      <h2>6C. NC Looper — Nickname/Title Loop (igrapiweb)</h2>
      <div class="muted" id="ncMetaBar">A separate engine dedicated purely to looping the GC title and/or your own nickname in the group, via igrapiweb's rename_group (title) and set_nickname (nickname) — real, distinct calls, not the same thing twice. It never sends any message, so its own socket pool is never busy with flood sends and renames stay on schedule at full, consistent speed. Same socket pool, rotation, auto-recycle & health-check engine as sections 6 and 6B.</div>

      <div class="grid-2" style="margin-top:10px;">
        <div>
          <label>Instagram Session ID</label>
          <select id="ncSessionIdSelect" onchange="handleSessionDropdownChange('nc')"></select>
          <input id="ncSessionIdCustom" type="password" placeholder="Paste new sessionid value" style="display:none; margin-top:6px;" />
          <label>Loop Target</label>
          <select id="ncRenameTarget">
            <option value="title">GC Title only</option>
            <option value="nickname">My Nickname only</option>
            <option value="both">Both</option>
          </select>
        </div>
        <div>
          <label>GC Name Text (base title, used for Title/Both)</label>
          <input id="ncGcNameText" placeholder="Base title, an emoji is appended automatically" />
          <label>Nickname Text (used for Nickname/Both)</label>
          <input id="ncNicknameText" placeholder="Your nickname in this group" />
          <div class="two-col-inline">
            <div>
              <label>Thread ID (numeric)</label>
              <div class="row" style="margin:0;">
                <input id="ncThreadId" placeholder="Numeric thread ID" style="flex:1;" />
                <button class="secondary" onclick="fillSingleThreadIdInto('ncThreadId')" title="Use the chat selected in section 2's fetched list">📋</button>
                <button class="secondary" onclick="globalFetchChats('ncThreadId', true)" title="Global GC Fetcher">🌐</button>
              </div>
            </div>
            <div>
              <label>Sockets (1–10, live changeable)</label>
              <input id="ncSocketPool" type="number" min="1" max="10" value="1" />
            </div>
          </div>
          <div class="two-col-inline">
            <div>
              <label>Min Delay (s)</label>
              <input id="ncRenameMin" type="number" step="0.05" min="0.05" value="5" />
            </div>
            <div>
              <label>Max Delay (s)</label>
              <input id="ncRenameMax" type="number" step="0.05" min="0.05" value="15" />
            </div>
          </div>
          <div class="row">
            <button onclick="addNcSession()">Add & Start NC Session</button>
          </div>
        </div>
      </div>

      <div id="ncSessionsList" class="muted" style="margin-top:12px;">No NC sessions yet.</div>
    </div>

    <div class="grid-2">
      <div class="card">
        <h2>7. Active Tasks</h2>
        <div id="tasksList" class="muted">No tasks yet.</div>
      </div>

      <div class="card">
        <h2>8. Message & Group Rename Templates</h2>
        <div class="muted">Enter <strong>one line</strong> using <code>{TARGET}</code>. Picks a random emoji formatted as <code>&lt;😎&gt;</code> on each of the 11 lines.</div>
        <label>Single Line Message Template</label>
        <input id="templateLineInput" type="text" placeholder="<{TARGET}> Kɪ Mᴀᴀ Mᴏᴛɪ !< Gᴀɴᴅ Wᴀʟɪ> Rᴀɴᴅ!> <😎>" />

        <label>Group Name Template (when NC is ON, uses <code>{TARGET}</code> + <code>&lt;⚡️&gt;</code>)</label>
        <input id="groupTitleInput" type="text" placeholder="{TARGET} <⚡️>" />

        <div class="row">
          <button onclick="saveTemplate()">Save Templates</button>
          <button class="warn" onclick="resetTemplate()">Reset Defaults</button>
        </div>
      </div>
    </div>

    <div class="card">
      <h2>9. Add User to Selected Group (With Safety Cooldown)</h2>
      <div class="muted">Adds a specific user (numeric IG ID or <code>@username</code>) to selected group threads with a minimum <strong>20s safety cooldown</strong> between groups.</div>
      <div class="grid-2" style="margin-top:8px;">
        <div>
          <label>Account</label>
          <select id="addMemberAccount"></select>

          <label>User ID or @Username to Add</label>
          <input id="addMemberInput" type="text" placeholder="e.g. 1234567890 or @username" />
        </div>
        <div>
          <label>Target Group Thread IDs (uses Selected Thread IDs if left blank)</label>
          <input id="addMemberThreadIds" type="text" placeholder="Leave blank to use Selected Thread IDs" />

          <label>Safety Cooldown Between Groups (sec, min 20s)</label>
          <input id="addMemberCooldown" type="number" min="20" step="1" value="25" />
        </div>
      </div>
      <div class="row">
        <button onclick="addUserToSelectedGroups()">Add to Selected Group(s)</button>
        <button class="secondary" onclick="globalFetchChats('addMemberThreadIds', true)">🌐 Fetch GCs</button>
      </div>
      <div id="addMemberResult" class="link-box">
        <div class="muted">No member-add actions run yet.</div>
      </div>
    </div>

    <div class="card">
      <div class="top" style="margin-bottom:4px;">
        <div>
          <h2 style="margin:0;">10. System & Activity Logs</h2>
          <div class="muted" id="logsCountBar">Showing latest panel events and errors.</div>
        </div>
        <div class="row" style="margin:0;">
          <button class="secondary" onclick="refreshState()">Refresh Logs</button>
          <button class="danger" onclick="clearLogs()">Delete Logs</button>
        </div>
      </div>
      <div id="panelLogsBox" class="logs-box">No logs recorded yet.</div>
    </div>
  </div>

  <div class="toast" id="toast"></div>

  <script>
    const TOKEN_KEY = "ig_panel_token";
    document.getElementById("tokenInput").value = localStorage.getItem(TOKEN_KEY) || "";

    // Persistent session ID: paste it once in any of these fields, it's remembered and
    // mirrored into all the others, so it never needs to be pasted twice.
    const SID_KEY = "ig_panel_sessionid";
    const KNOWN_SIDS_KEY = "ig_panel_known_sessionids";

    function maskSid(sid) {
      const s = String(sid || "").trim();
      if (s.length <= 16) return s;
      return `${s.slice(0, 10)}...${s.slice(-6)}`;
    }

    function getKnownSessionIds(extraSids = []) {
      const seen = new Set();
      const out = [];
      const add = (val) => {
        const clean = String(val || "").trim().replace(/^["']|["']$/g, "");
        if (clean && !seen.has(clean)) {
          seen.add(clean);
          out.push(clean);
        }
      };
      try {
        const stored = JSON.parse(localStorage.getItem(KNOWN_SIDS_KEY) || "[]");
        if (Array.isArray(stored)) stored.forEach(add);
      } catch (_) {}
      add(localStorage.getItem(SID_KEY));
      add(document.getElementById("globalSessionId")?.value);
      add(document.getElementById("sidInput")?.value);
      add(document.getElementById("inviteSessionId")?.value);
      extraSids.forEach(add);
      localStorage.setItem(KNOWN_SIDS_KEY, JSON.stringify(out));
      return out;
    }

    let sidAccountLabels = {};

    function formatAccountDropdownLabel(sid, explicitName = "") {
      const cleanSid = String(sid || "").trim();
      if (explicitName && explicitName.trim()) {
        const lbl = explicitName.trim();
        return lbl.startsWith("@") ? lbl : `@${lbl}`;
      }
      if (sidAccountLabels[cleanSid]) {
        return sidAccountLabels[cleanSid];
      }
      return maskSid(cleanSid);
    }

    function refreshSessionIdDropdowns(extraSids = [], labelMap = {}) {
      sidAccountLabels = Object.assign({}, sidAccountLabels, labelMap || {});
      const sids = getKnownSessionIds(extraSids);
      for (const prefix of ["ws", "sticker", "nc"]) {
        const sel = document.getElementById(`${prefix}SessionIdSelect`);
        const customInp = document.getElementById(`${prefix}SessionIdCustom`);
        if (!sel) continue;
        const prev = sel.value;
        const opts = sids.map(sid => {
          const label = formatAccountDropdownLabel(sid, sidAccountLabels[sid] || "");
          return `<option value="${escapeHtml(sid)}">${escapeHtml(label)}</option>`;
        });
        opts.push(`<option value="__custom__">+ Paste new Session ID...</option>`);
        sel.innerHTML = opts.join("");
        if (prev && (prev === "__custom__" || sids.includes(prev))) {
          sel.value = prev;
        } else if (sids.length > 0) {
          sel.value = sids[0];
        } else {
          sel.value = "__custom__";
        }
        if (customInp) {
          customInp.style.display = sel.value === "__custom__" ? "block" : "none";
        }
      }
    }

    function handleSessionDropdownChange(prefix) {
      const sel = document.getElementById(`${prefix}SessionIdSelect`);
      const customInp = document.getElementById(`${prefix}SessionIdCustom`);
      if (!sel || !customInp) return;
      customInp.style.display = sel.value === "__custom__" ? "block" : "none";
    }

    function getSelectedSessionId(prefix) {
      const sel = document.getElementById(`${prefix}SessionIdSelect`);
      const customInp = document.getElementById(`${prefix}SessionIdCustom`);
      if (!sel) return "";
      if (sel.value === "__custom__") {
        const val = (customInp?.value || "").trim();
        if (val) getKnownSessionIds([val]);
        return val;
      }
      return (sel.value || "").trim();
    }

    (function setupPersistentSessionId() {
      const fields = ["globalSessionId", "sidInput", "inviteSessionId"];
      const saved = localStorage.getItem(SID_KEY) || "";
      for (const id of fields) {
        const el = document.getElementById(id);
        if (el && saved && !el.value) el.value = saved;
      }
      for (const id of fields) {
        const el = document.getElementById(id);
        if (!el) continue;
        el.addEventListener("input", () => {
          const val = el.value.trim();
          if (!val) return;
          localStorage.setItem(SID_KEY, val);
          getKnownSessionIds([val]);
          refreshSessionIdDropdowns([val]);
          for (const otherId of fields) {
            if (otherId === id) continue;
            const other = document.getElementById(otherId);
            if (other && !other.value) other.value = val;
          }
        });
      }
      refreshSessionIdDropdowns();
    })();

    async function globalFetchChats(targetInputId, onlyGroups = true) {
      try {
        let rawSel = document.getElementById("taskAccount")?.value || "";
        if (!rawSel) {
          for (const id of ["mgcLoginSelect", "fwdLoginSelect", "inviteAccount", "gcCreatorAccount", "addMemberAccount"]) {
            const v = document.getElementById(id)?.value || "";
            if (v) {
              rawSel = v.startsWith("ws:") || v.startsWith("ig:") ? v : `ig:${v}`;
              break;
            }
          }
        }
        const parsed = parseSelectedLogin(rawSel);
        const params = new URLSearchParams();
        if (parsed.ws_uid) params.set("ws_uid", parsed.ws_uid);
        if (parsed.username) params.set("username", parsed.username);
        const sidOverride = (document.getElementById("globalSessionId")?.value || document.getElementById("inviteSessionId")?.value || "").trim();
        if (!parsed.ws_uid && !parsed.username && sidOverride) {
          params.set("session_id", sidOverride);
        }
        showToast(onlyGroups ? "Fetching GCs globally..." : "Fetching chats globally...");
        const { data } = await api(`/api/threads?${params.toString()}`, "GET", null, 90000);
        const allItems = Array.isArray(data.threads) ? data.threads : [];
        const filtered = onlyGroups ? allItems.filter(t => Boolean(t.is_group)) : allItems;
        loadedThreads = filtered.length ? filtered : allItems;
        renderThreadPicker();
        const ids = loadedThreads.map(t => String(t.id).trim()).filter(s => /^\\d+$/.test(s));
        if (targetInputId && ids.length) {
          const inp = document.getElementById(targetInputId);
          if (inp) {
            inp.value = ids.length === 1 || targetInputId === "wsThreadId" || targetInputId === "stickerThreadId" || targetInputId === "ncThreadId"
              ? ids[0]
              : ids.join(", ");
          }
        }
        const stEl = document.getElementById("threadStatus");
        if (stEl) stEl.textContent = `${loadedThreads.length} ${onlyGroups ? "GCs" : "chats"} loaded`;
        showToast(`Fetched ${loadedThreads.length} ${onlyGroups ? "GC(s)" : "chat(s)"}`);
      } catch (e) {
        showToast(e.message, true);
      }
    }

    let loadedThreads = [];
    let latestCreatedIds = [];
    let latestExtractedLinks = [];

    function showToast(msg, err = false) {
      const el = document.getElementById("toast");
      el.textContent = msg;
      el.style.borderColor = err ? "#ef4444" : "#22c55e";
      el.style.display = "block";
      clearTimeout(window._t);
      window._t = setTimeout(() => { el.style.display = "none"; }, 4500);
    }

    function saveToken() {
      localStorage.setItem(TOKEN_KEY, document.getElementById("tokenInput").value.trim());
      showToast("Token saved");
      refreshState();
    }

    async function api(path, method = "GET", body = null, timeoutMs = 30000) {
      const tok = localStorage.getItem(TOKEN_KEY) || "";
      const headers = { "Content-Type": "application/json" };
      if (tok) headers["X-Panel-Token"] = tok;
      const ctrl = new AbortController();
      const timer = setTimeout(() => {
        try { ctrl.abort(new Error(`timed out after ${timeoutMs}ms`)); }
        catch (e) { ctrl.abort(); } // older browsers reject an Error reason
      }, timeoutMs);
      let res;
      try {
        res = await fetch(path, {
          method,
          headers,
          body: body ? JSON.stringify(body) : null,
          signal: ctrl.signal,
        });
      } catch (e) {
        if (e.name === "AbortError" || ctrl.signal.aborted) {
          throw new Error(`Request timed out after ${Math.round(timeoutMs / 1000)}s: ${path}`);
        }
        throw e;
      } finally {
        clearTimeout(timer);
      }
      const data = await res.json().catch(() => ({}));
      if (!res.ok && res.status !== 202) {
        throw new Error(data.detail || `Request failed (${res.status})`);
      }
      return { status: res.status, data };
    }

    function parseSelectedLogin(rawVal) {
      const v = String(rawVal || "").trim();
      if (v.startsWith("ws:")) return { ws_uid: v.slice(3), username: null };
      if (v.startsWith("ig:")) return { ws_uid: null, username: v.slice(3) };
      return { ws_uid: null, username: v || null };
    }

    function syncAccountSelectors(val) {
      if (!val) return;
      const parsed = parseSelectedLogin(val);
      if (parsed.username) {
        for (const id of ["gcCreatorAccount", "addMemberAccount"]) {
          const el = document.getElementById(id);
          if (el && Array.from(el.options).some(o => o.value === parsed.username)) {
            el.value = parsed.username;
          }
        }
      }
      for (const id of ["mgcLoginSelect", "fwdLoginSelect", "inviteAccount"]) {
        const el = document.getElementById(id);
        if (el && Array.from(el.options).some(o => o.value === val)) {
          el.value = val;
        }
      }
    }

    function parseThreadStringList(rawStr) {
      return String(rawStr || "")
        .split(",")
        .map(s => s.trim())
        .filter(s => /^\\d+$/.test(s));
    }

    function getSelectedThreadStrings() {
      return parseThreadStringList(document.getElementById("threadIdsInput").value);
    }

    function renderThreadPicker() {
      const selected = new Set(getSelectedThreadStrings());
      const picker = document.getElementById("threadPicker");
      if (!loadedThreads.length) {
        picker.innerHTML = "";
        return;
      }
      picker.innerHTML = loadedThreads.map(t => {
        const idStr = String(t.id);
        const isPicked = selected.has(idStr);
        return `<button type="button" class="pick-btn ${isPicked ? "picked" : "secondary"}" onclick="toggleThreadId('${idStr}')">
          <span>${isPicked ? "✅" : "⬜"} ${escapeHtml(t.label)}</span>
          <span class="tid-mono">${escapeHtml(idStr)}</span>
        </button>`;
      }).join("");
    }

    function escapeHtml(s) {
      return String(s || "")
        .replace(/&/g, "&amp;")
        .replace(/</g, "&lt;")
        .replace(/>/g, "&gt;")
        .replace(/"/g, "&quot;")
        .replace(/'/g, "&#39;");
    }

    function toggleThreadId(idStr) {
      const cleanId = String(idStr).trim();
      const input = document.getElementById("threadIdsInput");
      const list = getSelectedThreadStrings();
      const idx = list.indexOf(cleanId);
      if (idx >= 0) list.splice(idx, 1);
      else list.push(cleanId);
      input.value = list.join(", ");
      renderThreadPicker();
    }

    function selectAllLoaded(selectAll) {
      if (!loadedThreads.length) return showToast("Fetch GCs/chats first", true);
      document.getElementById("threadIdsInput").value = selectAll
        ? loadedThreads.map(t => String(t.id).trim()).filter(s => /^\\d+$/.test(s)).join(", ")
        : "";
      renderThreadPicker();
    }

    let isRefreshing = false;
    async function refreshState() {
      if (isRefreshing) return;
      isRefreshing = true;
      try {
        const { data } = await api("/api/state");
        const s = data.stats;
        document.getElementById("statsBar").textContent =
          `CPU ${s.cpu_percent}% · RAM ${s.ram_percent}% (${s.ram_used_gb}/${s.ram_total_gb} GB) · RSS ${s.rss_mb} MB · Sent ${data.global_messages_sent} · Uptime ${data.uptime}`;

        document.getElementById("wsMetaBar").textContent =
          `igrapiweb: ${data.igrapiweb_available ? "Available" : "Not Installed"} · Default Pool Size: ${data.ws_socket_pool} · WS-only recycle active`;

        const accs = Object.keys(data.accounts || {});
        const wsList = data.ws_sessions || [];
        const stickerListAll = data.sticker_sessions || [];
        const ncListAll = data.nc_sessions || [];
        const knownServerSids = [];
        const serverLabelMap = {};
        for (const [uname, meta] of Object.entries(data.accounts || {})) {
          if (meta && meta.session_id) {
            knownServerSids.push(meta.session_id);
            serverLabelMap[meta.session_id] = `@${uname}`;
          }
        }
        for (const arr of [wsList, stickerListAll, ncListAll]) {
          for (const item of arr) {
            if (item && item.session_id) {
              knownServerSids.push(item.session_id);
              if (item.account_name) {
                serverLabelMap[item.session_id] = item.account_name;
              }
            }
          }
        }
        refreshSessionIdDropdowns(knownServerSids, serverLabelMap);
        const mgcJobs = data.multi_gc_jobs || [];
        const fwdJobs = data.forward_jobs || [];
        const cJobs = data.group_creator_jobs || [];
        const stdTasks = data.tasks || [];

        const runningItems = [];
        for (const j of fwdJobs) {
          if (j.running) {
            runningItems.push({
              kind: "Forward",
              id: j.job_id,
              title: `${escapeHtml(j.label || "")} · <strong>${escapeHtml(j.preview || "")}</strong>`,
              meta: `GCs: ${(j.thread_ids || []).length} · Sent: ${j.msg_count || 0} · ${escapeHtml(j.last_event || "")} (${escapeHtml(j.last_update || "")})`,
              stopHtml: `<button class="danger" onclick="stopForward('${escapeHtml(j.job_id)}')">Stop</button>`,
            });
          }
        }
        for (const t of stdTasks) {
          if (t.running) {
            runningItems.push({
              kind: "Task",
              id: t.task_id,
              title: `${escapeHtml(t.username || "")} → <strong>${escapeHtml(t.target_name || "")}</strong>`,
              meta: `Threads: ${(t.thread_ids || []).length} · Sent: ${t.msg_count || 0} · ${escapeHtml(t.last_event || "")} (${escapeHtml(t.last_update || "")})`,
              stopHtml: `<button class="danger" onclick="stopTask('${escapeHtml(t.task_id)}')">Stop</button>`,
            });
          }
        }
        for (const j of mgcJobs) {
          if (j.running) {
            runningItems.push({
              kind: "Multi-GC",
              id: j.job_id,
              title: `${escapeHtml(j.label || "")} · <strong>${escapeHtml(j.target_name || "")}</strong>`,
              meta: `GCs: ${(j.thread_ids || []).length} · Sent: ${j.msg_count || 0} · NC: ${j.rename_count || 0} · ${escapeHtml(j.last_event || "")} (${escapeHtml(j.last_update || "")})`,
              stopHtml: `<button class="danger" onclick="stopMultiGc('${escapeHtml(j.job_id)}')">Stop</button>`,
            });
          }
        }
        for (const j of cJobs) {
          if (j.running) {
            runningItems.push({
              kind: "Creator",
              id: j.job_id,
              title: `@${escapeHtml(j.username || "")} · <strong>${j.created_count || 0}/${j.count || 0}</strong> created`,
              meta: `${escapeHtml(j.last_event || "")} (${escapeHtml(j.last_update || "")})`,
              stopHtml: `<button class="danger" onclick="stopGroupCreator('${escapeHtml(j.job_id)}')">Stop</button>`,
            });
          }
        }
        for (const w of wsList) {
          const wst = w.stats || {};
          if (wst.status === "live") {
            runningItems.push({
              kind: "WS",
              id: w.session_name || w.uid,
              title: `<strong>${escapeHtml(w.session_name || "")}</strong> · Thread <span class="tid-mono">${escapeHtml(w.thread_id || "")}</span>`,
              meta: `Sockets: ${wst.sockets_live || 0}/${wst.sockets_total || 0} · Sent: ${wst.sent || 0} · Renames: ${wst.renames || 0}`,
              stopHtml: `<button class="danger" onclick="wsAction('${escapeHtml(w.uid)}', 'stop')">Stop</button>`,
            });
          }
        }
        for (const w of (data.sticker_sessions || [])) {
          const wst = w.stats || {};
          if (wst.status === "live") {
            runningItems.push({
              kind: "Sticker",
              id: w.session_name || w.uid,
              title: `<strong>${escapeHtml(w.session_name || "")}</strong> · Thread <span class="tid-mono">${escapeHtml(w.thread_id || "")}</span>`,
              meta: `Sockets: ${wst.sockets_live || 0}/${wst.sockets_total || 0} · Sent: ${wst.sent || 0} · Fail: ${wst.failed || 0}`,
              stopHtml: `<button class="danger" onclick="stickerAction('${escapeHtml(w.uid)}', 'stop')">Stop</button>`,
            });
          }
        }
        for (const w of (data.nc_sessions || [])) {
          const wst = w.stats || {};
          if (wst.status === "live") {
            runningItems.push({
              kind: "NC",
              id: w.session_name || w.uid,
              title: `<strong>${escapeHtml(w.session_name || "")}</strong> · Thread <span class="tid-mono">${escapeHtml(w.thread_id || "")}</span>`,
              meta: `Sockets: ${wst.sockets_live || 0}/${wst.sockets_total || 0} · Renames: ${wst.renames || 0} · Nicknames: ${wst.nickname_changes || 0} · Fail: ${wst.failed || 0}`,
              stopHtml: `<button class="danger" onclick="ncAction('${escapeHtml(w.uid)}', 'stop')">Stop</button>`,
            });
          }
        }

        const runBox = document.getElementById("allRunningTasksList");
        const runSummary = document.getElementById("allRunningSummary");
        runSummary.textContent = `Currently running: ${runningItems.length} active item(s) across all sections.`;
        if (!runningItems.length) {
          runBox.innerHTML = `<div class="muted">No running tasks right now.</div>`;
        } else {
          runBox.innerHTML = runningItems.map(item => `
            <div class="list-item">
              <div>
                <div><span class="badge on">RUNNING</span> <span class="badge speed-badge">${escapeHtml(item.kind)}</span> <strong>${escapeHtml(item.id)}</strong> · ${item.title}</div>
                <div class="muted">${item.meta}</div>
              </div>
              ${item.stopHtml}
            </div>
          `).join("");
        }

        const loginOptions = [];
        for (const w of wsList) {
          loginOptions.push({ val: `ws:${w.uid}`, text: `WS: ${w.session_name}` });
        }
        for (const u of accs) {
          loginOptions.push({ val: `ig:${u}`, text: `@${u} (saved)` });
        }

        for (const id of ["taskAccount", "mgcLoginSelect", "fwdLoginSelect", "inviteAccount"]) {
          const sel = document.getElementById(id);
          const prev = sel.value;
          sel.innerHTML = loginOptions.map(o => `<option value="${escapeHtml(o.val)}">${escapeHtml(o.text)}</option>`).join("");
          if (loginOptions.some(o => o.val === prev)) sel.value = prev;
        }

        for (const id of ["gcCreatorAccount", "addMemberAccount"]) {
          const sel = document.getElementById(id);
          const prev = sel.value;
          sel.innerHTML = accs.map(u => `<option value="${escapeHtml(u)}">@${escapeHtml(u)}</option>`).join("");
          if (accs.includes(prev)) sel.value = prev;
        }

        const accBox = document.getElementById("accountsList");
        if (!accs.length) {
          accBox.innerHTML = `<div class="muted">No saved accounts yet.</div>`;
        } else {
          accBox.innerHTML = accs.map(u => {
            const m = data.accounts[u];
            return `<div class="list-item">
              <div><strong>@${escapeHtml(u)}</strong> <span class="muted">(${escapeHtml(m.auth_method || "saved")})</span></div>
              <button class="secondary" onclick="deleteAccount('${escapeHtml(u)}')">Remove</button>
            </div>`;
          }).join("");
        }

        const mgcBox = document.getElementById("multiGcJobsList");
        if (!mgcJobs.length) {
          mgcBox.innerHTML = `<div class="muted">No Multi-GC sender jobs yet.</div>`;
        } else {
          mgcBox.innerHTML = mgcJobs.map(j => `
            <div class="list-item">
              <div>
                <div><strong>${escapeHtml(j.job_id)}</strong> · ${escapeHtml(j.label)} · <strong>${escapeHtml(j.target_name)}</strong>
                  <span class="badge ${j.running ? "on" : "off"}">${j.running ? "RUNNING" : "STOPPED"}</span>
                  <span class="badge speed-badge">${escapeHtml((j.speed_mode || "slow").toUpperCase())}</span>
                  <span class="badge nc-badge">${j.use_nc ? "WITH NC" : "NO NC"}</span>
                </div>
                <div class="muted">GCs: ${(j.thread_ids || []).length} · Sent: ${j.msg_count} · NC: ${j.rename_count} · ${escapeHtml(j.last_event || "")} (${escapeHtml(j.last_update || "")})</div>
              </div>
              ${j.running ? `<button class="danger" onclick="stopMultiGc('${escapeHtml(j.job_id)}')">Stop</button>` : ""}
            </div>
          `).join("");
        }

        const fwdBox = document.getElementById("fwdJobsList");
        if (!fwdJobs.length) {
          fwdBox.innerHTML = `<div class="muted">No forward jobs yet.</div>`;
        } else {
          fwdBox.innerHTML = fwdJobs.map(j => `
            <div class="list-item">
              <div>
                <div><strong>${escapeHtml(j.job_id)}</strong> · ${escapeHtml(j.label)} · <strong>${escapeHtml(j.preview)}</strong>
                  <span class="badge ${j.running ? "on" : "off"}">${j.running ? "RUNNING" : "STOPPED"}</span>
                  <span class="badge speed-badge">${j.interval_sec ? escapeHtml(String(j.interval_sec)) + "S" : escapeHtml((j.speed_mode || "slow").toUpperCase())}</span>
                  <span class="badge">${j.mode === "forward" ? "FORWARD" : "COPY"}</span>
                  <span class="badge">${j.use_nc ? "WITH NC" : "NO NC"}</span>
                </div>
                <div class="muted">${j.source_thread_id ? "From " + escapeHtml(j.source_thread_id) + " → " : ""}${(j.thread_ids || []).length} GC(s) · Sent: ${j.msg_count}${j.max_count ? " / " + j.max_count : ""}${j.use_nc ? " · Renamed: " + (j.rename_count || 0) : ""} · ${escapeHtml(j.last_event || "")} (${escapeHtml(j.last_update || "")})</div>
                ${j.running ? `<div class="row" style="margin-top:6px;">
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', -1)">Delay -1</button>
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', -0.1)">Delay -0.1</button>
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', 0.1)">Delay +0.1</button>
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', 1)">Delay +1</button>
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', null, null, 0.1)">0.1s</button>
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', null, 'fast')">Fast</button>
                  <button class="secondary" onclick="fwdAdjust('${escapeHtml(j.job_id)}', null, 'slow')">Slow</button>
                </div>` : ""}
              </div>
              ${j.running ? `<button class="danger" onclick="stopForward('${escapeHtml(j.job_id)}')">Stop</button>` : ""}
            </div>
          `).join("");
        }

        const tBox = document.getElementById("tasksList");
        if (!stdTasks.length) {
          tBox.innerHTML = `<div class="muted">No tasks created yet.</div>`;
        } else {
          tBox.innerHTML = stdTasks.map(t => `
            <div class="list-item">
              <div>
                <div><strong>${escapeHtml(t.task_id)}</strong> · ${escapeHtml(t.username || "")} → <strong>${escapeHtml(t.target_name)}</strong>
                  <span class="badge ${t.running ? "on" : "off"}">${t.running ? "RUNNING" : "STOPPED"}</span>
                  <span class="badge speed-badge">${escapeHtml((t.speed_mode || "slow").toUpperCase())}</span>
                  <span class="badge nc-badge">${t.use_nc !== false ? "WITH NC" : "NO NC"}</span>
                </div>
                <div class="muted">Sent: ${t.msg_count} · ${escapeHtml(t.last_event || "Idle")} (${escapeHtml(t.last_update || "")})</div>
              </div>
              <div class="row" style="margin:0;">
                ${t.running
                  ? `<button class="danger" onclick="stopTask('${escapeHtml(t.task_id)}')">Stop</button>`
                  : `<button class="secondary" onclick="removeTask('${escapeHtml(t.task_id)}')">Remove</button>`}
              </div>
            </div>
          `).join("");
        }

        const cBox = document.getElementById("creatorJobsList");
        if (!cJobs.length) {
          cBox.innerHTML = `<div class="muted">No group creation jobs yet.</div>`;
        } else {
          const allIds = [];
          for (const j of cJobs) {
            for (const cid of (j.created_ids || [])) {
              if (!allIds.includes(String(cid))) allIds.push(String(cid));
            }
          }
          latestCreatedIds = allIds;

          cBox.innerHTML = cJobs.map(j => `
            <div class="list-item">
              <div>
                <div><strong>${escapeHtml(j.job_id)}</strong> · @${escapeHtml(j.username)} · <strong>${j.created_count}/${j.count}</strong> created
                  <span class="badge ${j.running ? "on" : "off"}">${j.running ? "CREATING" : "DONE"}</span>
                </div>
                <div class="muted">${escapeHtml(j.last_event || "")} (${escapeHtml(j.last_update || "")})</div>
                ${(j.created_ids && j.created_ids.length)
                  ? `<div class="tid-mono" style="margin-top:4px;">IDs: ${escapeHtml(j.created_ids.join(", "))}</div>`
                  : ""}
              </div>
              ${j.running ? `<button class="danger" onclick="stopGroupCreator('${escapeHtml(j.job_id)}')">Stop</button>` : ""}
            </div>
          `).join("");
        }

        const wsBox = document.getElementById("wsSessionsList");
        if (!wsList.length) {
          wsBox.innerHTML = `<div class="muted">No WebSocket sessions added yet.</div>`;
        } else {
          wsBox.innerHTML = wsList.map(w => {
            const st = w.stats || {};
            const live = st.status === "live";
            const sockInpId = `wsLiveSock_${w.uid}`;
            const activeSockEl = document.getElementById(sockInpId);
            const curSockVal = (activeSockEl && document.activeElement === activeSockEl)
              ? activeSockEl.value
              : (w.socket_pool || 1);
            return `<div class="list-item">
              <div>
                <div><strong>${escapeHtml(w.session_name)}</strong> <span class="tid-mono">(${escapeHtml(w.uid)})</span> · Thread <span class="tid-mono">${escapeHtml(w.thread_id)}</span>
                  <span class="badge ${live ? "on" : "off"}">${escapeHtml((st.status || "stopped").toUpperCase())}</span>
                  <span class="badge speed-badge">🔌 ${st.sockets_live || 0}/${st.sockets_total || 0} (pool:${w.socket_pool || 1})</span>
                  ${st.session_status ? `<span class="badge nc-badge">🩺 ${escapeHtml(st.session_status)}</span>` : ""}
                </div>
                <div class="muted">Sent: ${st.sent || 0} · Fail: ${st.failed || 0} · Renames: ${st.renames || 0} · Recycles: ${st.recycles || 0} · Delay: ${w.delay_min}-${w.delay_max}s · Ren: ${w.rename_min}-${w.rename_max}s</div>
                ${st.last_error ? `<div class="tid-mono" style="color:#fca5a5; margin-top:2px;">Err: ${escapeHtml(st.last_error)}</div>` : ""}
                <div class="row" style="margin-top:6px;">
                  <span class="muted">Live Sockets (1–10):</span>
                  <input id="${escapeHtml(sockInpId)}" type="number" min="1" max="10" value="${curSockVal}" style="width:74px; padding:5px 8px;" />
                  <button class="secondary" onclick="wsSetSockets('${escapeHtml(w.uid)}')">Set Sockets</button>
                </div>
              </div>
              <div class="row" style="margin:0;">
                ${live
                  ? `<button class="danger" onclick="wsAction('${escapeHtml(w.uid)}', 'stop')">Stop</button>`
                  : `<button onclick="wsAction('${escapeHtml(w.uid)}', 'start')">Start</button>`}
                <button class="secondary" onclick="wsAdjust('${escapeHtml(w.uid)}', -0.1, 0)">Msg -0.1</button>
                <button class="secondary" onclick="wsAdjust('${escapeHtml(w.uid)}', 0.1, 0)">Msg +0.1</button>
                <button class="secondary" onclick="wsAdjust('${escapeHtml(w.uid)}', 0, -1)">Ren -1</button>
                <button class="secondary" onclick="wsAdjust('${escapeHtml(w.uid)}', 0, 1)">Ren +1</button>
                <button class="secondary" onclick="wsAction('${escapeHtml(w.uid)}', 'recycle')">Recycle</button>
                <button class="secondary" onclick="wsDelete('${escapeHtml(w.uid)}')">Delete</button>
              </div>
            </div>`;
          }).join("");
        }

        const stickerList = data.sticker_sessions || [];
        const stickerBox = document.getElementById("stickerSessionsList");
        if (!stickerList.length) {
          stickerBox.innerHTML = `<div class="muted">No sticker sessions added yet.</div>`;
        } else {
          stickerBox.innerHTML = stickerList.map(w => {
            const st = w.stats || {};
            const live = st.status === "live";
            const sockInpId = `stickerLiveSock_${w.uid}`;
            const activeSockEl = document.getElementById(sockInpId);
            const curSockVal = (activeSockEl && document.activeElement === activeSockEl)
              ? activeSockEl.value
              : (w.socket_pool || 1);
            return `<div class="list-item">
              <div>
                <div><strong>${escapeHtml(w.session_name)}</strong> <span class="tid-mono">(${escapeHtml(w.uid)})</span> · Thread <span class="tid-mono">${escapeHtml(w.thread_id)}</span>
                  <span class="badge ${live ? "on" : "off"}">${escapeHtml((st.status || "stopped").toUpperCase())}</span>
                  <span class="badge speed-badge">🔌 ${st.sockets_live || 0}/${st.sockets_total || 0} (pool:${w.socket_pool || 1})</span>
                  ${st.session_status ? `<span class="badge nc-badge">🩺 ${escapeHtml(st.session_status)}</span>` : ""}
                </div>
                <div class="muted">Sent: ${st.sent || 0} · Fail: ${st.failed || 0} · Recycles: ${st.recycles || 0} · Delay: ${w.delay_min}-${w.delay_max}s</div>
                ${st.last_error ? `<div class="tid-mono" style="color:#fca5a5; margin-top:2px;">Err: ${escapeHtml(st.last_error)}</div>` : ""}
                <div class="row" style="margin-top:6px;">
                  <span class="muted">Live Sockets (1–10):</span>
                  <input id="${escapeHtml(sockInpId)}" type="number" min="1" max="10" value="${curSockVal}" style="width:74px; padding:5px 8px;" />
                  <button class="secondary" onclick="stickerSetSockets('${escapeHtml(w.uid)}')">Set Sockets</button>
                </div>
              </div>
              <div class="row" style="margin:0;">
                ${live
                  ? `<button class="danger" onclick="stickerAction('${escapeHtml(w.uid)}', 'stop')">Stop</button>`
                  : `<button onclick="stickerAction('${escapeHtml(w.uid)}', 'start')">Start</button>`}
                <button class="secondary" onclick="stickerAdjust('${escapeHtml(w.uid)}', -0.5)">Delay -0.5</button>
                <button class="secondary" onclick="stickerAdjust('${escapeHtml(w.uid)}', 0.5)">Delay +0.5</button>
                <button class="secondary" onclick="stickerAction('${escapeHtml(w.uid)}', 'recycle')">Recycle</button>
                <button class="secondary" onclick="stickerDelete('${escapeHtml(w.uid)}')">Delete</button>
              </div>
            </div>`;
          }).join("");
        }

        const ncList = data.nc_sessions || [];
        const ncBox = document.getElementById("ncSessionsList");
        if (!ncList.length) {
          ncBox.innerHTML = `<div class="muted">No NC sessions added yet.</div>`;
        } else {
          ncBox.innerHTML = ncList.map(w => {
            const st = w.stats || {};
            const live = st.status === "live";
            const sockInpId = `ncLiveSock_${w.uid}`;
            const activeSockEl = document.getElementById(sockInpId);
            const curSockVal = (activeSockEl && document.activeElement === activeSockEl)
              ? activeSockEl.value
              : (w.socket_pool || 1);
            return `<div class="list-item">
              <div>
                <div><strong>${escapeHtml(w.session_name)}</strong> <span class="tid-mono">(${escapeHtml(w.uid)})</span> · Thread <span class="tid-mono">${escapeHtml(w.thread_id)}</span>
                  <span class="badge ${live ? "on" : "off"}">${escapeHtml((st.status || "stopped").toUpperCase())}</span>
                  <span class="badge speed-badge">🔌 ${st.sockets_live || 0}/${st.sockets_total || 0} (pool:${w.socket_pool || 1})</span>
                  ${st.session_status ? `<span class="badge nc-badge">🩺 ${escapeHtml(st.session_status)}</span>` : ""}
                </div>
                <div class="muted">
                  Target: <strong>${escapeHtml(w.rename_target || "title")}</strong>
                  ${(w.rename_target === "title" || w.rename_target === "both") ? ` · Title: "${escapeHtml(w.gc_name_text || "")}"` : ""}
                  ${(w.rename_target === "nickname" || w.rename_target === "both") ? ` · Nickname: "${escapeHtml(w.nickname_text || "")}"` : ""}
                </div>
                <div class="muted">Renames: ${st.renames || 0} · Nickname changes: ${st.nickname_changes || 0} · Fail: ${st.failed || 0} · Recycles: ${st.recycles || 0} · Delay: ${w.rename_min}-${w.rename_max}s</div>
                ${st.last_error ? `<div class="tid-mono" style="color:#fca5a5; margin-top:2px;">Err: ${escapeHtml(st.last_error)}</div>` : ""}
                <div class="row" style="margin-top:6px;">
                  <span class="muted">Live Sockets (1–10):</span>
                  <input id="${escapeHtml(sockInpId)}" type="number" min="1" max="10" value="${curSockVal}" style="width:74px; padding:5px 8px;" />
                  <button class="secondary" onclick="ncSetSockets('${escapeHtml(w.uid)}')">Set Sockets</button>
                </div>
              </div>
              <div class="row" style="margin:0;">
                ${live
                  ? `<button class="danger" onclick="ncAction('${escapeHtml(w.uid)}', 'stop')">Stop</button>`
                  : `<button onclick="ncAction('${escapeHtml(w.uid)}', 'start')">Start</button>`}
                <button class="secondary" onclick="ncAdjust('${escapeHtml(w.uid)}', -1)">Ren -1</button>
                <button class="secondary" onclick="ncAdjust('${escapeHtml(w.uid)}', 1)">Ren +1</button>
                <button class="secondary" onclick="ncAction('${escapeHtml(w.uid)}', 'recycle')">Recycle</button>
                <button class="secondary" onclick="ncDelete('${escapeHtml(w.uid)}')">Delete</button>
              </div>
            </div>`;
          }).join("");
        }

        const logsBox = document.getElementById("panelLogsBox");
        const logsCountBar = document.getElementById("logsCountBar");
        const logEntries = Array.isArray(data.logs) ? data.logs : [];
        logsCountBar.textContent = `Showing ${logEntries.length} log entries.`;
        if (!logEntries.length) {
          logsBox.innerHTML = `<div class="muted">No logs recorded yet.</div>`;
        } else {
          const wasNearBottom = (logsBox.scrollHeight - logsBox.scrollTop - logsBox.clientHeight) < 36;
          logsBox.innerHTML = logEntries.map(line => `<div class="log-line">${escapeHtml(line)}</div>`).join("");
          if (wasNearBottom) {
            logsBox.scrollTop = logsBox.scrollHeight;
          }
        }

        const tplEl = document.getElementById("templateLineInput");
        if (document.activeElement !== tplEl) {
          tplEl.value = data.template || "";
        }
        const gtEl = document.getElementById("groupTitleInput");
        if (document.activeElement !== gtEl) {
          gtEl.value = data.group_title_template || "{TARGET} <⚡️>";
        }
      } catch (e) {
        document.getElementById("statsBar").textContent = e && e.name === "AbortError" ? "State request timed out" : e.message;
      } finally {
        isRefreshing = false;
      }
    }

    async function clearLogs() {
      try {
        await api("/api/logs", "DELETE");
        document.getElementById("panelLogsBox").innerHTML = `<div class="muted">No logs recorded yet.</div>`;
        document.getElementById("logsCountBar").textContent = "Showing 0 log entries.";
        showToast("Logs deleted");
      } catch (e) {
        showToast(e.message, true);
      }
    }

    async function fetchThreads(onlyGroups = true) {
      const rawSel = document.getElementById("taskAccount").value;
      const parsed = parseSelectedLogin(rawSel);
      document.getElementById("threadStatus").textContent = "Loading...";
      try {
        const params = new URLSearchParams();
        if (parsed.ws_uid) params.set("ws_uid", parsed.ws_uid);
        if (parsed.username) params.set("username", parsed.username);
        const { data } = await api(`/api/threads?${params.toString()}`, "GET", null, 90000);
        const allItems = Array.isArray(data.threads) ? data.threads : [];
        loadedThreads = onlyGroups ? allItems.filter(t => Boolean(t.is_group)) : allItems;
        if (!loadedThreads.length && onlyGroups && allItems.length) {
          loadedThreads = allItems;
        }
        renderThreadPicker();
        document.getElementById("threadStatus").textContent = `${loadedThreads.length} ${onlyGroups ? "GCs" : "chats"} loaded`;
      } catch (e) {
        document.getElementById("threadStatus").textContent = "";
        showToast(e.message, true);
      }
    }

    function fillMultiGcFromSelected() {
      const tids = getSelectedThreadStrings();
      if (!tids.length) return showToast("Select or enter GC thread IDs first", true);
      document.getElementById("mgcThreadIdsInput").value = tids.join(", ");
      showToast(`Copied ${tids.length} GC ID(s)`);
    }

    function fillSingleThreadIdInto(inputId) {
      const tids = getSelectedThreadStrings();
      if (!tids.length) return showToast("Fetch & pick a chat in section 2 first", true);
      document.getElementById(inputId).value = tids[0];
      showToast(`Filled with thread ${tids[0]}`);
    }

    function fillThreadIdsListInto(inputId) {
      const tids = getSelectedThreadStrings();
      if (!tids.length) return showToast("Fetch & pick chats in section 2 first", true);
      document.getElementById(inputId).value = tids.join(", ");
      showToast(`Filled with ${tids.length} thread ID(s)`);
    }

    let fwdLoadedMessages = [];
    let fwdLoadedThread = "";
    let fwdSelected = null;

    function fwdToList() {
      const raw = document.getElementById("fwdThreadIds").value.trim();
      return raw ? parseThreadStringList(raw) : [];
    }

    function fwdFromThread() {
      const raw = document.getElementById("fwdSourceThread").value.trim();
      const list = raw ? parseThreadStringList(raw) : [];
      if (list.length) return list[0];
      const to = fwdToList();              // blank From = first To GC
      return to.length ? to[0] : "";
    }

    function fwdTargets() {
      const to = fwdToList();
      if (to.length) return to;
      const from = fwdFromThread();        // blank To = same GC as From
      return from ? [from] : [];
    }

    function fwdUseSelected(which) {
      const tids = getSelectedThreadStrings();
      if (!tids.length) return showToast("Select or enter GC thread IDs first", true);
      if (which === "from") {
        document.getElementById("fwdSourceThread").value = tids[0];
        showToast("From GC set");
      } else {
        document.getElementById("fwdThreadIds").value = tids.join(", ");
        showToast(`To GC(s): ${tids.length}`);
      }
    }

    async function loadForwardMessages() {
      const status = document.getElementById("fwdMsgStatus");
      try {
        const fromTid = fwdFromThread();
        if (!fromTid) return showToast("Enter the From GC thread ID first", true);
        const parsed = parseSelectedLogin(document.getElementById("fwdLoginSelect").value);
        const params = new URLSearchParams({ thread_id: fromTid, limit: "30" });
        if (parsed.ws_uid) params.set("ws_uid", parsed.ws_uid);
        if (parsed.username) params.set("username", parsed.username);
        const sidOverride = (document.getElementById("globalSessionId")?.value || "").trim();
        if (!parsed.ws_uid && !parsed.username && sidOverride) params.set("session_id", sidOverride);
        status.textContent = "Loading...";
        const { data } = await api(`/api/forward/messages?${params.toString()}`, "GET", null, 60000);
        fwdLoadedMessages = data.messages || [];
        fwdLoadedThread = data.thread_id || fromTid;
        fwdSelected = null;
        renderForwardMessages();
        status.textContent = `${fwdLoadedMessages.length} message(s) loaded`;
      } catch (e) {
        status.textContent = "";
        showToast(e.message, true);
      }
    }

    function renderForwardMessages() {
      const box = document.getElementById("fwdMessagesBox");
      if (!fwdLoadedMessages.length) { box.innerHTML = `<div class="muted">No messages found.</div>`; return; }
      box.innerHTML = fwdLoadedMessages.map((m, i) => {
        const who = m.is_me ? "You" : `ID ${escapeHtml(m.sender || "?")}`;
        const short = (m.text || "").length > 160 ? m.text.slice(0, 160) + "…" : (m.text || "");
        const body = m.text ? escapeHtml(short) : `<span class="muted">[${escapeHtml(m.type || "media")}] can't be forwarded</span>`;
        return `<button type="button" class="pick-btn secondary" ${m.forwardable ? "" : "disabled"} onclick="selectForwardMessage(${i})">
          <span><strong>${who}</strong> · <span class="muted">${escapeHtml(m.time || "")}</span><br/>${body}</span>
        </button>`;
      }).join("");
    }

    function selectForwardMessage(i) {
      const m = fwdLoadedMessages[i];
      if (!m || !m.text) return;
      document.getElementById("fwdText").value = m.text;
      fwdSelected = { text: m.text, from_own: !!m.is_me, thread: fwdLoadedThread };
      showToast("Message selected");
    }

    async function startForward() {
      try {
        const parsed = parseSelectedLogin(document.getElementById("fwdLoginSelect").value);
        const thread_ids = fwdTargets();
        const text = document.getElementById("fwdText").value.trim();
        if (!thread_ids.length) return showToast("Enter the From GC and/or at least 1 To GC", true);
        if (!text) return showToast("Select a message (or type the text) to forward", true);
        const mode = document.getElementById("fwdMode").value;
        if (mode === "forward") {
          if (!fwdSelected) return showToast("Forward mode: click a message in the loaded list first (or switch to Copy)", true);
          if (fwdSelected.thread !== fwdFromThread()) return showToast("The From GC changed. Click Load Messages and pick the message again", true);
          if (fwdSelected.text !== text) return showToast("You edited the text. A forward sends the original, so reselect the message or switch to Copy", true);
        }
        const intervalRaw = document.getElementById("fwdInterval").value.trim();
        const countRaw = document.getElementById("fwdCount").value.trim();
        const { data } = await api("/api/forward/start", "POST", {
          username: parsed.username,
          ws_uid: parsed.ws_uid,
          thread_ids,
          text,
          speed_mode: document.getElementById("fwdSpeed").value,
          interval_sec: intervalRaw ? Number(intervalRaw) : null,
          max_count: countRaw ? parseInt(countRaw, 10) : null,
          mode,
          use_nc: document.getElementById("fwdNcMode").value === "true",
          nc_text: document.getElementById("fwdNcText").value.trim(),
          target_name: document.getElementById("fwdTargetName").value.trim() || document.getElementById("targetInput").value.trim(),
          source_thread_id: mode === "forward" ? fwdSelected.thread : null,
          from_own: mode === "forward" ? fwdSelected.from_own : false,
        });
        showToast(`Started ${mode} ${data.job_id} (${data.use_nc ? "with NC" : "without NC"})`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function fwdAdjust(jobId, delta, speed, interval) {
      try {
        const { data } = await api(`/api/forward/${encodeURIComponent(jobId)}/adjust`, "POST", {
          delta: delta ?? null,
          speed_mode: speed ?? null,
          interval_sec: interval ?? null,
        });
        showToast(data.interval_sec ? `Delay ${data.interval_sec}s` : `Speed ${data.speed_mode}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stopForward(jobId) {
      try {
        await api(`/api/forward/${encodeURIComponent(jobId)}/stop`, "POST");
        showToast(`Stopped forward ${jobId}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function startMultiGc() {
      try {
        const parsed = parseSelectedLogin(document.getElementById("mgcLoginSelect").value);
        const customRaw = document.getElementById("mgcThreadIdsInput").value.trim();
        const thread_ids = customRaw ? parseThreadStringList(customRaw) : getSelectedThreadStrings();
        const target_name = document.getElementById("mgcTargetInput").value.trim() || document.getElementById("targetInput").value.trim();
        const custom_text = document.getElementById("mgcCustomText").value.trim();
        const nc_text = document.getElementById("mgcNcText").value.trim();
        const speed_mode = document.getElementById("mgcSpeedMode").value;
        const use_nc = document.getElementById("mgcNcMode").value === "true";

        const { data } = await api("/api/multi-gc/start", "POST", {
          username: parsed.username,
          ws_uid: parsed.ws_uid,
          thread_ids,
          target_name,
          custom_text,
          nc_text,
          speed_mode,
          use_nc,
        });
        showToast(`Started Multi-GC ${data.job_id} (${data.speed_mode}, ${data.use_nc ? "with NC" : "without NC"})`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stopMultiGc(jobId) {
      try {
        await api(`/api/multi-gc/${encodeURIComponent(jobId)}/stop`, "POST");
        showToast(`Stopped Multi-GC ${jobId}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function addUserToSelectedGroups() {
      try {
        const username = document.getElementById("addMemberAccount").value;
        const member_input = document.getElementById("addMemberInput").value.trim();
        const customRaw = document.getElementById("addMemberThreadIds").value.trim();
        const thread_ids = customRaw ? parseThreadStringList(customRaw) : getSelectedThreadStrings();
        const rawCd = parseFloat(document.getElementById("addMemberCooldown").value);
        const cooldown_sec = Number.isFinite(rawCd) ? Math.max(20, rawCd) : 25;
        document.getElementById("addMemberCooldown").value = cooldown_sec;

        if (!member_input) return showToast("Enter a user ID or @username to add", true);
        if (!thread_ids.length) return showToast("Select or enter at least 1 valid group ID first", true);

        const outBox = document.getElementById("addMemberResult");
        outBox.innerHTML = `<div class="muted">Adding ${escapeHtml(member_input)} to ${thread_ids.length} group(s) with >=${cooldown_sec}s safety cooldown...</div>`;

        const { data } = await api("/api/groups/add-user", "POST", {
          username,
          thread_ids,
          member_input,
          cooldown_sec,
        });

        const rows = Array.isArray(data.results) ? data.results : [];
        outBox.innerHTML = rows.map(r => {
          const ok = r.status === "added";
          return `<div class="link-row">
            <div><strong>${escapeHtml(r.target_label || member_input)}</strong> → Thread <span class="tid-mono">${escapeHtml(r.thread_id)}</span>
              <span class="badge ${ok ? "on" : "off"}">${escapeHtml((r.status || "").toUpperCase())}</span>
            </div>
          </div>`;
        }).join("");

        showToast(`Added to ${data.added_count}/${data.total_threads} group(s) (cooldown ${data.safety_cooldown_sec}s)`);
      } catch (e) { showToast(e.message, true); }
    }

    async function addWsSession() {
      try {
        const extraTids = parseThreadStringList(document.getElementById("wsThreadIds").value);
        const sid = getSelectedSessionId("ws");
        const payload = {
          session_name: formatAccountDropdownLabel(sid),
          session_id: sid,
          gc_name_text: document.getElementById("wsGcName").value.trim(),
          msg_text: document.getElementById("wsMsgText").value.trim(),
          thread_id: document.getElementById("wsThreadId").value.trim(),
          thread_ids: extraTids.length ? extraTids : null,
          socket_pool: parseInt(document.getElementById("wsSocketPool").value, 10) || 1,
          delay_min: parseFloat(document.getElementById("wsDelayMin").value) || 0.1,
          delay_max: parseFloat(document.getElementById("wsDelayMax").value) || 0.2,
          rename_min: parseFloat(document.getElementById("wsRenameMin").value) || 5.0,
          rename_max: parseFloat(document.getElementById("wsRenameMax").value) || 15.0,
          auto_start: true,
        };
        const { data } = await api("/api/ws/sessions", "POST", payload);
        if (document.getElementById("wsSessionIdCustom")) document.getElementById("wsSessionIdCustom").value = "";
        if (data.started) {
          showToast(`WS session "${payload.session_name}" starting`);
        } else {
          showToast(`Saved as stopped: ${data.error || "check socket/session"}`, true);
        }
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function wsSetSockets(uid) {
      try {
        const el = document.getElementById(`wsLiveSock_${uid}`);
        const rawVal = parseInt(el ? el.value : "1", 10) || 1;
        const socket_pool = Math.max(1, Math.min(10, rawVal));
        const { data } = await api(`/api/ws/sessions/${encodeURIComponent(uid)}/sockets`, "POST", { socket_pool });
        showToast(`${uid}: sockets set to ${data.socket_pool}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function wsAction(uid, action) {
      try {
        await api(`/api/ws/sessions/${encodeURIComponent(uid)}/${action}`, "POST");
        showToast(`WS ${action} -> ${uid}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function wsAdjust(uid, msgDelta, renameDelta) {
      try {
        await api(`/api/ws/sessions/${encodeURIComponent(uid)}/adjust`, "POST", {
          msg_delta: msgDelta || null,
          rename_delta: renameDelta || null,
        });
        showToast("WS delays updated");
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function wsDelete(uid) {
      try {
        await api(`/api/ws/sessions/${encodeURIComponent(uid)}`, "DELETE");
        showToast(`Deleted WS session ${uid}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    function fileToBase64(file) {
      return new Promise((resolve, reject) => {
        const reader = new FileReader();
        reader.onload = () => resolve(String(reader.result).split(",")[1] || "");
        reader.onerror = reject;
        reader.readAsDataURL(file);
      });
    }

    async function addStickerSession() {
      try {
        const fileInput = document.getElementById("stickerImageFile");
        const file = fileInput.files && fileInput.files[0];
        if (!file) {
          showToast("Choose an image first.", true);
          return;
        }
        const image_base64 = await fileToBase64(file);
        const sid = getSelectedSessionId("sticker");
        const payload = {
          session_name: formatAccountDropdownLabel(sid),
          session_id: sid,
          thread_id: document.getElementById("stickerThreadId").value.trim(),
          image_base64,
          socket_pool: parseInt(document.getElementById("stickerSocketPool").value, 10) || 1,
          delay_min: parseFloat(document.getElementById("stickerDelayMin").value) || 2.0,
          delay_max: parseFloat(document.getElementById("stickerDelayMax").value) || 4.0,
          auto_start: true,
        };
        const { data } = await api("/api/sticker/sessions", "POST", payload);
        if (document.getElementById("stickerSessionIdCustom")) document.getElementById("stickerSessionIdCustom").value = "";
        fileInput.value = "";
        if (data.started) {
          showToast(`Sticker session "${payload.session_name}" starting`);
        } else {
          showToast(`Saved as stopped: ${data.error || "check socket/session"}`, true);
        }
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stickerSetSockets(uid) {
      try {
        const el = document.getElementById(`stickerLiveSock_${uid}`);
        const rawVal = parseInt(el ? el.value : "1", 10) || 1;
        const socket_pool = Math.max(1, Math.min(10, rawVal));
        const { data } = await api(`/api/sticker/sessions/${encodeURIComponent(uid)}/sockets`, "POST", { socket_pool });
        showToast(`${uid}: sockets set to ${data.socket_pool}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stickerAction(uid, action) {
      try {
        await api(`/api/sticker/sessions/${encodeURIComponent(uid)}/${action}`, "POST");
        showToast(`Sticker ${action} -> ${uid}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stickerAdjust(uid, msgDelta) {
      try {
        await api(`/api/sticker/sessions/${encodeURIComponent(uid)}/adjust`, "POST", {
          msg_delta: msgDelta || null,
        });
        showToast("Sticker delay updated");
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stickerDelete(uid) {
      try {
        await api(`/api/sticker/sessions/${encodeURIComponent(uid)}`, "DELETE");
        showToast(`Deleted sticker session ${uid}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function addNcSession() {
      try {
        const sid = getSelectedSessionId("nc");
        const payload = {
          session_name: formatAccountDropdownLabel(sid),
          session_id: sid,
          gc_name_text: document.getElementById("ncGcNameText").value.trim(),
          nickname_text: document.getElementById("ncNicknameText").value.trim(),
          rename_target: document.getElementById("ncRenameTarget").value,
          thread_id: document.getElementById("ncThreadId").value.trim(),
          socket_pool: parseInt(document.getElementById("ncSocketPool").value, 10) || 1,
          rename_min: parseFloat(document.getElementById("ncRenameMin").value) || 5.0,
          rename_max: parseFloat(document.getElementById("ncRenameMax").value) || 15.0,
          auto_start: true,
        };
        const { data } = await api("/api/nc/sessions", "POST", payload);
        if (document.getElementById("ncSessionIdCustom")) document.getElementById("ncSessionIdCustom").value = "";
        if (data.started) {
          showToast(`NC session "${payload.session_name}" starting`);
        } else {
          showToast(`Saved as stopped: ${data.error || "check socket/session"}`, true);
        }
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function ncSetSockets(uid) {
      try {
        const el = document.getElementById(`ncLiveSock_${uid}`);
        const rawVal = parseInt(el ? el.value : "1", 10) || 1;
        const socket_pool = Math.max(1, Math.min(10, rawVal));
        const { data } = await api(`/api/nc/sessions/${encodeURIComponent(uid)}/sockets`, "POST", { socket_pool });
        showToast(`${uid}: sockets set to ${data.socket_pool}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function ncAction(uid, action) {
      try {
        await api(`/api/nc/sessions/${encodeURIComponent(uid)}/${action}`, "POST");
        showToast(`NC ${action} -> ${uid}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function ncAdjust(uid, renameDelta) {
      try {
        await api(`/api/nc/sessions/${encodeURIComponent(uid)}/adjust`, "POST", {
          rename_delta: renameDelta || null,
        });
        showToast("NC rename delay updated");
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function ncDelete(uid) {
      try {
        await api(`/api/nc/sessions/${encodeURIComponent(uid)}`, "DELETE");
        showToast(`Deleted NC session ${uid}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function loginSession() {
      try {
        const sid = document.getElementById("sidInput").value.trim();
        const { data } = await api("/api/login/session", "POST", { session_id: sid });
        document.getElementById("sidInput").value = "";
        showToast(`Logged in as @${data.username}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function globalLoginAndSync() {
      const statusEl = document.getElementById("globalLoginStatus");
      const sid = document.getElementById("globalSessionId").value.trim();
      if (!sid) {
        showToast("Paste a session ID first", true);
        return;
      }
      statusEl.textContent = "Logging in...";
      try {
        const { data } = await api("/api/login/session", "POST", { session_id: sid });

        // Fill every section's own session-id field / dropdown with the same value.
        for (const id of ["sidInput", "inviteSessionId"]) {
          const el = document.getElementById(id);
          if (el) el.value = sid;
        }
        localStorage.setItem(SID_KEY, sid);
        const acctLabel = data.username ? `@${data.username}` : "";
        getKnownSessionIds([sid]);
        refreshSessionIdDropdowns([sid], acctLabel ? { [sid]: acctLabel } : {});

        statusEl.textContent = `Logged in as @${data.username}. Syncing account selectors...`;
        await refreshState();

        // Select this account everywhere and let the existing sync propagate it.
        const val = `ig:${data.username}`;
        const taskSel = document.getElementById("taskAccount");
        if (taskSel && Array.from(taskSel.options).some(o => o.value === val)) {
          taskSel.value = val;
          syncAccountSelectors(val);
        }

        statusEl.textContent = `Logged in as @${data.username}. Fetching chats...`;
        await fetchThreads(false);

        statusEl.textContent = `@${data.username} is now active everywhere · ${loadedThreads.length} chats fetched.`;
        showToast(`Global login complete: @${data.username}`);
        refreshState();
      } catch (e) {
        statusEl.textContent = "";
        showToast(e.message, true);
      }
    }

    async function loginPassword() {
      try {
        const username = document.getElementById("igUser").value.trim();
        const password = document.getElementById("igPass").value;
        const two_factor_code = document.getElementById("ig2fa").value.trim() || null;
        const { status, data } = await api("/api/login/password", "POST", { username, password, two_factor_code });
        if (status === 202 && data.two_factor_required) {
          document.getElementById("tfaBox").style.display = "block";
          showToast("2FA code required—enter it and click again", true);
          return;
        }
        document.getElementById("igPass").value = "";
        document.getElementById("ig2fa").value = "";
        document.getElementById("tfaBox").style.display = "none";
        showToast(`Logged in as @${data.username}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function deleteAccount(u) {
      try {
        await api(`/api/accounts/${encodeURIComponent(u)}`, "DELETE");
        showToast(`Removed @${u}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function startTask() {
      try {
        const parsed = parseSelectedLogin(document.getElementById("taskAccount").value);
        const target_name = document.getElementById("targetInput").value.trim();
        const speed_mode = document.getElementById("speedMode").value;
        const use_nc = document.getElementById("ncMode").value === "true";
        const thread_ids = getSelectedThreadStrings();
        const { data } = await api("/api/tasks/start", "POST", {
          username: parsed.username,
          ws_uid: parsed.ws_uid,
          thread_ids,
          target_name,
          speed_mode,
          use_nc,
        });
        showToast(`Started task ${data.task_id} (${data.speed_mode}, ${data.use_nc ? "with NC" : "no NC"})`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function startGroupCreator() {
      try {
        const username = document.getElementById("gcCreatorAccount").value;
        const count = parseInt(document.getElementById("gcCreateCount").value, 10) || 1;
        const target_name = document.getElementById("gcCreateTarget").value.trim() || document.getElementById("targetInput").value.trim();
        const title_template = document.getElementById("gcCreateTitle").value.trim() || null;
        const usernames = document.getElementById("gcCreateUsernames").value
          .split(",").map(s => s.trim().replace(/^@+/, "")).filter(Boolean);
        const min_cooldown = parseFloat(document.getElementById("gcMinCd").value) || 25;
        const max_cooldown = parseFloat(document.getElementById("gcMaxCd").value) || 45;
        const send_ping = document.getElementById("gcSendPing").value === "true";

        const { data } = await api("/api/groups/create", "POST", {
          username, count, title_template, target_name, usernames, min_cooldown, max_cooldown, send_ping
        });
        showToast(`Started group creator ${data.job_id} (${data.count} groups)`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stopGroupCreator(jobId) {
      try {
        await api(`/api/groups/create/${encodeURIComponent(jobId)}/stop`, "POST");
        showToast(`Stopped creator ${jobId}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    function useCreatedIdsForTask() {
      if (!latestCreatedIds.length) return showToast("No created group IDs yet", true);
      document.getElementById("threadIdsInput").value = latestCreatedIds.join(", ");
      renderThreadPicker();
      showToast(`Loaded ${latestCreatedIds.length} created group IDs`);
    }

    async function extractInviteLinks(fetchAllGcs = false) {
      const timeoutMs = fetchAllGcs ? 120000 : 60000;
      try {
        const parsed = parseSelectedLogin(document.getElementById("inviteAccount").value);
        const session_id = (document.getElementById("inviteSessionId").value || "").trim() || null;
        const customRaw = document.getElementById("inviteThreadIds").value.trim();
        const thread_ids = customRaw ? parseThreadStringList(customRaw) : getSelectedThreadStrings();

        if (!fetchAllGcs && !thread_ids.length) {
          return showToast("Select or enter at least 1 valid group ID first (or click Fetch All GCs & Extract)", true);
        }

        const resBox = document.getElementById("inviteLinksResult");
        resBox.innerHTML = fetchAllGcs
          ? `<div class="muted">Scanning inbox for all GCs & extracting invite links...</div>`
          : `<div class="muted">Extracting links for ${thread_ids.length} thread(s)...</div>`;

        const dynamicTimeout = fetchAllGcs ? 120000 : Math.max(60000, thread_ids.length * 15000);
        const { data } = await api(
          "/api/groups/invite-links",
          "POST",
          {
            username: parsed.username,
            ws_uid: parsed.ws_uid,
            session_id,
            thread_ids,
            fetch_all_gcs: Boolean(fetchAllGcs),
          },
          dynamicTimeout
        );
        latestExtractedLinks = Array.isArray(data.results) ? data.results : [];

        if (!latestExtractedLinks.length) {
          resBox.innerHTML = `<div class="muted">No group chats found.</div>`;
          return showToast("No group chats found", true);
        }

        resBox.innerHTML = latestExtractedLinks.map(r => {
          if (r.invite_link) {
            return `<div class="link-row">
              <div><strong>${escapeHtml(r.title)}</strong> <span class="tid-mono">(${escapeHtml(r.thread_id)})</span></div>
              <div class="tid-mono" style="margin-top:4px; color:#6ee7b7;">${escapeHtml(r.invite_link)}</div>
            </div>`;
          }
          return `<div class="link-row">
            <div><strong>${escapeHtml(r.title)}</strong> <span class="tid-mono">(${escapeHtml(r.thread_id)})</span></div>
            <div class="muted" style="margin-top:3px;">${escapeHtml(r.status || "No link returned")}</div>
          </div>`;
        }).join("");

        const okCount = latestExtractedLinks.filter(x => x.invite_link).length;
        showToast(`Extracted ${okCount}/${latestExtractedLinks.length} invite links`);
      } catch (e) {
        const msg = (e && e.name === "AbortError")
          ? `Request timed out after ${Math.round(timeoutMs / 1000)}s while extracting invite links`
          : (e && e.message ? e.message : "Failed to extract invite links");
        document.getElementById("inviteLinksResult").innerHTML = `<div class="muted" style="color:#fca5a5;">${escapeHtml(msg)}</div>`;
        showToast(msg, true);
      }
    }

    async function copyExtractedLinks() {
      const links = latestExtractedLinks.map(x => x.invite_link).filter(Boolean);
      if (!links.length) return showToast("No extracted invite links to copy", true);
      try {
        await navigator.clipboard.writeText(links.join("\\n"));
        showToast(`Copied ${links.length} invite link(s)`);
      } catch (_) {
        showToast("Clipboard blocked—copy directly from the list above", true);
      }
    }

    async function stopTask(id) {
      try {
        await api(`/api/tasks/${encodeURIComponent(id)}/stop`, "POST");
        showToast(`Stopped ${id}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function removeTask(id) {
      try {
        await api(`/api/tasks/${encodeURIComponent(id)}`, "DELETE");
        showToast(`Removed ${id}`);
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function stopAll() {
      try {
        await api("/api/tasks/stop-all", "POST");
        showToast("Stopped all tasks, Multi-GC jobs, creators & WS sessions");
        refreshState();
      } catch (e) { showToast(e.message, true); }
    }

    async function saveTemplate() {
      try {
        const template = document.getElementById("templateLineInput").value;
        const group_title_template = document.getElementById("groupTitleInput").value;
        const { data } = await api("/api/template", "POST", { template, group_title_template });
        document.getElementById("templateLineInput").value = data.template || template;
        document.getElementById("groupTitleInput").value = data.group_title_template || "{TARGET} <⚡️>";
        showToast("Templates saved");
      } catch (e) { showToast(e.message, true); }
    }

    async function resetTemplate() {
      try {
        const { data } = await api("/api/template/reset", "POST");
        document.getElementById("templateLineInput").value = data.template || "";
        document.getElementById("groupTitleInput").value = data.group_title_template || "{TARGET} <⚡️>";
        showToast("Templates reset to defaults");
      } catch (e) { showToast(e.message, true); }
    }

    document.getElementById("threadIdsInput").addEventListener("input", renderThreadPicker);
    refreshState();
    setInterval(refreshState, 4000);
  </script>
</body>
</html>
"""


@app.get("/", response_class=HTMLResponse)
def index(request: Request):
    return HTMLResponse(content=HTML_PAGE)


@app.get("/health")
async def health_check():
    return {"ok": True, "status": "live", "uptime": str(datetime.now() - BOT_START_TIME).split(".")[0]}


if __name__ == "__main__":
    backlog = 2048
    limit_concurrency = 256
    append_panel_log("SYS", f"Web panel listening on 0.0.0.0:{PORT} (DATA_DIR={DATA_DIR}, SOCKET_POOL={WS_SOCKET_POOL}, WS_RECYCLE={WS_WORKER_RECYCLE_SEC}s)")
    uvicorn.run(
        app,
        host="0.0.0.0",
        port=PORT,
        log_level="warning",
        backlog=backlog,
        limit_concurrency=limit_concurrency,
        timeout_keep_alive=15,
    )
