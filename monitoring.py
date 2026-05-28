#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Barber appointment monitor — Gentlemen by Garage (kolayrandevu.com)

Drives a real headless Chrome (Playwright) to defeat the site's bot
detection, walks every OPEN day in the next ~month, and tells you when a
bookable time slot appears.

WHY A REAL BROWSER: plain `requests` gets blocked by the site's bot
detection, and the slot list is filled in by JavaScript. Playwright renders
the page like Chrome, so both problems go away.

------------------------------------------------------------------------
SETUP (once)
    pip install playwright
    playwright install chromium
    # optional desktop popups:  pip install plyer

RUN
    python barber_monitor.py              # loop forever, check every 5 min
    python barber_monitor.py --once       # single check (cron / GitHub Actions)
    python barber_monitor.py --debug      # save screenshot + slot HTML to ./debug
    python barber_monitor.py --headful    # show the browser window (debugging)
    python barber_monitor.py --test-notify# fire a test notification and exit

TELEGRAM (recommended, ~2 min — reaches your phone for free)
    1. In Telegram, message @BotFather -> /newbot -> follow prompts -> copy the TOKEN.
    2. Message your new bot once (say "hi") so it's allowed to message you.
    3. Open: https://api.telegram.org/bot<TOKEN>/getUpdates  -> find "chat":{"id":...}.
    4. Export the two values before running:
         export TELEGRAM_BOT_TOKEN="123456:ABC..."
         export TELEGRAM_CHAT_ID="987654321"
    (No Telegram env vars set? The script still prints + tries a desktop popup.)
------------------------------------------------------------------------
"""

import argparse
import datetime as dt
import json
import os
import re
import sys
import time
import urllib.parse
import urllib.request
from pathlib import Path

from playwright.sync_api import sync_playwright

# Use the OS certificate store (macOS keychain) for TLS verification. This
# fixes "CERTIFICATE_VERIFY_FAILED" on macOS and picks up a corporate root CA
# if you're behind a TLS-inspecting network. Harmless if not installed.
try:
    import truststore
    truststore.inject_into_ssl()
except Exception:  # noqa: BLE001
    pass

# ----------------------------- CONFIG ---------------------------------------
BOOKING_URL = (
    "https://www.kolayrandevu.com/randevu3.php"
    "?hizmetler%5B%5D=530333-2&kampanya=&kampanya_musteri="
    "&referans=&sube=186364&website=1"
)

CHECK_INTERVAL_MIN = 15     # how often to check, in minutes (loop mode)
DAYS_AHEAD = 31             # only care about openings within ~1 month
STAFF_NAME = "Batuhan Sincer"  # barber to pick on step 2. "" = any ("Fark Etmez")
# Weekdays the barber doesn't work — skipped entirely to save time.
# Mon=0 Tue=1 Wed=2 Thu=3 Fri=4 Sat=5 Sun=6
SKIP_WEEKDAYS = {1, 3, 6}      # Salı (Tue) and Perşembe (Thu)
PAGE_SETTLE_MS = 2500       # wait after navigation for JS to render
SLOT_SETTLE_MS = 1800       # wait after clicking a date for slots AJAX
NAV_TIMEOUT_MS = 60000

STATE_FILE = Path("seen_slots.json")   # remembers what we already alerted on
DEBUG_DIR = Path("debug")

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
)

# ----------------------------- PATTERNS -------------------------------------
# Turkish month abbreviations -> month number
MONTHS = {
    "oca": 1, "şub": 2, "sub": 2, "mar": 3, "nis": 4, "may": 5, "haz": 6,
    "tem": 7, "ağu": 8, "agu": 8, "eyl": 9, "eki": 10, "kas": 11, "ara": 12,
}
# Matches a date label like "29 May. Cum (Yarın)"
DATE_RE = re.compile(
    r"\b(\d{1,2})\s+(Oca|Şub|Sub|Mar|Nis|May|Haz|Tem|Ağu|Agu|Eyl|Eki|Kas|Ara)\b",
    re.IGNORECASE,
)
# "...uygun saat kalmamıştır" / "Lütfen farklı bir gün seçiniz"  => day is full
NO_SLOT_RE = re.compile(r"(uygun saat kalmam|farkl[ıi] bir g[üu]n)", re.IGNORECASE)
# A bare time like "14:00"
TIME_RE = re.compile(r"^([01]?\d|2[0-3]):[0-5]\d$")
# An OPEN slot renders GREEN; booked slots render pink/red. We detect the
# green by reading each time-button's *computed* background colour, which is
# robust to whatever CSS class names the site uses.
TIME_BUTTON_JS = r"""
() => {
  const re = /^([01]?\d|2[0-3]):[0-5]\d$/;
  const bgOf = (el) => {
    let n = el;
    for (let i = 0; i < 4 && n; i++) {
      const c = getComputedStyle(n).backgroundColor;
      if (c && c !== 'rgba(0, 0, 0, 0)' && c !== 'transparent') return c;
      n = n.parentElement;
    }
    return '';
  };
  const out = [];
  document.querySelectorAll('button,a,li,div,span').forEach(el => {
    const t = (el.innerText || '').trim();
    if (re.test(t)) out.push({ text: t, bg: bgOf(el) });
  });
  return out;
}
"""


def parse_rgb(s):
    m = re.search(r"rgba?\(([^)]+)\)", s or "")
    if not m:
        return None
    try:
        parts = [float(p) for p in m.group(1).split(",")[:3]]
        return tuple(parts) if len(parts) == 3 else None
    except Exception:  # noqa: BLE001
        return None


def is_greenish(rgb):
    """True for the green 'available' button; False for pink/red/grey."""
    if not rgb:
        return False
    r, g, b = rgb
    return g > 90 and g >= r and g >= b and (g - max(r, b)) > 25


# Turkish weekday abbreviations -> Python weekday number (Mon=0 .. Sun=6).
# Fallback used only when a date label can't be parsed into a real date.
WEEKDAY_ABBR = {
    0: ("Pzt", "Pts"), 1: ("Sal",), 2: ("Çar", "Car"), 3: ("Per",),
    4: ("Cum",), 5: ("Cts", "Cmt"), 6: ("Pzr",),
}


def skip_weekday(label, date) -> bool:
    """True if this day falls on a day the barber doesn't work."""
    if date is not None:
        return date.weekday() in SKIP_WEEKDAYS
    for wd in SKIP_WEEKDAYS:                       # label fallback
        for abbr in WEEKDAY_ABBR.get(wd, ()):
            if re.search(rf"\b{abbr}\b", label, re.IGNORECASE):
                return True
    return False


# ----------------------------- NOTIFY ---------------------------------------
def notify(title: str, message: str) -> None:
    """Send via Telegram if configured; always print; try a desktop popup."""
    line = f"\n{'=' * 60}\n  {title}\n{'-' * 60}\n{message}\n{'=' * 60}"
    print(line, flush=True)

    token = os.getenv("TELEGRAM_BOT_TOKEN")
    chat_id = os.getenv("TELEGRAM_CHAT_ID")
    if token and chat_id:
        try:
            data = urllib.parse.urlencode({
                "chat_id": chat_id,
                "text": f"*{title}*\n{message}",
                "parse_mode": "Markdown",
                "disable_web_page_preview": "true",
            }).encode()
            req = urllib.request.Request(
                f"https://api.telegram.org/bot{token}/sendMessage", data=data
            )
            urllib.request.urlopen(req, timeout=15).read()
        except Exception as e:  # noqa: BLE001
            print(f"[warn] Telegram send failed: {e}", flush=True)

    try:  # optional desktop popup
        from plyer import notification as _n  # type: ignore
        _n.notify(title=title, message=message[:240], timeout=15)
    except Exception:  # noqa: BLE001
        pass


# ----------------------------- STATE ----------------------------------------
def load_state() -> set:
    try:
        return set(json.loads(STATE_FILE.read_text(encoding="utf-8")))
    except Exception:  # noqa: BLE001
        return set()


def save_state(slots: set) -> None:
    try:
        STATE_FILE.write_text(json.dumps(sorted(slots)), encoding="utf-8")
    except Exception as e:  # noqa: BLE001
        print(f"[warn] could not save state: {e}", flush=True)


# ----------------------------- DATE PARSING ---------------------------------
def parse_date(label: str):
    """'29 May. Cum (Yarın)' -> datetime.date, or None if unparseable."""
    m = DATE_RE.search(label)
    if not m:
        return None
    day = int(m.group(1))
    mon = MONTHS.get(m.group(2).lower())
    if not mon:
        return None
    today = dt.date.today()
    for year in (today.year, today.year + 1):
        try:
            cand = dt.date(year, mon, day)
        except ValueError:
            return None
        if cand >= today - dt.timedelta(days=1):
            return cand
    return None


# ----------------------------- SCRAPE ---------------------------------------
def dismiss_banners(page) -> None:
    """Best-effort: click away cookie / KVKK consent buttons."""
    for txt in ("Kabul", "Onayla", "Tamam", "Accept", "Anladım", "Kapat"):
        try:
            loc = page.get_by_role("button", name=re.compile(txt, re.I))
            if loc.count():
                loc.first.click(timeout=1500)
                page.wait_for_timeout(300)
        except Exception:  # noqa: BLE001
            pass


def wait_through_challenge(page, debug=False, timeout_ms=30000) -> bool:
    """Some networks (e.g. datacenter IPs) get served a Cloudflare
    'Bir dakika lutfen' / 'Just a moment' interstitial. Wait for it to resolve
    into the real booking page. Returns True if the page became ready."""
    deadline = time.time() + timeout_ms / 1000.0
    while time.time() < deadline:
        title = (page.title() or "").lower()
        try:
            body = page.inner_text("body")[:800]
        except Exception:
            body = ""
        blocked = ("dakika" in title or "just a moment" in title
                   or "checking your browser" in body.lower())
        ready = (page.query_selector("select") is not None
                 or "Personel" in body or "Tarih" in body
                 or DATE_RE.search(body) is not None)
        if ready and not blocked:
            if debug:
                print("[debug] challenge cleared / page ready", flush=True)
            return True
        page.wait_for_timeout(2000)
    if debug:
        print(f"[debug] still blocked after wait (title={page.title()!r})",
              flush=True)
    return False


def advance_to_calendar(page, debug=False) -> None:
    """Step 2: pick the barber from the dropdown and click 'Tarih/Saat Seç'
    so the date/time view loads. The booking URL opens on this step."""
    # --- pick the staff member, if a specific one is configured ---
    if STAFF_NAME:
        picked = False
        for sel in page.query_selector_all("select"):          # native <select>
            try:
                sel.select_option(label=STAFF_NAME)
                picked = True
                break
            except Exception:  # noqa: BLE001
                try:  # partial match on the option text
                    for o in sel.query_selector_all("option"):
                        if STAFF_NAME.lower() in (o.inner_text() or "").lower():
                            sel.select_option(value=o.get_attribute("value"))
                            picked = True
                            break
                except Exception:  # noqa: BLE001
                    pass
            if picked:
                break
        if not picked:  # custom (non-<select>) dropdown
            try:
                page.get_by_text("Fark Etmez", exact=False).first.click(timeout=3000)
                page.wait_for_timeout(300)
                page.get_by_text(STAFF_NAME, exact=False).first.click(timeout=3000)
                picked = True
            except Exception:  # noqa: BLE001
                pass
        if debug:
            print(f"[debug] staff '{STAFF_NAME}' selected: {picked}", flush=True)
        page.wait_for_timeout(400)

    # --- click the proceed button ('Tarih/Saat Seç') ---
    clicked = False
    for txt in ("Tarih/Saat Seç", "Tarih/Saat", "Saat Seç", "Devam", "İleri"):
        try:
            loc = page.get_by_role("button", name=re.compile(txt, re.I))
            if not loc.count():
                loc = page.get_by_text(txt, exact=False)
            if loc.count():
                loc.first.click(timeout=3000)
                clicked = True
                break
        except Exception:  # noqa: BLE001
            continue
    if debug:
        print(f"[debug] 'Tarih/Saat Seç' clicked: {clicked}", flush=True)

    # --- wait for the date strip to render ---
    page.wait_for_timeout(PAGE_SETTLE_MS)
    try:
        page.wait_for_function(
            "() => /\\b\\d{1,2}\\s+(Oca|Şub|Mar|Nis|May|Haz|Tem|Ağu|Eyl|Eki|Kas|Ara)/i"
            ".test(document.body.innerText)",
            timeout=8000,
        )
    except Exception:  # noqa: BLE001
        pass


def collect_date_labels(page):
    """Return list of (label, date, is_closed) for date buttons on the page."""
    seen, out = set(), []
    # Try the cheap selector first; fall back to scanning more elements.
    for selector in ("button, a, li, [role=button], [onclick]",
                     "div, span"):
        for el in page.query_selector_all(selector):
            try:
                t = (el.inner_text() or "").strip()
            except Exception:  # noqa: BLE001
                continue
            if not t or len(t) > 40 or "\n" in t:
                continue
            if not DATE_RE.search(t):
                continue
            if t in seen:
                continue
            seen.add(t)
            out.append((t, parse_date(t), "kapal" in t.lower()))
        if out:                # got dates from the cheap selector; stop
            break
    return out


def slots_for_day(page, label: str, debug: bool):
    """Click a date, then return the list of open times (e.g. ['14:00'])."""
    try:
        page.get_by_text(label, exact=True).first.click(timeout=5000)
    except Exception:
        try:  # labels can wrap; fall back to a loose match
            page.get_by_text(label, exact=False).first.click(timeout=5000)
        except Exception:  # noqa: BLE001
            return []
    page.wait_for_timeout(SLOT_SETTLE_MS)

    body_text = page.inner_text("body")

    if debug:
        DEBUG_DIR.mkdir(exist_ok=True)
        stamp = re.sub(r"[^0-9A-Za-z]+", "_", label)[:30]
        try:
            page.screenshot(path=str(DEBUG_DIR / f"{stamp}.png"), full_page=True)
            (DEBUG_DIR / f"{stamp}.html").write_text(page.content(), encoding="utf-8")
        except Exception:  # noqa: BLE001
            pass

    # Decisive signal: if the "no slots, pick another day" message is showing,
    # this day is full.
    if NO_SLOT_RE.search(body_text):
        return []

    # The day has availability -> the OPEN times are the green buttons.
    seen_times, open_times = set(), set()
    try:
        candidates = page.evaluate(TIME_BUTTON_JS)
    except Exception:  # noqa: BLE001
        candidates = []
    for c in candidates:
        t = (c.get("text") or "").strip()
        if not TIME_RE.fullmatch(t):
            continue
        seen_times.add(t)
        if is_greenish(parse_rgb(c.get("bg"))):
            open_times.add(t)
    if debug:
        print(f"  [{label}] all={sorted(seen_times)} "
              f"green/open={sorted(open_times)}", flush=True)
    return sorted(open_times)


def check_once(debug=False, headful=False):
    """One full pass. Returns list of (label, date, [times])."""
    found = []
    today = dt.date.today()
    horizon = today + dt.timedelta(days=DAYS_AHEAD)

    with sync_playwright() as p:
        browser = p.chromium.launch(
            headless=not headful,
            args=["--no-sandbox", "--disable-blink-features=AutomationControlled"],
        )
        ctx = browser.new_context(
            user_agent=USER_AGENT,
            locale="tr-TR",
            timezone_id="Europe/Istanbul",
            viewport={"width": 1366, "height": 900},
        )
        page = ctx.new_page()
        try:
            page.goto(BOOKING_URL, wait_until="domcontentloaded",
                      timeout=NAV_TIMEOUT_MS)
            page.wait_for_timeout(PAGE_SETTLE_MS)
            wait_through_challenge(page, debug=debug)
            dismiss_banners(page)
            advance_to_calendar(page, debug=debug)

            if debug:  # snapshot what the runner actually sees
                DEBUG_DIR.mkdir(exist_ok=True)
                try:
                    page.screenshot(path=str(DEBUG_DIR / "00_landing.png"),
                                    full_page=True)
                    (DEBUG_DIR / "00_landing.html").write_text(
                        page.content(), encoding="utf-8")
                    print(f"[debug] page title: {page.title()!r}", flush=True)
                except Exception as e:
                    print(f"[debug] snapshot failed: {e}", flush=True)

            dates = collect_date_labels(page)
            if not dates:
                print("[warn] No date buttons found. Run with --debug "
                      "to inspect the page (selectors may need a tweak).",
                      flush=True)

            for label, date, is_closed in dates:
                if is_closed:
                    continue
                if skip_weekday(label, date):
                    continue
                if date and date > horizon:
                    continue
                times = slots_for_day(page, label, debug)
                if times:
                    found.append((label, date, times))
        finally:
            browser.close()
    return found


# ----------------------------- ORCHESTRATION --------------------------------
def slot_keys(found):
    keys = set()
    for label, date, times in found:
        diso = date.isoformat() if date else label
        for t in times:
            keys.add(f"{diso} {t}")
    return keys


def format_message(found):
    lines = []
    for label, date, times in found:
        diso = date.isoformat() if date else label
        lines.append(f"• {label}  ({diso}): {', '.join(times)}")
    lines.append("")
    lines.append("Book: https://www.kolayrandevu.com/isletme/gentlemen-by-garage?website=1")
    return "\n".join(lines)


def run_pass(prev: set) -> set:
    """One check + notify-on-new + return the current open set."""
    found = check_once()
    current = slot_keys(found)
    new = current - prev
    if new:
        # Only report days that contain a newly-appeared slot.
        new_days = {k.rsplit(" ", 1)[0] for k in new}
        report = [(l, d, ts) for (l, d, ts) in found
                  if (d.isoformat() if d else l) in new_days]
        notify("💈 Barber slot available!", format_message(report))
    else:
        ts = dt.datetime.now().strftime("%H:%M")
        print(f"[{ts}] no new openings ({len(current)} slot(s) currently open)",
              flush=True)
    return current


def main():
    ap = argparse.ArgumentParser(description="Barber appointment monitor")
    ap.add_argument("--once", action="store_true", help="single check, then exit")
    ap.add_argument("--debug", action="store_true",
                    help="save screenshots + HTML of slot pages to ./debug")
    ap.add_argument("--headful", action="store_true", help="show the browser")
    ap.add_argument("--test-notify", action="store_true",
                    help="send a test notification and exit")
    args = ap.parse_args()

    if args.test_notify:
        notify("💈 Test notification",
               "If you see this on your phone/desktop, notifications work. ✅")
        return

    if args.debug:
        # one verbose pass, no state changes
        found = check_once(debug=True, headful=args.headful)
        if found:
            notify("💈 Barber slot available!", format_message(found))
        else:
            print("Debug pass complete. No open slots found. "
                  "Check ./debug/*.html to verify the detector.", flush=True)
        return

    if args.once:
        prev = load_state()
        save_state(run_pass(prev))
        return

    # continuous loop
    print(f"Monitoring every {CHECK_INTERVAL_MIN} min. Ctrl-C to stop.",
          flush=True)
    prev = load_state()
    while True:
        try:
            prev = run_pass(prev)
            save_state(prev)
        except KeyboardInterrupt:
            print("\nStopped.", flush=True)
            break
        except Exception as e:  # noqa: BLE001
            print(f"[error] check failed: {e}", flush=True)
        time.sleep(CHECK_INTERVAL_MIN * 60)


if __name__ == "__main__":
    main()