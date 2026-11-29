#!/usr/bin/env python3
"""seo_alerts.py - push new SEO questions from help communities to your phone/PC via ntfy.

    python seo_alerts.py --doctor     check every source and send a test notification
    python seo_alerts.py --dry-run    print what WOULD be sent (nothing stored, nothing sent)
    python seo_alerts.py --once       one polling pass, then exit (for cron)
    python seo_alerts.py              run forever

Needs Python 3.11+ (tomllib).
"""
from __future__ import annotations

import argparse
import logging
import os
import re
import signal
import sqlite3
import sys
import threading
import time
import tomllib
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from urllib.parse import urljoin

import feedparser
import requests
from bs4 import BeautifulSoup

log = logging.getLogger("seo_alerts")
EPOCH = datetime.min.replace(tzinfo=timezone.utc)


# ----------------------------------------------------------------- errors / models
class SourceError(Exception):
    """A source is unusable right now: blocked, empty, or its layout changed."""


class RateLimited(SourceError):
    def __init__(self, retry_after: int) -> None:
        super().__init__(f"rate limited (retry after {retry_after}s)")
        self.retry_after = retry_after


class NtfyError(Exception):
    """Publishing to ntfy failed."""


class BudgetExceeded(NtfyError):
    """The local daily notification budget is used up."""


@dataclass(frozen=True)
class Post:
    source: str
    uid: str
    title: str
    url: str
    body: str = ""
    numeric_id: int | None = None
    published: datetime | None = None


@dataclass(frozen=True)
class Match:
    terms: tuple[str, ...] = ()
    in_title: bool = False


# ----------------------------------------------------------------- helpers
def clip(text: str, max_bytes: int) -> str:
    raw = text.encode("utf-8")
    if len(raw) <= max_bytes:
        return text
    return raw[: max_bytes - 3].decode("utf-8", "ignore") + "…"


def html_to_text(fragment: str) -> str:
    return BeautifulSoup(fragment or "", "html.parser").get_text(" ", strip=True)


def retry_after(resp: requests.Response, default: int) -> int:
    try:
        return max(1, int(resp.headers.get("Retry-After", default)))
    except ValueError:
        return default


# ----------------------------------------------------------------- storage
class Store:
    """SQLite: seen posts, HTTP validators, and small key/value state."""

    def __init__(self, path: str) -> None:
        self.db = sqlite3.connect(path)
        self.db.executescript(
            """
            CREATE TABLE IF NOT EXISTS seen (
                source TEXT NOT NULL, uid TEXT NOT NULL,
                first_seen TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                PRIMARY KEY (source, uid));
            CREATE TABLE IF NOT EXISTS http_cache (
                url TEXT PRIMARY KEY, etag TEXT, last_modified TEXT);
            CREATE TABLE IF NOT EXISTS kv (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            DELETE FROM seen WHERE first_seen < datetime('now', '-90 days');
            """
        )
        self.db.commit()

    def is_seen(self, p: Post) -> bool:
        row = self.db.execute(
            "SELECT 1 FROM seen WHERE source=? AND uid=?", (p.source, p.uid)
        ).fetchone()
        return row is not None

    def mark_seen(self, p: Post) -> None:
        self.db.execute("INSERT OR IGNORE INTO seen (source, uid) VALUES (?, ?)", (p.source, p.uid))
        self.db.commit()

    def get(self, key: str, default: str | None = None) -> str | None:
        row = self.db.execute("SELECT value FROM kv WHERE key=?", (key,)).fetchone()
        return row[0] if row else default

    def set(self, key: str, value: str) -> None:
        self.db.execute(
            "INSERT INTO kv (key, value) VALUES (?, ?) "
            "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
            (key, value),
        )
        self.db.commit()

    def cache_get(self, url: str) -> tuple[str | None, str | None]:
        row = self.db.execute(
            "SELECT etag, last_modified FROM http_cache WHERE url=?", (url,)
        ).fetchone()
        return row if row else (None, None)

    def cache_put(self, url: str, etag: str | None, modified: str | None) -> None:
        self.db.execute(
            "INSERT INTO http_cache (url, etag, last_modified) VALUES (?, ?, ?) "
            "ON CONFLICT(url) DO UPDATE SET etag=excluded.etag, last_modified=excluded.last_modified",
            (url, etag, modified),
        )
        self.db.commit()


# ----------------------------------------------------------------- HTTP
class Http:
    def __init__(self, store: Store, contact: str, use_cache: bool = True) -> None:
        self.store, self.use_cache = store, use_cache
        self.session = requests.Session()
        self.session.headers["User-Agent"] = f"seo-alerts/1.0 (personal monitor; contact: {contact})"

    def get(self, url: str) -> requests.Response | None:
        """GET with conditional requests. Returns None on 304 Not Modified."""
        headers: dict[str, str] = {}
        if self.use_cache:
            etag, modified = self.store.cache_get(url)
            if etag:
                headers["If-None-Match"] = etag
            if modified:
                headers["If-Modified-Since"] = modified
        try:
            resp = self.session.get(url, headers=headers, timeout=(5, 20))
        except requests.RequestException as exc:
            raise SourceError(f"network error: {exc}") from exc
        if resp.status_code == 304:
            return None
        if resp.status_code == 429:
            raise RateLimited(retry_after(resp, 300))
        if resp.status_code in (401, 403):
            raise SourceError(f"HTTP {resp.status_code}: blocked or login required")
        if resp.status_code >= 400:
            raise SourceError(f"HTTP {resp.status_code}")
        if self.use_cache and (resp.headers.get("ETag") or resp.headers.get("Last-Modified")):
            self.store.cache_put(url, resp.headers.get("ETag"), resp.headers.get("Last-Modified"))
        return resp


# ----------------------------------------------------------------- sources
class DiscourseRSS:
    """Discourse forums (Shopify Community). Each feed item is the FIRST post of a topic."""

    monotonic_ids = False

    def __init__(self, cfg: dict) -> None:
        self.name: str = cfg["name"]
        self.feeds: list[str] = cfg["feeds"]

    def fetch(self, http: Http) -> list[Post]:
        posts: dict[str, Post] = {}
        for url in self.feeds:
            resp = http.get(url)
            if resp is None:  # 304: nothing changed
                continue
            feed = feedparser.parse(resp.content)
            if not feed.entries:
                raise SourceError(f"{url}: no entries parsed (valid feed? bozo={bool(feed.bozo)})")
            for e in feed.entries:
                link = e.get("link")
                if not link:
                    continue
                uid = e.get("id") or link
                stamp = e.get("published_parsed") or e.get("updated_parsed")
                published = datetime(*stamp[:6], tzinfo=timezone.utc) if stamp else None
                posts[uid] = Post(
                    self.name, uid, html_to_text(e.get("title", "")), link,
                    html_to_text(e.get("summary", "")), None, published,
                )
        return list(posts.values())


class GoogleHelpCommunity:
    """Google Help Community has no feed, so parse the thread-list HTML (first page only)."""

    monotonic_ids = True
    THREAD = re.compile(r"/webmasters/thread/(\d+)(?:/([^/?#]+))?")
    COUNTS = re.compile(
        r"\s*\d+\s+(?:Recommended|Relevant)\s+Answers?.*$|\s*\d+\s+Repl(?:y|ies)\s+\d+\s+Upvotes?.*$",
        re.I,
    )

    def __init__(self, cfg: dict) -> None:
        self.name: str = cfg["name"]
        self.url: str = cfg["url"]
        self.monotonic_ids = bool(cfg.get("monotonic_ids", True))

    def fetch(self, http: Http) -> list[Post]:
        resp = http.get(self.url)
        if resp is None:
            return []
        soup = BeautifulSoup(resp.text, "html.parser")
        posts: dict[int, Post] = {}
        for a in soup.find_all("a", href=self.THREAD):
            m = self.THREAD.search(a["href"])
            tid = int(m.group(1))
            if tid in posts:
                continue
            title = (a.get("title") or "").strip() or (m.group(2) or "").replace("-", " ")
            snippet = self.COUNTS.sub("", a.get_text(" ", strip=True)).strip()
            if title and snippet.startswith(title):
                snippet = snippet[len(title):].strip()
            posts[tid] = Post(self.name, str(tid), title, urljoin(self.url, a["href"]), snippet, tid)
        if not posts:
            raise SourceError("no threads found: page is JS-rendered, blocked, or its layout changed")
        return list(posts.values())


SOURCE_TYPES = {"discourse_rss": DiscourseRSS, "google_help": GoogleHelpCommunity}


# ----------------------------------------------------------------- matching
QUESTION = re.compile(
    r"\?|^\s*(?:how|why|what|which|when|where|can|could|should|is|are|does|do|will|any)\b"
    r"|\b(?:help|issue|problem|stuck|error|fix|advice|not (?:indexed|ranking|showing|working)|dropped?)\b",
    re.I,
)


def term_regex(term: str) -> re.Pattern[str]:
    """'index*' -> prefix match; multi-word terms tolerate any whitespace; always word-bounded."""
    wildcard = term.endswith("*")
    core = re.escape(term.rstrip("*").strip()).replace(r"\ ", r"\s+")
    suffix = r"\w*" if wildcard else ""
    return re.compile(rf"\b{core}{suffix}\b", re.I)


class Matcher:
    def __init__(self, include: list[str], exclude: list[str], require_question: bool) -> None:
        self.include = [(t, term_regex(t)) for t in include]
        self.exclude = [term_regex(t) for t in exclude]
        self.require_question = require_question

    def evaluate(self, post: Post) -> Match | None:
        text = f"{post.title}\n{post.body[:2000]}"
        if any(rx.search(text) for rx in self.exclude):
            return None
        if self.require_question and not QUESTION.search(post.title):
            return None
        found = [t for t, rx in self.include if rx.search(text)]
        if not found:
            return None
        in_title = any(rx.search(post.title) for _, rx in self.include)
        return Match(tuple(found), in_title)


# ----------------------------------------------------------------- ntfy
class Notifier:
    def __init__(self, cfg: dict, store: Store, dry_run: bool) -> None:
        self.url = cfg["server"].rstrip("/") + "/"  # JSON publishing must POST to the server root
        self.topic = cfg["topic"]
        self.budget = int(cfg.get("daily_budget", 150))
        self.store, self.dry_run = store, dry_run
        self.session = requests.Session()
        token = os.environ.get("NTFY_TOKEN") or cfg.get("token")
        if token:
            self.session.headers["Authorization"] = f"Bearer {token}"

    def publish(self, title: str, message: str, click: str | None = None,
                priority: int = 3, tags: tuple[str, ...] | list[str] = (),
                markdown: bool = False) -> None:
        if self.dry_run:
            print(f"[dry-run] p{priority} {title}\n          {click or ''}\n          {message[:160]!r}")
            return
        key = f"sent:{datetime.now():%Y-%m-%d}"
        sent = int(self.store.get(key, "0"))
        if sent >= self.budget:
            raise BudgetExceeded(f"daily budget of {self.budget} messages reached")

        payload: dict = {
            "topic": self.topic,
            "title": clip(title, 300),
            "message": clip(message, 3500),  # ntfy limit is 4096 bytes
            "priority": priority,
            "tags": list(tags),
            "markdown": markdown,
        }
        if click:
            payload["click"] = click
            payload["actions"] = [{"action": "view", "label": "Open thread", "url": click, "clear": True}]

        last_error = ""
        for attempt in range(1, 4):
            try:
                resp = self.session.post(self.url, json=payload, timeout=15)
            except requests.RequestException as exc:
                last_error, wait = f"network error: {exc}", 5 * attempt
            else:
                if resp.status_code == 200:
                    self.store.set(key, str(sent + 1))
                    return
                if resp.status_code == 429:
                    last_error, wait = "HTTP 429 (ntfy rate limit)", min(retry_after(resp, 10), 60)
                elif resp.status_code >= 500:
                    last_error, wait = f"HTTP {resp.status_code}", 5 * attempt
                else:  # 4xx is permanent: bad topic, auth, oversized fields
                    raise NtfyError(f"HTTP {resp.status_code}: {resp.text[:200]}")
            if attempt < 3:
                time.sleep(wait)
        raise NtfyError(last_error)


# ----------------------------------------------------------------- orchestration
@dataclass
class SourceState:
    src: object
    interval: float
    filter_mode: str
    next_due: float = 0.0


class Monitor:
    def __init__(self, cfg: dict, store: Store, http: Http, notifier: Notifier,
                 states: list[SourceState], matcher: Matcher, notify_existing: bool) -> None:
        self.store, self.http, self.notifier = store, http, notifier
        self.states, self.matcher, self.notify_existing = states, matcher, notify_existing
        self.max_age = timedelta(hours=float(cfg["general"].get("max_age_hours", 48)))
        self.alert_after = int(cfg["general"].get("alert_after_failures", 5))
        self.digest_threshold = int(cfg["ntfy"].get("digest_threshold", 5))

    # -- scheduling
    def run_due(self, force: bool = False) -> bool:
        ok = True
        for st in self.states:
            if force or time.monotonic() >= st.next_due:
                ok = self.poll(st) and ok
        return ok

    def poll(self, st: SourceState) -> bool:
        name = st.src.name
        try:
            posts = st.src.fetch(self.http)
        except RateLimited as exc:
            return self._failed(st, exc, min_delay=exc.retry_after)
        except SourceError as exc:
            return self._failed(st, exc)
        except Exception as exc:  # a parser bug must not kill the daemon
            log.exception("%s: unexpected error", name)
            return self._failed(st, exc)
        if self.store.get(f"fail:{name}", "0") != "0":
            self.store.set(f"fail:{name}", "0")
            self.store.set(f"alerted:{name}", "0")
        st.next_due = time.monotonic() + st.interval
        self.process(st, posts)
        return True

    def _failed(self, st: SourceState, exc: Exception, min_delay: int = 0) -> bool:
        name = st.src.name
        n = int(self.store.get(f"fail:{name}", "0")) + 1
        self.store.set(f"fail:{name}", str(n))
        delay = max(min_delay, min(int(st.interval * 2 ** n), 3600))
        st.next_due = time.monotonic() + delay
        log.warning("%s: %s (failure #%d, next try in %ds)", name, exc, n, delay)
        if n >= self.alert_after and self.store.get(f"alerted:{name}") != "1":
            self.store.set(f"alerted:{name}", "1")
            try:
                self.notifier.publish(
                    f"seo-alerts: {name} keeps failing",
                    f"{n} failures in a row. Last error: {exc}", tags=["warning"],
                )
            except NtfyError as err:
                log.error("could not send failure alert: %s", err)
        return False

    # -- per-source pipeline
    def process(self, st: SourceState, posts: list[Post]) -> None:
        name = st.src.name
        if self.store.get(f"seeded:{name}") is None and not self.notify_existing:
            for p in posts:
                self.store.mark_seen(p)
            self._advance_floor(st, posts)
            self.store.set(f"seeded:{name}", "1")
            log.info("%s: first run, recorded %d existing posts (no notifications)", name, len(posts))
            return
        self.store.set(f"seeded:{name}", "1")

        floor = int(self.store.get(f"max_id:{name}", "0"))
        cutoff = datetime.now(timezone.utc) - self.max_age
        hits: list[tuple[Post, Match]] = []
        for p in sorted(posts, key=lambda x: (x.published or EPOCH, x.numeric_id or 0)):
            if self.store.is_seen(p):
                continue
            bumped = st.src.monotonic_ids and p.numeric_id is not None and p.numeric_id <= floor
            too_old = p.published is not None and p.published < cutoff
            if bumped or too_old:
                self.store.mark_seen(p)
                continue
            match = Match() if st.filter_mode == "all" else self.matcher.evaluate(p)
            if match is None:
                self.store.mark_seen(p)
                continue
            hits.append((p, match))
        log.info("%s: %d fetched, %d to notify", name, len(posts), len(hits))
        self._deliver(hits)
        self._advance_floor(st, posts)

    def _advance_floor(self, st: SourceState, posts: list[Post]) -> None:
        """Raise the 'highest thread id handled' marker, but never past an unsent post."""
        if not st.src.monotonic_ids:
            return
        handled = [p.numeric_id for p in posts if p.numeric_id and self.store.is_seen(p)]
        pending = [p.numeric_id for p in posts if p.numeric_id and not self.store.is_seen(p)]
        limit = min(pending) if pending else None
        candidates = [i for i in handled if limit is None or i < limit]
        if candidates:
            key = f"max_id:{st.src.name}"
            self.store.set(key, str(max(int(self.store.get(key, "0")), max(candidates))))

    def _deliver(self, hits: list[tuple[Post, Match]]) -> None:
        """Mark a post seen only after ntfy accepted it, so failures retry next pass."""
        if not hits:
            return
        try:
            if len(hits) > self.digest_threshold:
                self._send_digest(hits)
                for p, _ in hits:
                    self.store.mark_seen(p)
                return
            for p, m in hits:
                self._send_one(p, m)
                self.store.mark_seen(p)
        except BudgetExceeded as exc:
            log.warning("%s; remaining posts will retry later", exc)
        except NtfyError as exc:
            log.error("ntfy publish failed: %s; will retry next pass", exc)

    def _send_one(self, p: Post, m: Match) -> None:
        lines = []
        if p.body:
            lines.append(clip(p.body, 400))
        if m.terms:
            lines.append("Matched: " + ", ".join(m.terms[:5]))
        self.notifier.publish(
            f"[{p.source}] {p.title}", "\n".join(lines) or p.title,
            click=p.url, priority=4 if m.in_title else 3, tags=["mag", p.source],
        )

    def _send_digest(self, hits: list[tuple[Post, Match]]) -> None:
        def safe(t: str) -> str:
            return clip(t, 90).replace("[", "(").replace("]", ")")
        lines = [f"- [{safe(p.title)}]({p.url})" for p, _ in hits[:15]]
        if len(hits) > 15:
            lines.append(f"…and {len(hits) - 15} more")
        self.notifier.publish(
            f"{len(hits)} new SEO questions", "\n".join(lines),
            click=hits[0][0].url, tags=["mag"], markdown=True,
        )

    # -- diagnostics
    def doctor(self) -> int:
        failed = 0
        for st in self.states:
            name = st.src.name
            try:
                posts = st.src.fetch(self.http)
            except Exception as exc:
                print(f"FAIL  {name}: {exc}")
                failed += 1
                continue
            matched = len(posts) if st.filter_mode == "all" else sum(
                1 for p in posts if self.matcher.evaluate(p))
            print(f"OK    {name}: {len(posts)} posts parsed, {matched} would notify")
            for p in posts[:3]:
                print(f"        - {p.title[:90]}  ({p.url})")
        try:
            self.notifier.publish("seo-alerts test", "If you can read this, ntfy delivery works.",
                                  tags=["white_check_mark"])
            print("OK    ntfy: test notification sent; check your phone/PC")
        except NtfyError as exc:
            print(f"FAIL  ntfy: {exc}")
            failed += 1
        return 1 if failed else 0


# ----------------------------------------------------------------- entry point
def load_config(path: str) -> dict:
    with open(path, "rb") as fh:
        cfg = tomllib.load(fh)
    cfg["ntfy"]["topic"] = os.environ.get("NTFY_TOPIC") or cfg["ntfy"]["topic"]
    cfg["general"]["contact"] = os.environ.get("SEO_CONTACT") or cfg["general"]["contact"]
    if not re.fullmatch(r"[-_A-Za-z0-9]{1,64}", cfg["ntfy"]["topic"]):
        sys.exit("ntfy.topic may only contain letters, digits, '-' and '_' (max 64 chars)")
    return cfg


def build_states(cfg: dict) -> list[SourceState]:
    states = []
    for s in cfg["sources"]:
        cls = SOURCE_TYPES.get(s["type"])
        if cls is None:
            sys.exit(f"unknown source type {s['type']!r}; choose from {sorted(SOURCE_TYPES)}")
        states.append(SourceState(cls(s), float(s.get("interval_minutes", 10)) * 60,
                                  s.get("filter", "keywords")))
    return states


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-c", "--config", default="config.toml")
    ap.add_argument("--doctor", action="store_true")
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO,
                        format="%(asctime)s %(levelname)s %(message)s")

    cfg = load_config(args.config)
    gen, topic = cfg["general"], cfg["ntfy"]["topic"]
    if not args.dry_run and ("CHANGE" in topic.upper() or len(topic) < 16):
        sys.exit("Set ntfy.topic to a long random string (the topic acts as a password).")

    store = Store(":memory:" if args.dry_run else gen.get("db_path", "seo_alerts.db"))
    http = Http(store, gen["contact"], use_cache=not (args.doctor or args.dry_run))
    notifier = Notifier(cfg["ntfy"], store, dry_run=args.dry_run)
    m = cfg["match"]
    matcher = Matcher(m["include"], m.get("exclude", []), m.get("require_question", True))
    monitor = Monitor(cfg, store, http, notifier, build_states(cfg), matcher,
                      notify_existing=args.dry_run)

    if args.doctor:
        return monitor.doctor()
    if args.once:
        return 0 if monitor.run_due(force=True) else 1

    stop = threading.Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: stop.set())
    log.info("watching %d source(s); Ctrl-C to stop", len(monitor.states))
    while not stop.is_set():
        monitor.run_due()
        stop.wait(float(gen.get("tick_seconds", 30)))
    return 0


if __name__ == "__main__":
    sys.exit(main())