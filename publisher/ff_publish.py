#!/usr/bin/env python3
"""Trusted release checks for Fiction & Further (Python 3.9+, standard library only).

Runs inside the owner-installed workflows (review.yml in the private candidates repo,
publish.yml / rollback.yml in the public Pages repo). Everything an agent can write
(site.zip, candidate.json, branch names) is treated as untrusted input.

Public runs must never print unpublished content, so every subcommand prints only
hashes, counts and reason codes. Detail goes to files that stay on the private side.
Exit codes: 0 ok, 2 refused (fail closed), 1 unexpected error.
"""
import argparse
import datetime as dt
import hashlib
import html.parser
import http.server
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import unicodedata
import urllib.request
import zipfile

SHA_RE = re.compile(r"[0-9a-f]{64}")
COMMIT_RE = re.compile(r"[0-9a-f]{40}")
MAX_FILES = 2000
MAX_FILE_BYTES = 25 * 1024 * 1024
MAX_TOTAL_BYTES = 50 * 1024 * 1024
MAX_REVIEW_PAGES = 60
MAX_AGE = dt.timedelta(days=7)
REQUIRED = {".nojekyll", "index.html", "en/index.html", "404.html"}
TEXT_SUFFIXES = (".html", ".xml", ".json", ".txt", ".js", ".webmanifest")
CODE_SUFFIXES = (".js", ".mjs", ".css", ".wasm", ".pagefind")
# A rebuild may retire immutable, content-fingerprinted build assets. Stable site
# paths (HTML, feeds, Pagefind runtime, etc.) remain protected against removal.
ASTRO_FINGERPRINTED_ASSET = re.compile(
    r"^_astro/[^/]+\.[A-Za-z0-9_-]{5,32}\.(?:js|mjs|css|wasm|svg|png|jpe?g|webp|avif|gif|woff2?|ttf|otf)$",
    re.I,
)
PAGEFIND_INDEX_OR_FRAGMENT = re.compile(
    r"^pagefind/(?:index|fragment)/[^/]+_[0-9a-f]{7,16}\.pf_(?:index|fragment)$"
)
PAGEFIND_META = re.compile(r"^pagefind/pagefind\.[^/]+_[0-9a-f]{13}\.pf_meta$")
# Ported from scripts/verify-dist.mjs (that copy is agent-editable; this one is pinned by the owner).
FORBIDDEN = [
    re.compile(r"\b[0-9a-f]{8}-?[0-9a-f]{4}-?[0-9a-f]{4}-?[0-9a-f]{4}-?[0-9a-f]{12}\b", re.I),
    re.compile(r"notion\.(so|com|site)", re.I),
    re.compile(r"INTERNAL TEST"),
    re.compile(r"Revision log"),
    re.compile(r"Editorial Review"),
    re.compile(r"FF-CNT-\d"),
    re.compile(r"SECRET_DRAFT|draft-unapproved|draft-note"),
    re.compile(r"\[TEST\]"),
]
# Paths end up in Markdown and URLs; refuse anything that could break out of them.
UNSAFE_PATH_CHARS = set("`<>[]()\"'\\|*{}#?&= ")
RELEASE_PREFIXES = ("published/", "restored/")


class Refused(Exception):
    """A fail-closed decision. Only the code is ever printed."""

    def __init__(self, code):
        super().__init__(code)
        self.code = code


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def require_sha(value, code="BAD_SHA256"):
    if not isinstance(value, str) or not SHA_RE.fullmatch(value):
        raise Refused(code)
    return value


def safe_path(name):
    parts = name.split("/")
    if (
        not name
        or name.startswith("/")
        or any(p in ("", ".", "..") for p in parts)
        or any(ord(c) < 32 or ord(c) == 127 or c in UNSAFE_PATH_CHARS or unicodedata.category(c) == "Cf" for c in name)  # Cf: bidi/invisible
    ):
        raise Refused("UNSAFE_PATH")
    if any(p.startswith(".") for p in parts) and name != ".nojekyll":
        raise Refused("HIDDEN_FILE")
    return name


# ---------------------------------------------------------------- verify

def read_archive(zip_path, expected_sha):
    """Return {path: bytes} for a candidate archive, refusing anything unsafe."""
    require_sha(expected_sha)
    if sha256_file(zip_path) != expected_sha:
        raise Refused("ARCHIVE_HASH_MISMATCH")
    files, total = {}, 0
    with zipfile.ZipFile(zip_path) as z:
        infos = z.infolist()
        if not infos or len(infos) > MAX_FILES:
            raise Refused("FILE_COUNT")
        for info in infos:
            name = info.filename
            if name.endswith("/") or info.flag_bits & 0x1:
                raise Refused("UNSUPPORTED_ENTRY")
            if stat.S_ISLNK(info.external_attr >> 16):
                raise Refused("SYMLINK")
            safe_path(name)
            if name in files:
                raise Refused("DUPLICATE_ENTRY")
            with z.open(info) as f:
                data = f.read(MAX_FILE_BYTES + 1)
            if len(data) > MAX_FILE_BYTES:
                raise Refused("FILE_TOO_LARGE")
            total += len(data)
            if total > MAX_TOTAL_BYTES:
                raise Refused("ARCHIVE_TOO_LARGE")
            files[name] = data
    return files


def check_content(files, prelaunch):
    if not REQUIRED <= set(files):
        raise Refused("MISSING_REQUIRED_FILE")
    for name, data in files.items():
        base = name.rsplit("/", 1)[-1]
        if base in {"release-approvals.json", "manifest.json", "candidate.json"} or name.endswith(
            (".md", ".mdx", ".map", ".pem", ".key")
        ):
            raise Refused("PRIVATE_FILE")
        if not name.endswith(TEXT_SUFFIXES):
            continue
        text = data.decode("utf-8", "replace")
        if any(rx.search(text) for rx in FORBIDDEN):
            raise Refused("ISOLATION_LEAK")
        if prelaunch and name.endswith(".html"):
            metas = re.findall(r"<meta\b[^>]*>", text, re.I)
            if not any(re.search(r'name="robots"', m, re.I) and "noindex" in m.lower() for m in metas):
                raise Refused("PRELAUNCH_NOINDEX_MISSING")
            if "mailto:" in text.lower():
                raise Refused("PRELAUNCH_EMAIL")


def check_candidate(candidate, expected_sha, files):
    if not isinstance(candidate, dict) or candidate.get("test_only") is not False:
        raise Refused("TEST_CANDIDATE")
    if candidate.get("archive_sha256") != expected_sha:
        raise Refused("CANDIDATE_HASH_MISMATCH")
    if candidate.get("file_sha256") != {n: sha256_bytes(d) for n, d in files.items()}:
        raise Refused("FILE_HASH_MISMATCH")


def verify(zip_path, expected_sha, candidate_path, prelaunch):
    files = read_archive(zip_path, expected_sha)
    with open(candidate_path, encoding="utf-8") as f:
        candidate = json.load(f)
    check_candidate(candidate, expected_sha, files)
    check_content(files, prelaunch)
    return files


def manifest_of(files, sha):
    return {"sha256": sha, "files": {n: sha256_bytes(d) for n, d in sorted(files.items())}, "active": active_content(files)}


class _Active(html.parser.HTMLParser):
    """Everything in markup that runs code or sends the reader elsewhere: scripts, embeds, forms, handlers, links."""

    URL_ATTRS = {("script", "src"), ("iframe", "src"), ("frame", "src"), ("object", "data"), ("embed", "src"), ("form", "action"), ("base", "href")}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.active, self.links = set(), set()
        self.script = None

    def handle_starttag(self, tag, attrs):
        if tag == "script":
            # JSON data blocks change with content (archive lists); they are not executed.
            kind = (dict(attrs).get("type") or "").lower()
            self.script = None if kind in ("application/json", "application/ld+json") else []
        for name, value in attrs:
            value = value or ""
            if name.startswith("on"):
                self.active.add("handler:{}:{}".format(name, sha256_bytes(value.encode())[:16]))
            elif (tag, name) in self.URL_ATTRS:
                self.active.add("{}-{}:{}".format(tag, name, value))
            elif name in ("href", "src", "action", "formaction", "srcset", "poster", "xlink:href"):
                if value.strip().lower().startswith(("javascript:", "data:text/html")):
                    self.active.add("script-url:" + sha256_bytes(value.encode())[:16])
                if re.match(r"(?i)^\s*([a-z][a-z0-9+.-]*:|//)", value):
                    self.links.add(value.strip())
        if tag == "meta" and (dict(attrs).get("http-equiv") or "").lower() == "refresh":
            self.active.add("meta-refresh:" + (dict(attrs).get("content") or ""))

    handle_startendtag = handle_starttag

    def handle_data(self, data):
        if self.script is not None:
            self.script.append(data)

    def handle_endtag(self, tag):
        if tag == "script" and self.script is not None:
            body = "".join(self.script)
            if body.strip():
                self.active.add("inline-script:" + sha256_bytes(body.encode())[:16])
            self.script = None


def scan_markup(data):
    p = _Active()
    p.feed(data.decode("utf-8", "replace"))
    return p.active, p.links


def active_content(files):
    """Site-wide set of active markup; any difference from the live release is a code change."""
    found = set()
    for name, data in files.items():
        if name.endswith((".html", ".svg", ".xml")):
            found |= scan_markup(data)[0]
    return sorted(found)


def extract(files, out_dir):
    if os.path.exists(out_dir) and os.listdir(out_dir):
        raise Refused("OUTPUT_NOT_EMPTY")
    root = os.path.realpath(out_dir)
    for name, data in files.items():
        target = os.path.realpath(os.path.join(root, name))
        if not target.startswith(root + os.sep):
            raise Refused("UNSAFE_PATH")
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, "xb") as f:
            f.write(data)


# ---------------------------------------------------------------- diff

def is_code(name):
    return name.endswith(CODE_SUFFIXES)


def is_rebuild_asset(name):
    """Only immutable, hash-named generated assets may disappear during a rebuild."""
    try:
        safe_path(name)
    except Refused:
        return False
    return bool(
        ASTRO_FINGERPRINTED_ASSET.fullmatch(name)
        or PAGEFIND_INDEX_OR_FRAGMENT.fullmatch(name)
        or PAGEFIND_META.fullmatch(name)
    )


def diff(new_manifest, base_manifest):
    new = new_manifest["files"]
    old = base_manifest["files"] if base_manifest else {}
    added = sorted(set(new) - set(old))
    removed = sorted(set(old) - set(new))
    changed = sorted(n for n in set(new) & set(old) if new[n] != old[n])
    new_active = set(new_manifest.get("active", []))
    old_active = set(base_manifest.get("active", [])) if base_manifest else set()
    active_changed = base_manifest is not None and ("active" not in base_manifest or new_active != old_active)
    return {
        "baseline": base_manifest is None,
        "added": added,
        "changed": changed,
        "removed": removed,
        "code_change": active_changed or (base_manifest is not None and any(is_code(n) for n in added + changed + removed)),
        "active_added": sorted(new_active - old_active) if base_manifest else [],
        "active_removed": sorted(old_active - new_active) if base_manifest else [],
    }


def counts(d):
    return "added={} changed={} removed={} code_change={}".format(
        len(d["added"]), len(d["changed"]), len(d["removed"]), str(d["code_change"]).lower()
    )


# ---------------------------------------------------------------- review (private side only)

class _Text(html.parser.HTMLParser):
    SKIP = {"script", "style", "noscript", "svg", "template"}
    BLOCK = {"p", "div", "li", "h1", "h2", "h3", "h4", "h5", "h6", "br", "tr", "figcaption", "blockquote", "section", "article", "header", "footer", "nav", "dt", "dd"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.skip = 0
        self.in_main = 0
        self.saw_main = False
        self.title = []
        self.in_title = False
        self.main, self.body = [], []

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self.skip += 1
        if tag == "main":
            self.in_main += 1
            self.saw_main = True
        if tag == "title":
            self.in_title = True
        if tag in self.BLOCK:
            self._push("\n")
        if tag == "img":
            alt = dict(attrs).get("alt")
            if alt:
                self._push("[image: {}]\n".format(alt))

    def handle_endtag(self, tag):
        if tag in self.SKIP and self.skip:
            self.skip -= 1
        if tag == "main" and self.in_main:
            self.in_main -= 1
        if tag == "title":
            self.in_title = False
        if tag in self.BLOCK:
            self._push("\n")

    def handle_data(self, data):
        if self.in_title:
            self.title.append(data)
        elif not self.skip:
            self._push(data)

    def _push(self, s):
        (self.main if self.in_main else self.body).append(s)


def page_text(data):
    p = _Text()
    p.feed(data.decode("utf-8", "replace"))
    raw = "".join(p.main if p.saw_main else p.body)
    lines = [re.sub(r"[ \t\r\f\v]+", " ", line).strip() for line in raw.split("\n")]
    text = "\n".join(line for line in lines if line)
    return " ".join("".join(p.title).split()), text


def fence(text):
    longest = max((len(m) for m in re.findall(r"`+|~+", text)), default=0)
    return "`" * max(3, longest + 1)


def url_of(path):
    return "/" + (path[: -len("index.html")] if path.endswith("index.html") else path)


def review_pages(d):
    pages = [n for n in d["added"] + d["changed"] if n.endswith(".html")]
    if len(pages) > MAX_REVIEW_PAGES:
        raise Refused("REVIEW_TOO_LARGE")
    return pages


def review_markdown(files, d, sha, shots):
    pages = review_pages(d)
    out = ["# Candidate review", "", "SHA-256: `{}`".format(sha), ""]
    if d["baseline"]:
        out += ["**Baseline:** no published release yet; every file is listed as added.", ""]
    out += ["Summary: {}".format(counts(d).replace("_", " ")), ""]
    if d["code_change"]:
        out += ["> **Code change: screenshots are not authoritative.** Scripts, styles, embeds, forms or handlers differ from the live site; Technical QA must confirm behaviour.", ""]
        active = "\n".join(["new:"] + d.get("active_added", []) + ["gone:"] + d.get("active_removed", []))
        f = fence(active)
        out += ["Active content changes:", "", f, active, f, ""]
    if d["removed"]:
        out += [
            "> **Removals:** content pages and stable assets remain blocked. Only hash-named Astro build assets and Pagefind index, fragment and metadata files may be retired by a rebuild.",
            "",
        ]
    for i, name in enumerate(pages):
        title, text = page_text(files[name])
        body = "{}\n\n{}".format(title, text)
        f = fence(body)
        out += ["## Page {} of {}".format(i + 1, len(pages)), "", f, url_of(name), f, ""]
        for shot in shots.get(name, []):
            out.append("![{}]({})".format(shot["label"], shot["file"]))
        out += ["", f, body, f, ""]
        links = "\n".join(sorted(scan_markup(files[name])[1])) or "(none)"
        f = fence(links)
        out += ["Outside links on this page:", "", f, links, f, ""]
    listing = "\n".join(
        ["added:"] + d["added"] + ["changed:"] + d["changed"] + ["removed:"] + d["removed"]
    )
    f = fence(listing)
    out += ["## All file changes", "", f, listing, f, ""]
    return "\n".join(out)


# ---------------------------------------------------------------- render (private side only)

CHROME_FLAGS = [
    "--headless=new",
    "--disable-gpu",
    "--no-first-run",
    "--no-default-browser-check",
    "--hide-scrollbars",
    "--disable-extensions",
    "--disable-sync",
    "--disable-background-networking",
    "--disable-component-update",
    # Untrusted page JS must not reach any host but the local server: dead proxy for
    # everything (loopback is bypassed by default), no DNS, no direct UDP.
    "--proxy-server=http://127.0.0.1:9",
    "--host-resolver-rules=MAP * ~NOTFOUND , EXCLUDE 127.0.0.1",
    "--force-webrtc-ip-handling-policy=disable_non_proxied_udp",
    "--virtual-time-budget=5000",
]
VIEWS = [(390, 2400, "light"), (390, 2400, "dark"), (1440, 2400, "light"), (1440, 2400, "dark")]


class _Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def serve(directory):
    handler = lambda *a, **k: _Quiet(*a, directory=directory, **k)  # noqa: E731
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server


def chrome_run(chrome, url, extra, profile):
    cmd = [chrome, *CHROME_FLAGS, "--user-data-dir=" + profile, *extra, url]
    return subprocess.run(cmd, capture_output=True, timeout=90, check=True)


def render(site_dir, pages, out_dir, chrome):
    os.makedirs(out_dir, exist_ok=True)
    server = serve(site_dir)
    shots = {}
    try:
        port = server.server_address[1]
        with tempfile.TemporaryDirectory() as profile:
            for i, name in enumerate(pages):
                for width, height, scheme in VIEWS:
                    file = "shot-{:03d}-{}-{}.png".format(i + 1, width, scheme)
                    extra = ["--window-size={},{}".format(width, height), "--screenshot=" + os.path.join(out_dir, file)]
                    if scheme == "dark":
                        extra.append("--force-dark-mode")
                    chrome_run(chrome, "http://127.0.0.1:{}{}".format(port, url_of(name)), extra, profile)
                    if not os.path.isfile(os.path.join(out_dir, file)):
                        raise Refused("SCREENSHOT_FAILED")
                    shots.setdefault(name, []).append({"file": file, "label": "{} px {}".format(width, scheme)})
    finally:
        server.shutdown()
        server.server_close()
    return shots


# ---------------------------------------------------------------- release state and guard

def release_sha(tag):
    m = re.search(r"([0-9a-f]{64})$", tag or "")
    return m.group(1) if m else None


def final_releases(releases):
    """Published or restored (non-draft) releases, oldest first."""
    finals = [r for r in releases if not r.get("isDraft") and str(r.get("tagName", "")).startswith(RELEASE_PREFIXES)]
    # publishedAt, not createdAt: GitHub's createdAt is the target commit's date, equal for all our releases.
    return sorted(finals, key=lambda r: r["publishedAt"])


def parse_time(value):
    try:
        t = dt.datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ")
    except (TypeError, ValueError):
        raise Refused("BAD_TIMESTAMP")
    return t.replace(tzinfo=dt.timezone.utc)


def check_live_stop(stop, run=None):
    """Fail closed on the static gate OR a non-active live publish workflow."""
    if stop != "false":
        raise Refused("STOPPED")
    run = run or subprocess.run
    try:
        result = run(
            ["gh", "api", "--hostname", "github.com",
             "repos/alifiction/alifiction.github.io/actions/workflows/publish.yml",
             "--jq", ".state"],
            capture_output=True, text=True, timeout=12,
        )
    except (OSError, subprocess.TimeoutExpired):
        raise Refused("STOP_STATE_UNAVAILABLE")
    if result.returncode != 0 or not result.stdout.strip():
        raise Refused("STOP_STATE_UNAVAILABLE")
    if result.stdout.strip() != "active":
        raise Refused("STOPPED")


def guard_publish(*, sha, stop, trusted_review_sha, review_sha, baseline_sha, releases, base, reviewed_at, now, live_ok, removed):
    """Every binding-critical rule for an owner-approved publish. Raises Refused or returns None."""
    if stop != "false":
        raise Refused("STOPPED")
    require_sha(sha)
    if not trusted_review_sha or not COMMIT_RE.fullmatch(trusted_review_sha) or review_sha != trusted_review_sha:
        raise Refused("UNTRUSTED_REVIEW")
    if any(r.get("isDraft") for r in releases if str(r.get("tagName", "")).startswith(RELEASE_PREFIXES)):
        raise Refused("UNRECONCILED_DRAFT")
    finals = final_releases(releases)
    if any(r["tagName"] == "published/" + sha for r in finals):
        raise Refused("REPLAY")
    if not finals:
        if not baseline_sha or sha != baseline_sha or base != "none":
            raise Refused("NO_BASELINE")
    elif base != release_sha(finals[-1]["tagName"]):
        raise Refused("STALE_BASE")
    if not live_ok:
        raise Refused("LIVE_MISMATCH")
    age = now - parse_time(reviewed_at)
    if age > MAX_AGE or age < -dt.timedelta(minutes=5):
        raise Refused("EXPIRED")
    if not isinstance(removed, list) or any(
        not isinstance(name, str) or not is_rebuild_asset(name) for name in removed
    ):
        raise Refused("REMOVAL")


def current_release(releases):
    finals = final_releases(releases)
    return finals[-1]["tagName"] if finals else "none"


def rollback_target(*, stop, releases):
    """The release that was live before the current one, skipping releases already rolled back from."""
    if stop != "false":
        raise Refused("STOPPED")
    history, tags = [], {}
    for r in final_releases(releases):
        sha = release_sha(r["tagName"])
        tags[sha] = r["tagName"]
        if r["tagName"].startswith("restored/") and sha in history:
            while history[-1] != sha:  # undo the releases that were rolled back
                history.pop()
        else:
            history.append(sha)
    if len(history) < 2 or not history[-2]:
        raise Refused("NO_ROLLBACK_TARGET")
    return tags[history[-2]]


# ---------------------------------------------------------------- live check

def live_matches(manifest, base_url, timeout_s, interval_s=20, fetch=None):
    """True once every served file equals the manifest hash (dotfiles are not served by Pages)."""
    fetch = fetch or (lambda url: urllib.request.urlopen(url, timeout=30).read())
    tag = manifest["sha256"][:16]
    deadline = time.monotonic() + timeout_s
    while True:
        ok = True
        for name, digest in manifest["files"].items():
            if name.startswith("."):
                continue
            url = base_url.rstrip("/") + "/" + urllib.parse.quote(name) + "?v=" + tag  # query bypasses the CDN cache
            try:
                if sha256_bytes(fetch(url)) != digest:
                    ok = False
                    break
            except Exception:
                ok = False
                break
        if ok:
            return True
        if time.monotonic() >= deadline:
            return False
        time.sleep(interval_s)


# ---------------------------------------------------------------- CLI

def _load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def _dump(obj, path):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(obj, f, indent=1, sort_keys=True, ensure_ascii=False)
        f.write("\n")


def _prelaunch(value):
    return value != "false"  # unset or anything else keeps the pre-launch checks on


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)

    v = sub.add_parser("verify", help="check an archive; write manifest and extracted site")
    v.add_argument("--zip", required=True)
    v.add_argument("--sha256", required=True)
    v.add_argument("--candidate", required=True)
    v.add_argument("--prelaunch", default="true")
    v.add_argument("--manifest-out", required=True)
    v.add_argument("--extract-to")

    d = sub.add_parser("diff", help="compare a manifest with the current release manifest")
    d.add_argument("--manifest", required=True)
    d.add_argument("--base", help="base manifest; omit for baseline")
    d.add_argument("--out", required=True)

    r = sub.add_parser("review", help="PRIVATE: screenshots and review Markdown")
    r.add_argument("--zip", required=True)
    r.add_argument("--sha256", required=True)
    r.add_argument("--candidate", required=True)
    r.add_argument("--diff", required=True)
    r.add_argument("--site", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--chrome", default=os.environ.get("CHROME_BIN", ""))
    r.add_argument("--no-render", action="store_true", help="local tests only; review.yml always renders")

    st = sub.add_parser("check-stop", help="require live publisher enabled and static gate false")
    st.add_argument("--stop", default="")

    g = sub.add_parser("guard", help="publish decision")
    g.add_argument("--sha256", required=True)
    g.add_argument("--stop", default="")
    g.add_argument("--trusted-review-sha", default="")
    g.add_argument("--review-sha", default="")
    g.add_argument("--baseline-sha256", default="")
    g.add_argument("--releases", required=True, help="JSON from gh release list --json tagName,isDraft,createdAt")
    g.add_argument("--base", required=True)
    g.add_argument("--reviewed-at", required=True)
    g.add_argument("--live-ok", choices=["true", "false"], required=True)
    g.add_argument("--diff", help="diff JSON against the current release (omit for baseline)")

    b = sub.add_parser("rollback-target", help="tag of the release before the current one")
    b.add_argument("--stop", default="")
    b.add_argument("--releases", required=True)

    c = sub.add_parser("current-release", help="tag of the release now live, or none")
    c.add_argument("--releases", required=True)

    u = sub.add_parser("unpack", help="unpack an already-published release archive after a hash check")
    u.add_argument("--zip", required=True)
    u.add_argument("--tag", required=True)
    u.add_argument("--manifest-out", required=True)
    u.add_argument("--extract-to", required=True)

    lc = sub.add_parser("live-check", help="exit 0 when the live site matches a manifest")
    lc.add_argument("--manifest", required=True)
    lc.add_argument("--url", required=True)
    lc.add_argument("--timeout", type=int, default=600)

    a = ap.parse_args(argv)
    if a.cmd == "verify":
        files = verify(a.zip, a.sha256, a.candidate, _prelaunch(a.prelaunch))
        _dump(manifest_of(files, a.sha256), a.manifest_out)
        if a.extract_to:
            extract(files, a.extract_to)
        print("VERIFIED files={}".format(len(files)))
    elif a.cmd == "diff":
        result = diff(_load(a.manifest), _load(a.base) if a.base else None)
        _dump(result, a.out)
        print("DIFF " + counts(result))
    elif a.cmd == "review":
        files = verify(a.zip, a.sha256, a.candidate, True)
        d_ = _load(a.diff)
        os.makedirs(a.out, exist_ok=True)
        shots = {}
        if not a.no_render:
            if not a.chrome:
                raise Refused("NO_BROWSER")
            shots = render(a.site, review_pages(d_), a.out, a.chrome)
        with open(os.path.join(a.out, "README.md"), "w", encoding="utf-8") as f:
            f.write(review_markdown(files, d_, a.sha256, shots))
        print("REVIEW pages={} shots={}".format(len(review_pages(d_)), sum(len(s) for s in shots.values())))
    elif a.cmd == "check-stop":
        check_live_stop(a.stop)
        print("STOP gate open")
    elif a.cmd == "guard":
        removed = _load(a.diff)["removed"] if a.diff else []
        guard_publish(
            sha=a.sha256, stop=a.stop, trusted_review_sha=a.trusted_review_sha, review_sha=a.review_sha,
            baseline_sha=a.baseline_sha256, releases=_load(a.releases), base=a.base,
            reviewed_at=a.reviewed_at, now=dt.datetime.now(dt.timezone.utc),
            live_ok=a.live_ok == "true", removed=removed,
        )
        print("GUARD ok")
    elif a.cmd == "rollback-target":
        print(rollback_target(stop=a.stop, releases=_load(a.releases)))
    elif a.cmd == "current-release":
        print(current_release(_load(a.releases)))
    elif a.cmd == "unpack":
        sha = release_sha(a.tag) or ""
        files = read_archive(a.zip, sha)  # was owner-approved when first published; re-check the bytes only
        _dump(manifest_of(files, sha), a.manifest_out)
        extract(files, a.extract_to)
        print("UNPACKED files={}".format(len(files)))
    elif a.cmd == "live-check":
        if not live_matches(_load(a.manifest), a.url, a.timeout):
            raise Refused("LIVE_MISMATCH")
        print("LIVE ok")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Refused as e:
        print("REFUSED " + e.code)
        sys.exit(2)
    except Exception as e:  # never echo messages: they may contain unpublished paths
        if os.environ.get("FF_DEBUG") == "1":
            raise
        print("ERROR " + type(e).__name__)
        sys.exit(1)
