"""Report every dependency that has a newer version, in one tracking issue.

This replaces Dependabot's version-update PRs. Those arrived as one PR per
ecosystem per week (cargo, github-actions, two npm packages), each re-running
the full CI matrix, and none of them could see the rest of what the project
pins: `flake.lock`, the Rust toolchain, the cross-tool benchmark's tools, the
CI tool versions. This checks all of them every night and keeps ONE issue
up to date, the way `nightly-health.py` does for #3151. Nothing is bumped
automatically: every pin here is bumped deliberately (AGENTS.md "Toolchain
Bumps"; `.github/bench/install-tools.sh` says the same of its versions).

Security is NOT this script's job. Advisories still fail loudly elsewhere:
`cargo deny check advisories` and `npm audit` run daily in `security.yml`
(and `cargo deny check` on Rust PRs in `quality.yml`), and GitHub's
Dependabot *security* updates and alerts are repo settings, untouched by
removing `.github/dependabot.yml`.

Sources:
  cargo     `cargo update --dry-run --verbose` on every Cargo.lock: the
            semver-compatible lockfile updates, and the direct dependencies
            whose newest release is outside their requirement.
  nix       `nix flake update` into a scratch lock file, diffed per input.
  actions   every `uses: owner/repo@<sha> # <tag>` pin, against the repo's
            highest version tag, released or not (and that tag's commit).
  pins      single version pins in files: the Rust toolchain, Node (.nvmrc),
            the benchmark tools, CI tools (gitleaks, wasm-pack, beancount).
  npm       direct dependencies of packages/*/package.json, lockfile version
            against the registry's `latest`.

A source that cannot be checked is reported as such in the issue AND makes
the run exit non-zero (after publishing), so `nightly-health` lists it:
a checker that silently checks nothing is the failure this repo keeps
finding (AGENTS.md, "Availability-gated tests must fail loudly").

    python3 scripts/dependency-updates.py              # report to stdout
    python3 scripts/dependency-updates.py --publish    # and update the issue
    python3 scripts/dependency-updates.py --self-test  # parsers + rendering
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path

REPO = "rustledger/rustledger"
ISSUE_TITLE = "Dependency updates available"
MARKER = "<!-- dependency-updates -->"
ROOT = Path(__file__).resolve().parent.parent
USER_AGENT = "rustledger-dependency-updates (+https://github.com/rustledger/rustledger)"

# Single version pins that live in files. (label, file glob, regex capturing
# the version, source kind, source id). The regex must match at least once,
# and every match must agree: a pin that moved or vanished, or two copies of
# one pin that drifted apart, is reported as an error rather than skipped.
PINS: list[tuple[str, str, str, str, str]] = [
    ("Rust toolchain", "rust-toolchain.toml", r'channel\s*=\s*"([0-9.]+)"', "rust", ""),
    ("rustup-init (rust-toolchain action)", ".github/actions/rust-toolchain/install.sh",
     r"^RUSTUP_VERSION=([0-9.]+)", "rustup", ""),
    ("Node (.nvmrc)", ".nvmrc", r"^v?([0-9][0-9.]*)\s*$", "node", ""),
    ("hledger (bench)", ".github/bench/install-tools.sh", r"^HLEDGER_VERSION=([0-9.]+)", "github", "simonmichael/hledger"),
    ("ledger (bench)", ".github/bench/install-tools.sh", r"^LEDGER_VERSION=([0-9.]+)", "github", "ledger/ledger"),
    ("hyperfine (bench)", ".github/bench/install-tools.sh", r"^HYPERFINE_VERSION=v?([0-9.]+)", "github", "sharkdp/hyperfine"),
    ("tackler (bench)", ".github/bench/install-tools.sh", r"^TACKLER_VERSION=([0-9.]+)", "crates", "tackler"),
    ("beancount (bench)", ".github/bench/install-tools.sh", r"^BEANCOUNT_VERSION=([0-9.]+)", "pypi", "beancount"),
    ("beanquery (bench)", ".github/bench/install-tools.sh", r"^BEANQUERY_VERSION=([0-9.]+)", "pypi", "beanquery"),
    ("gitleaks (security.yml)", ".github/workflows/security.yml", r"^\s*version=([0-9.]+)\s*$", "github", "gitleaks/gitleaks"),
    ("wasm-pack (CI)", ".github/workflows/*.yml", r"tool: wasm-pack@([0-9.]+)", "crates", "wasm-pack"),
    # compat.yml names the oracle once, in its workflow-level env (#3563).
    ("beancount (compat.yml)", ".github/workflows/compat.yml",
     r"^\s*BEANCOUNT_VERSION:\s*'([0-9.]+)'\s*$", "pypi", "beancount"),
    ("beanquery (compat.yml)", ".github/workflows/compat.yml",
     r"^\s*BEANQUERY_VERSION:\s*'([0-9.]+)'\s*$", "pypi", "beanquery"),
    # random-ledgers.yml pins the same two on its own; tracked so it cannot
    # silently fall behind compat.yml.
    ("beancount (random-ledgers.yml)", ".github/workflows/random-ledgers.yml",
     r"\bbeancount==([0-9.]+)", "pypi", "beancount"),
    ("beanquery (random-ledgers.yml)", ".github/workflows/random-ledgers.yml",
     r"\bbeanquery==([0-9.]+)", "pypi", "beanquery"),
]


class CheckError(Exception):
    """A source could not be checked."""


@dataclass
class Section:
    title: str
    rows: list[list[str]] = field(default_factory=list)  # table rows
    header: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    details: list[str] = field(default_factory=list)  # long lists, folded
    errors: list[str] = field(default_factory=list)


# --------------------------------------------------------------------- helpers

def run(cmd: list[str], cwd: Path | None = None, timeout: int = 600) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False)


def http_json(url: str) -> object:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def http_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.read().decode()


def gh_api(path: str) -> object:
    p = run(["gh", "api", path], timeout=60)
    if p.returncode != 0:
        raise CheckError(f"gh api {path}: {p.stderr.strip() or p.stdout.strip()}")
    return json.loads(p.stdout)


def vkey(v: str) -> tuple:
    """Sort key for dotted versions; non-numeric parts sort below numbers."""
    parts = re.split(r"[.+-]", v.lstrip("v"))
    return tuple((0, int(p)) if p.isdigit() else (-1, p) for p in parts)


def is_newer(latest: str, current: str) -> bool:
    return vkey(latest) > vkey(current)


def bump_kind(current: str, latest: str) -> str:
    c = [int(x) for x in re.findall(r"\d+", current)[:3]] + [0, 0, 0]
    l = [int(x) for x in re.findall(r"\d+", latest)[:3]] + [0, 0, 0]
    # Pre-1.0: the first non-zero component is the breaking one (Cargo rules).
    for i in range(3):
        if c[i] != l[i]:
            lead = next((j for j in range(3) if c[j] != 0), 2)
            return "major" if i <= lead else ("minor" if i == lead + 1 else "patch")
    return "patch"


# ----------------------------------------------------------------------- cargo

CARGO_LINE = re.compile(
    r"^\s*(Updating|Downgrading|Adding|Removing|Unchanged)\s+(\S+)\s+v(\S+)"
    r"(?:\s+->\s+v(\S+))?(?:\s+\(available:\s+v([^)]+)\))?"
)


def parse_cargo_update(stderr: str) -> tuple[list[tuple[str, str, str]], dict[str, tuple[str, str]]]:
    """(compatible updates [(name, from, to)], {name: (current, available)})."""
    updates: list[tuple[str, str, str]] = []
    behind: dict[str, tuple[str, str]] = {}
    for line in stderr.splitlines():
        m = CARGO_LINE.match(line)
        if not m:
            continue
        verb, name, cur, new, avail = m.groups()
        if verb in ("Updating", "Downgrading") and new:
            updates.append((name, cur, new))
            if avail:
                behind[name] = (new, avail.strip())
        elif avail:
            behind[name] = (cur, avail.strip())
    return updates, behind


def direct_deps(manifest_dir: Path) -> set[str]:
    p = run(["cargo", "metadata", "--no-deps", "--format-version", "1"], cwd=manifest_dir, timeout=300)
    if p.returncode != 0:
        raise CheckError(f"cargo metadata in {manifest_dir.relative_to(ROOT)}: {p.stderr.strip()[-300:]}")
    meta = json.loads(p.stdout)
    members = {pkg["name"] for pkg in meta["packages"]}
    return {d["name"] for pkg in meta["packages"] for d in pkg["dependencies"]
            if d.get("source") and d["name"] not in members}


def check_cargo() -> Section:
    sec = Section("Cargo", header=["Crate", "Locked", "Newest release", "Bump"])
    locks = sorted(p for p in ROOT.rglob("Cargo.lock")
                   if "target" not in p.parts and ".git" not in p.parts
                   and run(["git", "ls-files", "--error-unmatch", str(p)], cwd=ROOT).returncode == 0)
    if not locks:
        sec.errors.append("no tracked Cargo.lock found")
        return sec
    for lock in locks:
        d = lock.parent
        rel = str(d.relative_to(ROOT)) or "."
        with tempfile.TemporaryDirectory() as scratch:
            # --dry-run writes nothing, but copy the lock anyway so a cargo
            # that ignores the flag can never leave the checkout dirty.
            shutil.copy2(lock, Path(scratch) / "Cargo.lock.orig")
            p = run(["cargo", "update", "--dry-run", "--verbose"], cwd=d, timeout=600)
            if lock.read_bytes() != (Path(scratch) / "Cargo.lock.orig").read_bytes():
                shutil.copy2(Path(scratch) / "Cargo.lock.orig", lock)
                sec.errors.append(f"`{rel}`: `cargo update --dry-run` modified Cargo.lock (restored)")
        if p.returncode != 0:
            sec.errors.append(f"`{rel}`: cargo update failed: {p.stderr.strip()[-300:]}")
            continue
        updates, behind = parse_cargo_update(p.stderr)
        if d == ROOT:
            try:
                direct = direct_deps(d)
            except CheckError as e:
                sec.errors.append(str(e))
                direct = set()
            for name in sorted(direct & behind.keys()):
                cur, avail = behind[name]
                sec.rows.append([f"`{name}`", cur, avail, bump_kind(cur, avail)])
            sec.notes.append(
                f"Workspace `Cargo.lock`: **{len(updates)}** semver-compatible update(s) "
                f"(`cargo update`), **{len(sec.rows)}** direct dependenc(ies) with a newer "
                "release outside their version requirement (table; needs a `Cargo.toml` edit).")
            if updates:
                sec.details.append("<details><summary>Compatible lockfile updates (`cargo update`)</summary>\n")
                sec.details += [f"- `{n}` {a} → {b}" for n, a, b in updates]
                sec.details.append("\n</details>")
        else:
            sec.notes.append(f"`{rel}/Cargo.lock`: {len(updates)} compatible update(s).")
    return sec


# ------------------------------------------------------------------------- nix

def diff_flake_locks(old: dict, new: dict) -> list[list[str]]:
    def root_inputs(lock: dict) -> dict[str, dict]:
        nodes = lock["nodes"]
        out = {}
        for name, ref in nodes[lock.get("root", "root")].get("inputs", {}).items():
            node = ref if isinstance(ref, str) else None
            if node and node in nodes:
                out[name] = nodes[node].get("locked", {})
        return out

    def describe(locked: dict) -> str:
        rev = (locked.get("rev") or locked.get("narHash", "?"))[:10]
        ts = locked.get("lastModified")
        if ts:
            from datetime import datetime, timezone
            return f"`{rev}` ({datetime.fromtimestamp(ts, timezone.utc):%Y-%m-%d})"
        return f"`{rev}`"

    a, b = root_inputs(old), root_inputs(new)
    rows = []
    for name in sorted(a.keys() | b.keys()):
        la, lb = a.get(name, {}), b.get(name, {})
        if la.get("rev") != lb.get("rev") or la.get("narHash") != lb.get("narHash"):
            rows.append([f"`{name}`", describe(la) if la else "—", describe(lb) if lb else "—"])
    return rows


def check_nix() -> Section:
    sec = Section("Nix flake inputs", header=["Input", "Locked", "Latest"])
    if not shutil.which("nix"):
        sec.errors.append("`nix` is not installed in this job")
        return sec
    with tempfile.TemporaryDirectory() as scratch:
        out = Path(scratch) / "flake.lock"
        p = run(["nix", "flake", "update", "--flake", str(ROOT), "--output-lock-file", str(out)],
                cwd=ROOT, timeout=900)
        if p.returncode != 0 or not out.exists():
            sec.errors.append(f"`nix flake update` failed: {p.stderr.strip()[-400:]}")
            return sec
        old = json.loads((ROOT / "flake.lock").read_text())
        new = json.loads(out.read_text())
    sec.rows = diff_flake_locks(old, new)
    sec.notes.append(f"**{len(sec.rows)}** of the flake's direct inputs have moved. "
                     "`nix flake update` (or `just update`) takes them all; note the flake's "
                     "Rust comes from `fenix` and must stay on the `rust-toolchain.toml` pin.")
    return sec


# ---------------------------------------------------------------------- actions

USES = re.compile(r"uses:\s*([\w.-]+/[\w.-]+)(/[\w./-]+)?@([0-9a-f]{40})\b(?:\s*#\s*(\S+))?")


def parse_action_pins(texts: dict[str, str]) -> dict[str, dict[str, set]]:
    """{owner/repo: {sha: {comment tags}}} over every workflow/action file."""
    pins: dict[str, dict[str, set]] = {}
    for _path, text in texts.items():
        for m in USES.finditer(text):
            repo, _sub, sha, tag = m.groups()
            pins.setdefault(repo, {}).setdefault(sha, set()).add(tag or "?")
    return pins


SEMVER_TAG = re.compile(r"^v?\d+(\.\d+)*$")


def pick_latest_tag(releases: list[dict], tags: list[str]) -> str | None:
    """Highest version-shaped tag that is not a draft or prerelease release.

    Candidates are every version-shaped tag of the repo AND every published
    release, not releases alone: a repo can stop cutting GitHub Releases and
    keep tagging (signpath/github-action-submit-signing-request's newest
    release is `v2`, while `v3`, `v3.0` … `v3.2` exist only as tags), and
    taking the highest *release* then reported our `v3.2` pin as behind `v2`.
    A tag published as a draft or prerelease release is not a candidate.

    Ordered by `vkey`, so a floating major tag sorts below the full tags it
    floats over (`v3` < `v3.0` < `v3.2` < `v3.2.0`): the most specific tag
    for the newest version is the one reported.
    """
    held = {r["tag_name"] for r in releases if r.get("draft") or r.get("prerelease")}
    cands = {r["tag_name"] for r in releases if r["tag_name"] not in held}
    cands |= {t for t in tags if t not in held}
    cands = [t for t in cands if SEMVER_TAG.match(t)]
    return max(cands, key=vkey) if cands else None


def remote_tags(repo: str) -> list[str]:
    """Every tag name of a GitHub repo, unpaginated (`git ls-remote`, no API quota)."""
    p = run(["git", "ls-remote", "--tags", "--refs", f"https://github.com/{repo}.git"], timeout=120)
    if p.returncode != 0:
        raise CheckError(f"git ls-remote {repo}: {p.stderr.strip() or p.stdout.strip()}")
    return [line.split("refs/tags/", 1)[1] for line in p.stdout.splitlines() if "refs/tags/" in line]


def latest_action_tag(repo: str) -> str | None:
    """Highest version-shaped, non-prerelease tag (see `pick_latest_tag`).

    Not `releases/latest`: some repos publish other artifacts as releases
    (github/codeql-action's "latest" is a `codeql-bundle-v…` release).
    """
    return pick_latest_tag(gh_api(f"repos/{repo}/releases?per_page=100"), remote_tags(repo))


def is_behind(pinned: list[str], latest: str) -> bool:
    """Whether `latest` is a newer version than every version-shaped pinned tag.

    Never true for a downgrade: a pin ahead of (or equal to) `latest` is not
    behind it, whatever its SHA. A pin with no version-shaped tag (a branch
    such as `stable`) is behind any tag whose commit differs, so it is
    compared by SHA alone (the caller has already done that).
    """
    versions = [t for t in pinned if SEMVER_TAG.match(t)]
    return not versions or is_newer(latest, max(versions, key=vkey))


def check_actions() -> Section:
    sec = Section("GitHub Actions", header=["Action", "Pinned", "Latest release", "Bump"])
    files = sorted((ROOT / ".github").rglob("*.yml")) + sorted((ROOT / ".github").rglob("*.yaml"))
    pins = parse_action_pins({str(f): f.read_text() for f in files})
    if not pins:
        sec.errors.append("no `uses: owner/repo@<sha>` pins found")
        return sec
    current = 0
    for repo in sorted(pins):
        shas = pins[repo]
        tags = sorted({t for ts in shas.values() for t in ts})
        try:
            latest = latest_action_tag(repo)
            if latest is None:
                sec.notes.append(f"`{repo}`: no version-tagged release; pinned to {', '.join(tags)}")
                continue
            latest_sha = gh_api(f"repos/{repo}/commits/{urllib.parse.quote(latest, safe='')}")["sha"]
        except CheckError as e:
            sec.errors.append(f"`{repo}`: {e}")
            continue
        if len(shas) > 1:
            sec.notes.append(f"`{repo}` is pinned at {len(shas)} different SHAs ({', '.join(tags)}).")
        if set(shas) == {latest_sha}:
            current += 1
            continue
        shown = ", ".join(tags)
        if not is_behind(tags, latest):
            sec.notes.append(f"`{repo}`: pinned {shown}, not older than its newest tag {latest}, "
                             "but at a different commit (a moved tag?); not reported as behind.")
            current += 1
            continue
        kind = "major" if not any(t.split(".")[0] == latest.split(".")[0] for t in tags) else "minor/patch"
        if not any(re.match(r"v?\d", t) for t in tags):
            kind = f"branch pin ({shown})"
        sec.rows.append([f"`{repo}`", shown, latest, kind])
    sec.notes.append(f"{len(pins)} pinned actions: **{len(sec.rows)}** behind their latest release, "
                     f"{current} current. Update the SHA *and* the `# tag` comment together; "
                     "`github/codeql-action` init and analyze must move to the same SHA (#1822).")
    return sec


# ------------------------------------------------------------------------- pins

def latest_for(kind: str, ident: str) -> str:
    if kind == "github":
        return str(gh_api(f"repos/{ident}/releases/latest")["tag_name"]).lstrip("v")
    if kind == "crates":
        return str(http_json(f"https://crates.io/api/v1/crates/{ident}")["crate"]["max_stable_version"])
    if kind == "pypi":
        return str(http_json(f"https://pypi.org/pypi/{ident}/json")["info"]["version"])
    if kind == "node":
        for rel in http_json("https://nodejs.org/dist/index.json"):
            if rel.get("lts"):
                return str(rel["version"]).lstrip("v")
        raise CheckError("no LTS release in nodejs.org/dist/index.json")
    if kind == "rust":
        text = http_text("https://static.rust-lang.org/dist/channel-rust-stable.toml")
        m = re.search(r'\[pkg\.rust\]\s*\nversion\s*=\s*"([0-9.]+)', text)
        if not m:
            raise CheckError("no [pkg.rust] version in channel-rust-stable.toml")
        return m.group(1)
    if kind == "rustup":
        text = http_text("https://static.rust-lang.org/rustup/release-stable.toml")
        m = re.search(r"^version\s*=\s*['\"]([0-9.]+)", text, flags=re.M)
        if not m:
            raise CheckError("no version in rustup/release-stable.toml")
        return m.group(1)
    raise CheckError(f"unknown source kind {kind}")


def read_pin(rel: str, pattern: str) -> str:
    found = {m for f in sorted(ROOT.glob(rel)) for m in re.findall(pattern, f.read_text(), flags=re.M)}
    if not found:
        raise CheckError(f"`{rel}`: no match of `{pattern}`")
    if len(found) > 1:
        raise CheckError(f"`{rel}`: copies of this pin disagree: {', '.join(sorted(found))}")
    return found.pop()


def check_pins() -> Section:
    sec = Section("Other pinned versions", header=["Pin", "Where", "Pinned", "Latest", "Bump"])
    for label, rel, pattern, kind, ident in PINS:
        try:
            cur = read_pin(rel, pattern)
            latest = latest_for(kind, ident)
        except (CheckError, OSError, ValueError, KeyError) as e:
            sec.errors.append(f"{label}: {e}")
            continue
        if kind == "node":
            # .nvmrc pins a major line; report a newer LTS major only.
            if int(latest.split(".")[0]) > int(cur.split(".")[0]):
                sec.rows.append([label, f"`{rel}`", cur, latest, "major (LTS)"])
            continue
        if is_newer(latest, cur):
            sec.rows.append([label, f"`{rel}`", cur, latest, bump_kind(cur, latest)])
    sec.notes.append("Bumped by hand, never automatically: the Rust toolchain in lockstep with "
                     "`flake.nix`'s `toolchainHash` (AGENTS.md \"Toolchain Bumps\"), rustup-init with "
                     "its SHA-256 digests (`.github/actions/rust-toolchain/install.sh`), the benchmark "
                     "tools with theirs (`.github/bench/install-tools.sh`).")
    return sec


# -------------------------------------------------------------------------- npm

# npm packages whose version is a compatibility floor, not a dependency to keep
# current. `@types/vscode` must stay <= `engines.vscode` (vsce refuses
# otherwise), and `engines.vscode` is the oldest editor the extension installs
# on: raising it to 1.146 (#3022) shut out VSCodium, Cursor and Windsurf, which
# track older VS Code releases and install from Open VSX. Raise it only when the
# extension needs a newer API and the Open VSX editors have caught up.
NPM_HELD = {"@types/vscode": "tracks `engines.vscode`, the oldest editor supported"}


def npm_outdated(pkg_dir: Path) -> list[list[str]]:
    manifest = json.loads((pkg_dir / "package.json").read_text())
    lock = json.loads((pkg_dir / "package-lock.json").read_text())
    locked = lock.get("packages", {})
    rows = []
    for group in ("dependencies", "devDependencies"):
        for name in sorted(manifest.get(group, {})):
            entry = locked.get(f"node_modules/{name}")
            if not entry or "version" not in entry:
                raise CheckError(f"{pkg_dir.name}: `{name}` is not in package-lock.json")
            cur = entry["version"]
            enc = name.replace("/", "%2F")
            latest = str(http_json(f"https://registry.npmjs.org/{enc}/latest")["version"])
            if is_newer(latest, cur) and name not in NPM_HELD:
                rows.append([f"`{name}`", f"`packages/{pkg_dir.name}`", cur, latest, bump_kind(cur, latest)])
    return rows


def check_npm() -> Section:
    sec = Section("npm", header=["Package", "Where", "Locked", "Latest", "Bump"])
    dirs = sorted(p.parent for p in (ROOT / "packages").glob("*/package-lock.json"))
    if not dirs:
        sec.errors.append("no packages/*/package-lock.json found")
    for d in dirs:
        try:
            sec.rows += npm_outdated(d)
        except (CheckError, OSError, ValueError, KeyError) as e:
            sec.errors.append(f"`packages/{d.name}`: {e}")
    sec.notes.append(f"{len(dirs)} npm packages. `vscode`: a lockfile change must also refresh "
                     "`npmDepsHash` in `flake.nix` (`just nix-refresh-vscode-hash`).")
    for name, why in NPM_HELD.items():
        sec.notes.append(f"Held: `{name}` ({why}).")
    return sec


# ---------------------------------------------------------------------- report

def table(header: list[str], rows: list[list[str]]) -> list[str]:
    out = ["| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
    out += ["| " + " | ".join(r) + " |" for r in rows]
    return out


def render(sections: list[Section], stamp: str) -> str:
    total = sum(len(s.rows) for s in sections)
    errors = sum(len(s.errors) for s in sections)
    lines = [MARKER, "", f"As of {stamp}: **{total}** pinned dependenc(ies) behind upstream"
             + (f", and **{errors}** source(s) that could not be checked." if errors else "."), ""]
    lines += table(["Source", "Behind", "Unchecked"],
                   [[s.title, str(len(s.rows)), str(len(s.errors)) if s.errors else ""] for s in sections])
    for s in sections:
        lines += ["", f"### {s.title}", ""]
        if s.errors:
            lines += [f"- :x: could not check: {e}" for e in s.errors] + [""]
        lines += s.notes
        if s.rows:
            lines += [""] + table(s.header, s.rows)
        if s.details:
            lines += [""] + s.details
    footer = ("Maintained by `.github/workflows/dependency-updates.yml` "
              "(`scripts/dependency-updates.py`), which replaces Dependabot's version-update PRs. "
              "Nothing here is applied automatically. Security advisories are reported separately "
              "and fail CI: `cargo deny` / `npm audit` in `security.yml`, and Dependabot security "
              "alerts and updates.")
    lines += ["", "---", "", footer]
    return "\n".join(lines) + "\n"


def tracking_issue() -> dict | None:
    p = run(["gh", "issue", "list", "--repo", REPO, "--state", "open", "--search", ISSUE_TITLE,
             "--json", "number,body", "--limit", "20"], timeout=60)
    if p.returncode != 0:
        raise CheckError(f"gh issue list: {p.stderr.strip()}")
    found = [i for i in json.loads(p.stdout) if MARKER in (i.get("body") or "")]
    return found[0] if found else None


def publish(body: str) -> None:
    issue = tracking_issue()
    with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False) as f:
        f.write(body)
    try:
        if issue:
            cmd = ["gh", "issue", "edit", str(issue["number"]), "--repo", REPO, "--body-file", f.name]
        else:
            cmd = ["gh", "issue", "create", "--repo", REPO, "--title", ISSUE_TITLE, "--body-file", f.name]
        p = run(cmd, timeout=60)
        if p.returncode != 0:
            raise CheckError(f"{' '.join(cmd[:3])}: {p.stderr.strip()}")
        print(p.stdout.strip() or f"updated #{issue['number']}")
    finally:
        os.unlink(f.name)


# ------------------------------------------------------------------- self-test

def self_test() -> int:
    fails = 0

    def check(ok: bool, label: str) -> None:
        nonlocal fails
        fails += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {label}")

    # The verbose dry-run lines cargo 1.100 prints (stderr).
    sample = "\n".join([
        "    Updating crates.io index",
        "     Locking 3 packages to latest compatible versions",
        "    Updating serde v1.0.229 -> v1.0.230",
        "    Updating syn v2.0.119 -> v2.0.120 (available: v3.0.10)",
        "   Unchanged rand v0.8.5 (available: v0.9.2)",
        "   Unchanged quote v1.0.47",
        "      Adding newdep v0.1.0",
        "note: pass `--verbose` to see 39 unchanged dependencies behind latest",
        "warning: not updating lockfile due to dry run",
    ])
    updates, behind = parse_cargo_update(sample)
    check(updates == [("serde", "1.0.229", "1.0.230"), ("syn", "2.0.119", "2.0.120")],
          "cargo: compatible updates parsed, `Adding` not counted as an update")
    check(behind == {"syn": ("2.0.120", "3.0.10"), "rand": ("0.8.5", "0.9.2")},
          "cargo: `(available: …)` recorded against the post-update version")
    check("quote" not in behind, "cargo: an Unchanged line without `available` is not behind")

    check(bump_kind("0.8.5", "0.9.2") == "major", "bump: 0.x minor is breaking (Cargo rules)")
    check(bump_kind("1.2.3", "1.3.0") == "minor", "bump: 1.x minor")
    check(bump_kind("1.2.3", "1.2.4") == "patch", "bump: patch")
    check(bump_kind("1.100.0", "1.101.0") == "minor", "bump: toolchain minor")
    check(bump_kind("2.0", "3.0") == "major", "bump: major with two components")
    check(is_newer("v1.21.1", "1.21.0") and not is_newer("1.21.0", "v1.21.0"), "version compare ignores a v prefix")
    check(is_newer("1.10.0", "1.9.9"), "version compare is numeric, not lexical")

    yml = {"a.yml": "\n".join([
        "      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1",
        "        uses: github/codeql-action/init@915412ff23e8b7659517e607487dbeae018f2934 # v4.39.5 — MUST match",
        "      - uses: Swatinem/rust-cache@d1527c8f67ef9af357290475d4af4b0fab8f12e0 # v2",
        "      - uses: ./.github/actions/local",
        "      - uses: docker://alpine:3",
        "      - uses: actions/checkout@v4",
    ])}
    pins = parse_action_pins(yml)
    check(set(pins) == {"actions/checkout", "github/codeql-action", "Swatinem/rust-cache"},
          "actions: SHA pins found, sub-path actions folded into their repo, local/docker/tag refs ignored")
    check(pins["github/codeql-action"] == {"915412ff23e8b7659517e607487dbeae018f2934": {"v4.39.5"}},
          "actions: the comment's first token is the tag")

    # signpath/github-action-submit-signing-request, as of 2026-12: releases
    # stop at the floating `v2`, the v3 line exists only as tags.
    sp_rels = [{"tag_name": "v2"}, {"tag_name": "v1"}]
    sp_tags = ["v3.2", "v3.1", "v3.0", "v3", "v3-pre", "v2.3", "v2", "v1.3", "v1", "v0.4"]
    check(pick_latest_tag(sp_rels, sp_tags) == "v3.2",
          "actions: a tag-only newer version beats an older release (no `v2` for a `v3.2` pin)")
    check(not is_behind(["v3.2"], "v2") and not is_behind(["v3.2"], "v3.2"),
          "actions: a pin at or ahead of the newest tag is never behind (no downgrade)")
    check(not is_behind(["v3.2.0"], "v3.2") and is_behind(["v3"], "v3.2"),
          "actions: full vs floating tag: v3.2.0 is not behind v3.2; a floating v3 pin is behind v3.2")
    check(is_behind(["v2.90.16"], "v2.90.17") and is_behind(["v4.9.0", "v4.10.0"], "v4.10.1"),
          "actions: a real update is reported, the highest of several pinned tags compared")
    check(is_behind(["stable"], "v1.0.0") and is_behind(["?"], "v1"),
          "actions: a branch or untagged pin is compared by SHA alone")
    check(pick_latest_tag([], ["v3", "v3.2", "v3.2.0", "v10", "v9.9.9"]) == "v10",
          "actions: numeric order; a floating major newer than every full tag still wins")
    check(pick_latest_tag([], ["v4", "v4.1", "v4.1.2"]) == "v4.1.2",
          "actions: the most specific tag of the newest version is reported, not its floating major")
    check(pick_latest_tag([{"tag_name": "v5.0.0", "prerelease": True}, {"tag_name": "v4.2.0"},
                           {"tag_name": "v6.0.0", "draft": True}],
                          ["v5.0.0", "v6.0.0", "v4.2.0", "v4"]) == "v4.2.0",
          "actions: a tag published as a prerelease or draft release is skipped")
    check(pick_latest_tag([{"tag_name": "codeql-bundle-v2.20.0"}, {"tag_name": "v4.39.5"}],
                          ["codeql-bundle-v2.20.0", "v4.39.5", "v4.39.6-rc1"]) == "v4.39.5",
          "actions: non-version tags and suffixed prerelease tags are ignored")
    check(pick_latest_tag([], ["main", "latest"]) is None, "actions: no version-shaped tag at all")

    old = {"root": "root", "nodes": {
        "root": {"inputs": {"nixpkgs": "nixpkgs", "fenix": "fenix", "gone": "gone"}},
        "nixpkgs": {"locked": {"rev": "aaaaaaaaaaaa", "lastModified": 1700000000}},
        "fenix": {"locked": {"rev": "bbbbbbbbbbbb", "lastModified": 1700000000}},
        "gone": {"locked": {"rev": "cccccccccccc"}}}}
    new = json.loads(json.dumps(old))
    new["nodes"]["nixpkgs"]["locked"] = {"rev": "dddddddddddd", "lastModified": 1760000000}
    rows = diff_flake_locks(old, new)
    check([r[0] for r in rows] == ["`nixpkgs`"] and "2025-10-09" in rows[0][2],
          "nix: only the moved input is reported, with its new date")

    for label, rel, pattern, _kind, _ident in PINS:
        try:
            read_pin(rel, pattern)
            check(True, f"pin found, every copy agrees: {label}")
        except (CheckError, OSError) as e:
            check(False, f"pin found, every copy agrees: {label} ({e})")

    body = render([Section("Cargo", rows=[["`x`", "1", "2", "major"]], header=["a", "b", "c", "d"],
                           errors=[]),
                   Section("npm", errors=["registry down"])], "2026-01-01")
    check(body.startswith(MARKER), "report: starts with the tracking marker")
    check("**1** pinned dependenc(ies) behind" in body and "**1** source(s) that could not be checked" in body,
          "report: headline counts updates and unchecked sources")
    check(":x: could not check: registry down" in body, "report: an unchecked source is visible, not dropped")

    print(f"\n{'all ok' if not fails else f'{fails} FAILED'}")
    return 1 if fails else 0


# ------------------------------------------------------------------------ main

def main() -> int:
    if "--self-test" in sys.argv:
        return self_test()
    from datetime import datetime, timezone
    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    only = os.environ.get("DEPS_ONLY", "")
    checks = {"cargo": check_cargo, "nix": check_nix, "actions": check_actions,
              "pins": check_pins, "npm": check_npm}
    sections = []
    for key, fn in checks.items():
        if only and key not in only.split(","):
            continue
        print(f"::group::{key}", flush=True)
        try:
            sections.append(fn())
        except Exception as e:  # noqa: BLE001 - a crashed source is reported, not fatal
            s = Section(key)
            s.errors.append(f"checker crashed: {type(e).__name__}: {e}")
            sections.append(s)
        print("::endgroup::", flush=True)
    body = render(sections, stamp)
    print(body)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as f:
            f.write(body)
    if "--publish" in sys.argv:
        if only:
            # A partial report must not replace the full one in the issue.
            print(f"DEPS_ONLY={only}: partial report, not published")
        else:
            publish(body)
    errors = [e for s in sections for e in s.errors]
    for e in errors:
        print(f"::error::{e}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
