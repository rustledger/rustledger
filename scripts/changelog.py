#!/usr/bin/env python3
"""Changelog fragments: one file per change, folded into CHANGELOG.md later.

Every PR used to add a bullet at the top of a section of CHANGELOG.md, so every
merge made the next open PR conflict there and re-run CI. Instead, a PR adds a
fragment, a file no other PR touches:

    changelog.d/<section-key>/<slug>.md

`<section-key>` names a `### ` section of CHANGELOG.md (see SECTIONS below);
`<slug>` is anything unique: the PR number, the branch name, a short phrase
(letters, digits, `.`, `_`, `-`). The content is exactly the bullet as it will
appear in CHANGELOG.md: one top-level `- **Summary**: prose...` bullet, with
indented continuation lines or sub-bullets if needed.

The maintainer folds the fragments in with `assemble` (in the release PR, see
RELEASING.md, or by hand whenever the pile gets long). Nothing commits to main
on its own.

Usage:
    python3 scripts/changelog.py check            # validate every fragment
    python3 scripts/changelog.py assemble -n      # print the diff, change nothing
    python3 scripts/changelog.py assemble         # fold fragments in, delete them
    python3 scripts/changelog.py notes -o FILE    # render the pending fragments
                                                  # as release notes (run BEFORE
                                                  # assemble, which deletes them)
    python3 scripts/changelog.py gate --base REF  # CI: CHANGELOG.md is edited
                                                  # only by `assemble`
    python3 scripts/changelog.py --self-test
"""

from __future__ import annotations

import argparse
import difflib
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

# Section key (the fragment's directory) -> the CHANGELOG.md heading it goes
# under. Adding a section means adding the heading to CHANGELOG.md and a row
# here; `check` fails on a key whose heading is missing.
SECTIONS: dict[str, str] = {
    "breaking": "### Breaking",
    "added": "### Added",
    "fixed": "### Fixed",
    "performance": "### Performance",
    "plugins": "### Plugins",
    "importing": "### Importing & Ingestion",
    "ledger-tools": "### Ledger Tools",
    "testing": "### Testing & Engineering Quality",
    "formal-verification": "### Formal Verification",
}

FRAGMENT_DIR = "changelog.d"
CHANGELOG = "CHANGELOG.md"
# Files in changelog.d/ itself that are not fragments.
NON_FRAGMENTS = {"README.md"}

# The order sections appear in in release notes: what a user must act on first,
# then what they gain, then the rest in SECTIONS order.
NOTES_FIRST = ("breaking", "added", "fixed", "performance")
SLUG_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*\.md$")


@dataclass
class Fragment:
    path: Path  # relative to the repo root
    key: str
    text: str  # stripped of trailing whitespace, no final newline


# ---------------------------------------------------------------------------
# Validation
# ---------------------------------------------------------------------------


def validate_text(text: str) -> list[str]:
    """Problems with a fragment's content (empty list when it is fine).

    >>> validate_text("- **X**: fixed.\\n  - detail\\n")
    []
    >>> validate_text("")
    ['is empty']
    >>> validate_text("**X**: no bullet")
    ['must start with a top-level "- " bullet']
    >>> validate_text("- one\\n- two")
    ['holds 2 top-level bullets (line 2); a fragment is exactly one']
    >>> validate_text("- one\\nnot indented")
    ['line 2 is neither indented nor a bullet; continuation lines must be indented']
    """
    if not text.strip():
        return ["is empty"]
    lines = text.rstrip().split("\n")
    if not lines[0].startswith("- "):
        return ['must start with a top-level "- " bullet']
    problems = []
    for n, line in enumerate(lines[1:], start=2):
        if not line.strip() or line[0] in " \t":
            continue
        if line.startswith(("- ", "* ", "+ ")):
            problems.append(
                f"holds 2 top-level bullets (line {n}); a fragment is exactly one"
            )
        else:
            problems.append(
                f"line {n} is neither indented nor a bullet; "
                "continuation lines must be indented"
            )
        break
    return problems


def collect(root: Path) -> tuple[list[Fragment], list[str]]:
    """Every fragment under `root`/changelog.d, and the problems found."""
    frag_root = root / FRAGMENT_DIR
    fragments: list[Fragment] = []
    problems: list[str] = []
    if not frag_root.is_dir():
        return fragments, problems
    headings = set()
    changelog = root / CHANGELOG
    if changelog.is_file():
        headings = {l.rstrip() for l in changelog.read_text("utf-8").split("\n")}
    for path in sorted(p for p in frag_root.rglob("*") if p.is_file()):
        rel = path.relative_to(root)
        parts = path.relative_to(frag_root).parts
        if len(parts) == 1 and parts[0] in NON_FRAGMENTS:
            continue
        if len(parts) != 2:
            problems.append(
                f"{rel}: not at {FRAGMENT_DIR}/<section-key>/<slug>.md"
            )
            continue
        key, name = parts
        if key not in SECTIONS:
            problems.append(
                f"{rel}: unknown section key {key!r}; use one of: "
                + ", ".join(SECTIONS)
            )
            continue
        if SECTIONS[key] not in headings:
            problems.append(
                f"{rel}: {CHANGELOG} has no {SECTIONS[key]!r} heading"
            )
            continue
        if not SLUG_RE.match(name):
            problems.append(
                f"{rel}: file name must match {SLUG_RE.pattern} "
                "(letters, digits, '.', '_', '-', ending in .md)"
            )
            continue
        try:
            text = path.read_text("utf-8")
        except UnicodeDecodeError:
            problems.append(f"{rel}: is not UTF-8")
            continue
        text = text.replace("\r\n", "\n")
        bad = validate_text(text)
        if bad:
            problems.extend(f"{rel}: {p}" for p in bad)
            continue
        text = "\n".join(l.rstrip() for l in text.rstrip().split("\n"))
        fragments.append(Fragment(rel, key, text))
    return fragments, problems


# ---------------------------------------------------------------------------
# Assembly
# ---------------------------------------------------------------------------


def git_added_time(root: Path, rel: Path) -> float | None:
    """Commit time of the commit that added `rel`, or None if uncommitted."""
    try:
        out = subprocess.run(
            ["git", "log", "--diff-filter=A", "--format=%ct", "-1", "--", str(rel)],
            cwd=root,
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    return float(out) if out else None


def order(
    fragments: list[Fragment], added: Callable[[Path], float | None]
) -> list[Fragment]:
    """Newest first: by the time the fragment was committed, an uncommitted
    fragment counting as newest; ties (and no git) fall back to the file name.

    >>> f = lambda n: Fragment(Path(n), "fixed", "- " + n)
    >>> times = {"a.md": 1.0, "b.md": 3.0, "c.md": None, "d.md": 3.0}
    >>> [x.path.name for x in order([f(n) for n in times], lambda p: times[p.name])]
    ['c.md', 'b.md', 'd.md', 'a.md']
    """
    now = time.time() + 1e9

    def key(fr: Fragment) -> tuple[float, str]:
        t = added(fr.path)
        return (-(now if t is None else t), str(fr.path))

    return sorted(fragments, key=key)


def insert(changelog: str, by_key: dict[str, list[Fragment]]) -> str:
    """CHANGELOG text with each section's fragments (already newest first)
    inserted above its first entry.

    Entries in a section are separated the way that section already separates
    its first two entries (a blank line, or none; with fewer than two, as its
    heading is separated from what follows), so the file keeps the shape it has
    today; CHANGELOG.md is excluded from mdformat, so nothing
    normalizes it afterwards.

    >>> log = "# C\\n\\n### Fixed\\n- old 1\\n- old 2\\n\\n### Added\\n\\n- a1\\n\\n- a2\\n"
    >>> frag = lambda k, t: Fragment(Path(t), k, t)
    >>> print(insert(log, {"fixed": [frag("fixed", "- new")],
    ...                    "added": [frag("added", "- n1"), frag("added", "- n2\\n  - sub")]}), end="")
    # C
    <BLANKLINE>
    ### Fixed
    - new
    - old 1
    - old 2
    <BLANKLINE>
    ### Added
    <BLANKLINE>
    - n1
    <BLANKLINE>
    - n2
      - sub
    <BLANKLINE>
    - a1
    <BLANKLINE>
    - a2
    """
    lines = changelog.split("\n")
    for key, frags in by_key.items():
        if not frags:
            continue
        heading = SECTIONS[key]
        try:
            h = next(i for i, l in enumerate(lines) if l.rstrip() == heading)
        except StopIteration:
            raise SystemExit(f"{CHANGELOG} has no {heading!r} heading") from None
        end = next(
            (i for i in range(h + 1, len(lines)) if lines[i].startswith("#")),
            len(lines),
        )
        bullets = [i for i in range(h + 1, end) if lines[i].startswith("- ")]
        first = next((i for i in range(h + 1, end) if lines[i].strip()), None)
        if len(bullets) >= 2:
            loose = lines[bullets[1] - 1].strip() == ""
        else:  # one entry or none: follow the gap under the heading
            loose = first is None or first > h + 1
        block: list[str] = []
        for fr in frags:
            block += fr.text.split("\n")
            if loose:
                block.append("")
        if first is None:
            # Empty section: blank line after the heading, one before the next.
            if block and block[-1] != "":
                block.append("")
            lines[h + 1 : end] = [""] + block
            continue
        if not loose and lines[first].startswith("- "):
            pass  # tight list: the next entry follows directly
        elif block[-1] != "":
            block.append("")
        lines[first:first] = block
    return "\n".join(lines)


def assemble(root: Path, dry_run: bool, added=None) -> int:
    fragments, problems = collect(root)
    if problems:
        print("\n".join(problems), file=sys.stderr)
        print("assemble: fix the fragments above first (see `check`)", file=sys.stderr)
        return 1
    if not fragments:
        print("assemble: no fragments to assemble")
        return 0
    added = added or (lambda rel: git_added_time(root, rel))
    by_key: dict[str, list[Fragment]] = {k: [] for k in SECTIONS}
    for fr in order(fragments, added):
        by_key[fr.key].append(fr)
    path = root / CHANGELOG
    old = path.read_text("utf-8")
    new = insert(old, by_key)
    if dry_run:
        sys.stdout.writelines(
            difflib.unified_diff(
                old.splitlines(True), new.splitlines(True), CHANGELOG, CHANGELOG
            )
        )
        print(f"\nassemble (dry run): would fold in {len(fragments)} fragment(s)")
        return 0
    path.write_text(new, "utf-8")
    for fr in fragments:
        (root / fr.path).unlink()
    for key in SECTIONS:
        d = root / FRAGMENT_DIR / key
        if d.is_dir() and not any(d.iterdir()):
            d.rmdir()
    print(f"assemble: folded {len(fragments)} fragment(s) into {CHANGELOG}")
    return 0


# ---------------------------------------------------------------------------
# Release notes: the pending fragments, rendered for a GitHub release body
# ---------------------------------------------------------------------------


def notes_order() -> list[str]:
    """Section keys in release-notes order.

    >>> notes_order()[:5]
    ['breaking', 'added', 'fixed', 'performance', 'plugins']
    >>> sorted(notes_order()) == sorted(SECTIONS)
    True
    """
    return list(NOTES_FIRST) + [k for k in SECTIONS if k not in NOTES_FIRST]


def render_notes(fragments: list[Fragment], added) -> str:
    """Markdown release notes: one `## ` heading per non-empty section, in
    `notes_order`, each section's fragments newest first (the order `assemble`
    gives CHANGELOG.md), separated by blank lines.

    >>> frag = lambda k, n: Fragment(Path(n), k, "- **" + n + "**: x.")
    >>> times = {"f1": 1.0, "f2": 2.0, "b": 0.5, "t": 3.0}
    >>> fr = [frag("fixed", "f1"), frag("testing", "t"), frag("breaking", "b"), frag("fixed", "f2")]
    >>> print(render_notes(fr, lambda p: times[p.name]), end="")
    ## Breaking
    <BLANKLINE>
    - **b**: x.
    <BLANKLINE>
    ## Fixed
    <BLANKLINE>
    - **f2**: x.
    <BLANKLINE>
    - **f1**: x.
    <BLANKLINE>
    ## Testing & Engineering Quality
    <BLANKLINE>
    - **t**: x.
    >>> render_notes([], lambda p: None)
    ''
    """
    by_key: dict[str, list[Fragment]] = {k: [] for k in SECTIONS}
    for fr in order(fragments, added):
        by_key[fr.key].append(fr)
    blocks = []
    for key in notes_order():
        if by_key[key]:
            title = SECTIONS[key].removeprefix("### ")
            blocks.append(f"## {title}\n\n" + "\n\n".join(f.text for f in by_key[key]))
    return "\n\n".join(blocks) + "\n" if blocks else ""


def notes(root: Path, out: Path | None, added=None) -> int:
    """Write the release notes for the pending fragments to `out` (stdout if
    None). Read-only: unlike `assemble`, it deletes nothing, so the release PR
    runs it first and `assemble` after."""
    fragments, problems = collect(root)
    if problems:
        print("\n".join(problems), file=sys.stderr)
        print("notes: fix the fragments above first (see `check`)", file=sys.stderr)
        return 1
    if not fragments:
        print("notes: no fragments pending; nothing to render", file=sys.stderr)
        return 1
    added = added or (lambda rel: git_added_time(root, rel))
    text = render_notes(fragments, added)
    if out is None:
        sys.stdout.write(text)
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, "utf-8")
        print(f"notes: rendered {len(fragments)} fragment(s) to {out}", file=sys.stderr)
    return 0


# ---------------------------------------------------------------------------
# CI gate: CHANGELOG.md changes only through `assemble`
# ---------------------------------------------------------------------------


def gate_verdict(name_status: list[tuple[str, str]]) -> str | None:
    """Error message when a change edits CHANGELOG.md without deleting a
    fragment (so not through `assemble`), else None.

    >>> gate_verdict([("A", "changelog.d/fixed/1.md"), ("M", "src/x.rs")])
    >>> gate_verdict([("M", "CHANGELOG.md"), ("D", "changelog.d/fixed/1.md")])
    >>> gate_verdict([("M", "CHANGELOG.md")]) is not None
    True
    >>> gate_verdict([("M", "CHANGELOG.md"), ("D", "changelog.d/README.md")]) is not None
    True
    """
    touched = any(p == CHANGELOG for _, p in name_status)
    if not touched:
        return None
    deleted = any(
        s.startswith("D")
        and p.startswith(FRAGMENT_DIR + "/")
        and Path(p).name not in NON_FRAGMENTS
        and len(Path(p).parts) == 3
        for s, p in name_status
    )
    if deleted:
        return None
    return (
        f"This change edits {CHANGELOG} directly. Add a fragment instead:\n"
        f"  {FRAGMENT_DIR}/<section-key>/<slug>.md  (section keys: "
        + ", ".join(SECTIONS)
        + ")\n"
        f"holding the bullet exactly as it would appear in {CHANGELOG}; see "
        f"{FRAGMENT_DIR}/README.md.\n"
        f"Only `scripts/changelog.py assemble` edits {CHANGELOG} (it deletes the "
        "fragments it folds in, which is what this check looks for).\n"
        "A deliberate direct edit (fixing an old entry, the header note) needs "
        "the `changelog-direct` label on the PR."
    )


def gate(root: Path, base: str) -> int:
    out = subprocess.run(
        ["git", "diff", "--no-renames", "--name-status", base, "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    pairs = []
    for line in out.splitlines():
        status, _, path = line.partition("\t")
        pairs.append((status, path))
    msg = gate_verdict(pairs)
    if msg:
        print(msg, file=sys.stderr)
        return 1
    print(f"gate: {CHANGELOG} untouched, or edited by `assemble`. OK.")
    return 0


def check(root: Path) -> int:
    fragments, problems = collect(root)
    if problems:
        print("\n".join(problems), file=sys.stderr)
        print(f"check: {len(problems)} problem(s); see {FRAGMENT_DIR}/README.md",
              file=sys.stderr)
        return 1
    print(f"check: {len(fragments)} fragment(s), all valid. OK.")
    return 0


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------


def self_test() -> int:
    import doctest

    failed, _ = doctest.testmod(sys.modules[__name__])
    failures = []

    def expect(cond: bool, what: str) -> None:
        if not cond:
            failures.append(what)

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        log = (
            "# Changelog\n\nNote.\n\n### Breaking\n\n- **b1**: x.\n\n- **b2**: y.\n"
            "\n### Fixed\n- **f1**: x.\n- **f2**: y.\n\n### Performance\n"
            "- **p1**: x.\n  - sub\n\n**Overall:** prose.\n"
        )
        (root / CHANGELOG).write_text(log)
        for key in SECTIONS:
            if SECTIONS[key] not in log:
                (root / CHANGELOG).write_text(
                    (root / CHANGELOG).read_text() + f"\n{SECTIONS[key]}\n"
                )
        fd = root / FRAGMENT_DIR
        (fd / "fixed").mkdir(parents=True)
        (fd / "performance").mkdir()
        (fd / "README.md").write_text("# not a fragment\n")
        (fd / "fixed" / "3001.md").write_text("- **f-new**: z.\n")
        (fd / "fixed" / "3000.md").write_text("- **f-older**: z.\n")
        (fd / "performance" / "fast.md").write_text("- **p-new**: z.\n  - sub\n\n")
        expect(check(root) == 0, "check accepts valid fragments")
        before = (root / CHANGELOG).read_text()
        times = {"3000.md": 10.0, "3001.md": 20.0, "fast.md": 5.0}
        added = lambda rel: times[rel.name]  # noqa: E731
        out = root / "notes" / "v1.0.0.md"
        expect(notes(root, out, added) == 0, "notes succeeds")
        expect(
            out.read_text()
            == "## Fixed\n\n- **f-new**: z.\n\n- **f-older**: z.\n\n"
            "## Performance\n\n- **p-new**: z.\n  - sub\n",
            f"notes renders sections in order, newest first: {out.read_text()!r}",
        )
        expect((fd / "fixed" / "3001.md").exists(), "notes deletes nothing")
        expect((root / CHANGELOG).read_text() == before, "notes leaves CHANGELOG.md alone")
        expect(assemble(root, True, added) == 0, "dry run succeeds")
        expect((root / CHANGELOG).read_text() == before, "dry run changes nothing")
        expect(assemble(root, False, added) == 0, "assemble succeeds")
        after = (root / CHANGELOG).read_text()
        expect(
            "### Fixed\n- **f-new**: z.\n- **f-older**: z.\n- **f1**: x.\n" in after,
            "tight section: newest first, no blank lines",
        )
        expect(
            "### Performance\n- **p-new**: z.\n  - sub\n- **p1**: x.\n" in after,
            "sub-bullets kept; trailing blank lines dropped",
        )
        expect("### Breaking\n\n- **b1**" in after, "untouched section unchanged")
        expect(not (fd / "fixed").exists(), "emptied section dir removed")
        expect((fd / "README.md").exists(), "README kept")
        expect(assemble(root, False, added) == 0, "nothing to do is not an error")
        expect(notes(root, None, added) == 1, "notes with nothing pending fails")
        expect((root / CHANGELOG).read_text() == after, "second assemble is a no-op")

        # check rejects each kind of bad fragment.
        bad = {
            "nosuch/x.md": "- **x**: y.\n",
            "fixed/Bad Name.md": "- **x**: y.\n",
            "fixed/empty.md": "\n",
            "fixed/nobullet.md": "**x**: y.\n",
            "fixed/two.md": "- a\n- b\n",
            "fixed/deep/x.md": "- a\n",
            "stray.md": "- a\n",
        }
        for rel, text in bad.items():
            p = fd / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
            _, problems = collect(root)
            expect(len(problems) == 1, f"check reports exactly one problem for {rel}: {problems}")
            p.unlink()
        expect(check(root) == 0, "clean again after removing bad fragments")

    if failed:
        failures.append(f"{failed} doctest(s) failed")
    for f in failures:
        print(f"self-test FAIL: {f}", file=sys.stderr)
    print("self-test: ok" if not failures else f"self-test: {len(failures)} failure(s)")
    return 1 if failures else 0


def main(argv: list[str]) -> int:
    if "--self-test" in argv:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="repository root (default: this script's repository)",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check", help="validate every fragment")
    a = sub.add_parser("assemble", help="fold fragments into CHANGELOG.md, delete them")
    a.add_argument("-n", "--dry-run", action="store_true", help="print the diff only")
    nt = sub.add_parser(
        "notes", help="render pending fragments as release notes (before assemble)"
    )
    nt.add_argument("-o", "--output", type=Path, help="write here instead of stdout")
    g = sub.add_parser("gate", help="fail if CHANGELOG.md changed without assemble")
    g.add_argument("--base", required=True, help="git ref to diff HEAD against")
    args = ap.parse_args(argv)
    root = args.root
    if args.cmd == "check":
        return check(root)
    if args.cmd == "assemble":
        return assemble(root, args.dry_run)
    if args.cmd == "notes":
        return notes(root, args.output)
    return gate(root, args.base)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
