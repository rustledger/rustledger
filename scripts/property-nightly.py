#!/usr/bin/env python3
"""Run every property test deep, and report what fails (property-nightly.yml).

A property test that runs a few hundred random cases per PR catches a bug
that only some inputs trigger on some runs and not others: #3296's formatter
regression failed `test_lsp_formatting_keeps_meaning_on_broken_ledgers` about
one run in three, passed on the PR's own CI, and only showed up afterwards.
This runs each property with its default case count multiplied, every night,
on Linux and Windows, and turns a failure into the seed and minimal input a
human needs to commit with the fix.

  run     ONE platform: run the property-test targets with
          RLEDGER_PROPTEST_MULTIPLIER, then write summary.json, the logs, and
          every new or changed proptest-regressions file under --out.
  report  ALL platforms: read each run's summary.json, print the report and,
          with --publish, write it to the ONE tracking issue. Exits non-zero
          if any platform failed or left no summary.

Nothing about what to run is hardcoded. The targets and the files expected
to run are DERIVED from which sources call `rustledger_proptest::config!(`, the
macro every property test must use (a drift guard in rustledger-proptest
enforces that), so a new property test is picked up without editing this.

Fails loudly rather than passing vacuously: each configured property appends
its source file and case count to RLEDGER_PROPTEST_RECORD, and a source that
recorded fewer runs than it has `config!(` calls, or a case count that is not
its default times the multiplier, fails the run as surely as a red test.

Pure stdlib.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = "rustledger/rustledger"
ISSUE_TITLE = "Property tests: nightly deep run failed"
MARKER = "<!-- property-nightly -->"
MACRO = "rustledger_proptest::config!("
SUPPORT_CRATE = "rustledger-proptest"
# Longest minimal input quoted in the issue; the artifact has all of it.
MAX_INPUT = 3000


# ------------------------------------------------------------------ discovery

def property_sources(root: Path) -> dict[str, int]:
    """Workspace-relative path -> number of `config!(` calls, for every source
    that configures a property test (the support crate's own tests aside)."""
    out: dict[str, int] = {}
    for path in sorted((root / "crates").rglob("*.rs")):
        rel = path.relative_to(root).as_posix()
        parts = rel.split("/")
        if parts[1] == SUPPORT_CRATE or "fuzz" in parts or "target" in parts:
            continue
        n = path.read_text(encoding="utf-8").count(MACRO)
        if n:
            out[rel] = n
    return out


def targets(sources: dict[str, int]) -> dict[str, list[str]]:
    """crate -> the cargo test target arguments that run its property tests.

    A `src/` property is a unit test of the library (`--lib`); a property in
    `tests/<name>.rs` is the integration test `<name>`. A source deeper under
    `tests/` is a module of some test binary that cannot be named from its
    path, so it is refused rather than silently not run.
    """
    out: dict[str, list[str]] = {}
    for rel in sources:
        _, crate, kind, *rest = rel.split("/")
        args = out.setdefault(crate, [])
        if kind == "src":
            arg = ["--lib"]
        elif kind == "tests" and len(rest) == 1:
            arg = ["--test", rest[0].removesuffix(".rs")]
        else:
            raise SystemExit(f"{rel}: cannot tell which test target runs it")
        if arg[0] == "--lib" and "--lib" in args:
            continue
        args.extend(arg)
    return out


# ------------------------------------------------------------------- parsing

def read_record(text: str) -> dict[str, list[tuple[int, int]]]:
    """RLEDGER_PROPTEST_RECORD lines -> source -> [(default, cases)]."""
    out: dict[str, list[tuple[int, int]]] = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        src, default, cases = line.split("\t")
        out.setdefault(src.replace("\\", "/"), []).append((int(default), int(cases)))
    return out


def coverage_problems(
    sources: dict[str, int], record: dict[str, list[tuple[int, int]]], multiplier: int
) -> list[str]:
    """Every property source ran, each run at its default times the multiplier."""
    problems = []
    for src, calls in sources.items():
        runs = record.get(src, [])
        if len(runs) < calls:
            problems.append(
                f"`{src}`: {len(runs)} propert(ies) configured, expected at least {calls} "
                "(a property that never started ran zero cases)"
            )
        for default, cases in runs:
            if cases != default * multiplier:
                problems.append(f"`{src}`: ran {cases} cases, expected {default} x {multiplier}")
    if not record:
        problems.append("no property recorded anything: RLEDGER_PROPTEST_RECORD was never written")
    return problems


_SECTION = re.compile(r"^---- (\S+) stdout ----$")
_ANSI = re.compile(r"\x1b\[[0-9;]*m")
# cargo's own stderr, which lands in the middle of a test's output when the two
# streams share a pipe (it did in the #3298 log the self-test quotes).
_CARGO_NOISE = re.compile(r"^error: test failed, to rerun pass ")
_END_INPUT = re.compile(r"^\s*(successes:|local rejects:|global rejects:|note: |----|failures:$)")


def failures(log: str) -> list[dict[str, str]]:
    """Each failed test in a `cargo test` log: name, message, minimal input,
    the seed line proptest asked to be committed, and its file."""
    out = []
    lines = [_ANSI.sub("", line) for line in log.splitlines()]
    lines = [line for line in lines if not _CARGO_NOISE.match(line)]
    i, binary = 0, ""
    while i < len(lines):
        m = _SECTION.match(lines[i])
        if not m:
            if lines[i].strip().startswith("Running "):
                binary = lines[i].strip().removeprefix("Running ")
            i += 1
            continue
        j = i + 1
        while j < len(lines) and not _SECTION.match(lines[j]) and lines[j] != "failures:":
            j += 1
        body = lines[i + 1 : j]
        text = "\n".join(body).strip()
        entry = {"test": m.group(1), "binary": binary, "message": text, "input": "", "seed": "",
                 "file": ""}
        for k, line in enumerate(body):
            if "minimal failing input:" in line and not entry["input"]:
                grab = [line.split("minimal failing input:", 1)[1].strip()]
                for nxt in body[k + 1 :]:
                    if _END_INPUT.match(nxt) or nxt.startswith("proptest: "):
                        break
                    grab.append(nxt)
                entry["input"] = "\n".join(grab).strip()
            if line.startswith("proptest: Saving this and future failures in "):
                entry["file"] = line.removeprefix("proptest: Saving this and future failures in ").strip()
            if line.startswith("cc ") and not entry["seed"]:
                entry["seed"] = line.strip()
        out.append(entry)
        i = j
    return out


def binaries_without_result(log: str) -> list[str]:
    """Test binaries that started but never printed a `test result:` line:
    a crash (stack overflow, abort) that takes the whole binary down."""
    missing, current = [], None
    for line in log.splitlines():
        s = line.strip()
        if s.startswith("Running "):
            if current:
                missing.append(current)
            current = s.removeprefix("Running ")
        elif s.startswith("test result:"):
            current = None
    if current:
        missing.append(current)
    return missing


# ----------------------------------------------------------------------- run

def git_changed_regressions(root: Path) -> list[str]:
    p = subprocess.run(
        ["git", "status", "--porcelain", "--untracked-files=all", "--", "crates"],
        cwd=root, capture_output=True, text=True, check=True,
    )
    out = []
    for line in p.stdout.splitlines():
        path = line[3:].strip()
        if "/proptest-regressions/" in path:
            out.append(path)
    return out


def run(root: Path, out: Path, multiplier: int, cargo_args: list[str], plant: bool) -> int:
    out.mkdir(parents=True, exist_ok=True)
    (out / "logs").mkdir(exist_ok=True)
    planted = root / "crates" / SUPPORT_CRATE / "tests" / "planted_failure.rs"
    sources = property_sources(root)
    plan = targets(sources)
    if plant:
        # A property that always fails, run through exactly the same path as
        # the real ones, so a dispatch can prove the failure reaches the
        # artifact and the issue. Never committed; written here only.
        planted.write_text(
            "//! Written by property-nightly.py --plant. Not a real test.\n"
            "use proptest::prelude::*;\n"
            "proptest! {\n"
            f"    #![proptest_config({MACRO}16))]\n"
            "    #[test]\n"
            "    fn test_planted_failure_is_reported(n in 1000u32..) {\n"
            "        prop_assert!(n < 1000, \"planted failure: {} >= 1000\", n);\n"
            "    }\n"
            "}\n",
            encoding="utf-8",
        )
        rel = planted.relative_to(root).as_posix()
        sources[rel] = 1
        plan[SUPPORT_CRATE] = ["--test", "planted_failure"]
    record = out / "record.tsv"
    record.write_text("", encoding="utf-8")
    env = dict(os.environ, RLEDGER_PROPTEST_MULTIPLIER=str(multiplier),
               RLEDGER_PROPTEST_RECORD=str(record))
    env.pop("PROPTEST_CASES", None)  # it would override the multiplier
    env["CARGO_TERM_COLOR"] = "never"  # plain logs, for parsing and the artifact

    crates, failed, crashed = [], [], []
    try:
        for crate, args in sorted(plan.items()):
            cmd = ["cargo", "test", "--locked", "-p", crate, *cargo_args, *args, "--no-fail-fast"]
            print(f"::group::{crate}: {' '.join(cmd)}", flush=True)
            start = time.monotonic()
            log_path = out / "logs" / f"{crate}.log"
            with open(log_path, "w", encoding="utf-8") as log:
                # cargo and the tests write UTF-8. Decoding with the locale's
                # encoding (cp1252 on Windows) turned a non-ASCII byte into
                # U+FFFD, which the cp1252 console then refused to print: the
                # Windows deep run crashed with UnicodeEncodeError (#3343).
                proc = subprocess.Popen(cmd, cwd=root, env=env, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, encoding="utf-8",
                                        errors="replace")
                assert proc.stdout is not None
                for line in proc.stdout:
                    sys.stdout.write(line)
                    log.write(line)
                rc = proc.wait()
            secs = round(time.monotonic() - start)
            print("::endgroup::", flush=True)
            text = log_path.read_text(encoding="utf-8")
            found = failures(text)
            for f in found:
                f["crate"] = crate
                f["command"] = repro(crate, cargo_args, f["binary"], f["test"], multiplier)
            failed.extend(found)
            dead = binaries_without_result(text)
            crashed.extend(f"{crate}: {b}" for b in dead)
            if rc != 0 and not found and not dead:
                crashed.append(f"{crate}: cargo exited {rc} with no failing test (build error?)")
            crates.append({"crate": crate, "args": args, "rc": rc, "seconds": secs})
    finally:
        if plant:
            planted.unlink(missing_ok=True)

    problems = coverage_problems(sources, read_record(record.read_text(encoding="utf-8")), multiplier)
    changed = git_changed_regressions(root)
    for rel in changed:
        dst = out / "regressions" / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if (root / rel).is_file():
            shutil.copy2(root / rel, dst)
    summary = {
        "platform": os.environ.get("RUNNER_OS") or sys.platform,
        "multiplier": multiplier,
        "planted": plant,
        "crates": crates,
        "failures": failed,
        "crashed": crashed,
        "coverage": problems,
        "regression_files": changed,
        "seconds": sum(c["seconds"] for c in crates),
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(render([summary], run_url=os.environ.get("RUN_URL", "")))
    return 1 if (failed or crashed or problems) else 0


def target_of(binary: str) -> list[str]:
    """The cargo target arguments for a `Running ...` binary description."""
    m = re.match(r"tests[/\\](\S+)\.rs ", binary)
    if m:
        return ["--test", m.group(1)]
    return ["--lib"] if binary.startswith("unittests src") else []


def repro(crate: str, cargo_args: list[str], binary: str, test: str, multiplier: int) -> str:
    args = " ".join([*cargo_args, *target_of(binary)])
    return (f"RLEDGER_PROPTEST_MULTIPLIER={multiplier} cargo test -p {crate} "
            f"{args} -- {test} --exact")


# -------------------------------------------------------------------- report

def render(summaries: list[dict], run_url: str = "", missing: list[str] | None = None) -> str:
    bad = [s for s in summaries if s["failures"] or s["crashed"] or s["coverage"]]
    missing = missing or []
    lines = [MARKER, ""]
    if any(s.get("planted") for s in summaries):
        lines += [("> **Planted self-test** (`workflow_dispatch` with `plant_failure`): the "
                   "failure below was injected on purpose to prove this report works. Close "
                   "this issue."), ""]
    head = "passed" if not bad and not missing else "FAILED"
    lines.append(f"## Property tests, deep run: {head}")
    if run_url:
        lines.append(f"Run: {run_url}")
    lines.append("")
    for s in summaries:
        mark = ":x:" if s in bad else ":white_check_mark:"
        lines.append(f"- {mark} **{s['platform']}**: x{s['multiplier']} cases, "
                     f"{len(s['crates'])} crate(s), {s['seconds'] // 60} min")
    for m in missing:
        lines.append(f"- :x: **{m}**: produced no summary (cancelled, timed out, or crashed "
                     "before reporting); see the run")
    for s in bad:
        for f in s["failures"]:
            lines += ["", f"### `{f['test']}` ({f['crate']}, {s['platform']})", ""]
            if f["input"]:
                text = f["input"]
                if len(text) > MAX_INPUT:
                    text = text[:MAX_INPUT] + "\n... (truncated; full input in the run's artifact)"
                lines += ["Minimal failing input:", "", "```", text, "```", ""]
            else:
                msg = f["message"][-MAX_INPUT:]
                lines += ["Output:", "", "```", msg, "```", ""]
            lines += ["Reproduce:", "", "```sh", f["command"], "```"]
            if f["seed"]:
                lines += ["", f"Or commit this seed to `{rel_file(f['file'])}` (it is in the run's "
                          "`proptest-regressions` artifact) and run the test plainly: it replays "
                          "first on every run from then on.", "", "```", f["seed"], "```"]
        if s["crashed"]:
            lines += ["", f"### Crashed or did not report ({s['platform']})", ""]
            lines += [f"- {c}" for c in s["crashed"]]
        if s["coverage"]:
            lines += ["", f"### Did not run as configured ({s['platform']})", ""]
            lines += [f"- {c}" for c in s["coverage"]]
    lines += ["", "---", "", ("Written by `.github/workflows/property-nightly.yml` "
                                 "(`scripts/property-nightly.py`). Updated in place by every failing run; "
                                 "close it once fixed and the seeds are committed.")]
    return "\n".join(lines) + "\n"


def rel_file(path: str) -> str:
    p = path.replace("\\", "/")
    i = p.find("crates/")
    return p[i:] if i >= 0 else p


def tracking_issue() -> dict | None:
    p = subprocess.run(
        ["gh", "issue", "list", "--repo", REPO, "--state", "open", "--search", ISSUE_TITLE,
         "--json", "number,body", "--limit", "20"],
        capture_output=True, text=True, check=False, timeout=60,
    )
    if p.returncode != 0:
        raise SystemExit(f"gh issue list: {p.stderr.strip()}")
    found = [i for i in json.loads(p.stdout) if MARKER in (i.get("body") or "")]
    return found[0] if found else None


def publish(body: str) -> None:
    issue = tracking_issue()
    with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False, encoding="utf-8") as f:
        f.write(body)
    try:
        if issue:
            cmd = ["gh", "issue", "edit", str(issue["number"]), "--repo", REPO, "--body-file", f.name]
        else:
            cmd = ["gh", "issue", "create", "--repo", REPO, "--title", ISSUE_TITLE,
                   "--body-file", f.name]
        p = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=60)
        if p.returncode != 0:
            raise SystemExit(f"{' '.join(cmd[:3])}: {p.stderr.strip()}")
        print(p.stdout.strip() or f"updated #{issue['number']}")
    finally:
        os.unlink(f.name)


def report(dirs: list[Path], expect: list[str], do_publish: bool) -> int:
    summaries, missing = [], []
    for name, d in zip(expect, dirs):
        path = d / "summary.json"
        if path.is_file():
            summaries.append(json.loads(path.read_text(encoding="utf-8")))
        else:
            missing.append(name)
    body = render(summaries, run_url=os.environ.get("RUN_URL", ""), missing=missing)
    print(body)
    step = os.environ.get("GITHUB_STEP_SUMMARY")
    if step:
        with open(step, "a", encoding="utf-8") as f:
            f.write(body)
    failed = missing or any(s["failures"] or s["crashed"] or s["coverage"] for s in summaries)
    if failed and do_publish:
        publish(body)
    return 1 if failed else 0


# ----------------------------------------------------------------- self-test

# The real failure that motivated this (#3298's CI, macOS leg), as cargo
# printed it, cargo's own error line landing inside the minimal input; plus a
# binary that died without reporting.
LOG = r"""
     Running tests/format_surface_parity.rs (target/debug/deps/format_surface_parity-1)

running 2 tests
test test_lsp_formatting_keeps_meaning_on_broken_ledgers ... FAILED
test test_lsp_formatting_matches_cli_on_generated_ledgers ... ok

failures:

---- test_lsp_formatting_keeps_meaning_on_broken_ledgers stdout ----
proptest: Saving this and future failures in /w/crates/rustledger-lsp/proptest-regressions/tests/format_surface_parity.txt
proptest: If this test was run on a CI system, you may wish to add the following line to your copy of the file.
cc 0123abcd # shrinks to ("\u{feff}; a comment\n", Index(3243498908984121134), "  \tbad posting 1 USD USD")

thread 'ledger-property' (15588) panicked at crates/rustledger-lsp/tests/../../rustledger-parser/tests/format_roundtrip_common/ledger_gen.rs:489:17:
Test failed: textDocument/formatting (surface cleanup) changed what the file means.
minimal failing input: (
    "\u{feff}; a comment\n2000-01-01 * \"\"\n  Assets:Bank:Checking\n",
    Index(
\x1b[1m\x1b[91merror\x1b[0m: test failed, to rerun pass `-p rustledger-lsp --test format_surface_parity`
        3243498908984121134,
    ),
    "  \tbad posting 1 USD USD",
)
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    test_lsp_formatting_keeps_meaning_on_broken_ledgers

test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 170.53s

     Running tests/crashes.rs (target/debug/deps/crashes-2)

running 1 test

thread 'main' has overflowed its stack
"""
LOG = LOG.replace(r"\x1b", "\x1b")  # the raw string spells the escapes out


def self_test() -> int:
    fails = 0

    def check(cond: bool, what: str) -> None:
        nonlocal fails
        print(f"{'ok  ' if cond else 'FAIL'} {what}")
        fails += 0 if cond else 1

    got = failures(LOG)
    check(len(got) == 1 and got[0]["test"] == "test_lsp_formatting_keeps_meaning_on_broken_ledgers",
          "failures: the one failing test is found")
    check(got[0]["input"] == (
        '(\n    "\\u{feff}; a comment\\n2000-01-01 * \\"\\"\\n  Assets:Bank:Checking\\n",\n'
        '    Index(\n        3243498908984121134,\n    ),\n    "  \\tbad posting 1 USD USD",\n)'),
          "failures: the whole multi-line minimal input, without cargo's interleaved error line")
    check(got[0]["seed"].startswith("cc 0123abcd"), "failures: the seed line to commit")
    check(repro("rustledger-lsp", ["--all-features"], got[0]["binary"], got[0]["test"], 20) ==
          "RLEDGER_PROPTEST_MULTIPLIER=20 cargo test -p rustledger-lsp --all-features "
          "--test format_surface_parity -- test_lsp_formatting_keeps_meaning_on_broken_ledgers --exact",
          "repro: names the one test binary the failure came from")
    check(target_of("unittests src/lib.rs (target/debug/deps/x-1)") == ["--lib"],
          "repro: a unit test runs with --lib")
    check(rel_file(got[0]["file"]) == "crates/rustledger-lsp/proptest-regressions/tests/format_surface_parity.txt",
          "failures: the regression file, workspace-relative")
    check(binaries_without_result(LOG) == ["tests/crashes.rs (target/debug/deps/crashes-2)"],
          "crash: a binary that never printed a result is named")

    sources = {"crates/a/tests/x.rs": 2, "crates/a/src/y.rs": 1}
    rec = read_record("crates/a/tests/x.rs\t64\t1280\ncrates\\a\\tests\\x.rs\t16\t320\n")
    check(coverage_problems(sources, rec, 20) == [
        "`crates/a/src/y.rs`: 0 propert(ies) configured, expected at least 1 "
        "(a property that never started ran zero cases)"],
        "coverage: a source that never ran is reported; Windows paths normalize")
    rec = read_record("crates/a/tests/x.rs\t64\t64\ncrates/a/tests/x.rs\t1\t20\ncrates/a/src/y.rs\t8\t160\n")
    check(coverage_problems(sources, rec, 20) == ["`crates/a/tests/x.rs`: ran 64 cases, expected 64 x 20"],
          "coverage: a property that ignored the multiplier is reported")
    check(coverage_problems(sources, {}, 20)[-1].startswith("no property recorded"),
          "coverage: an empty record fails, it never passes vacuously")

    check(targets({"crates/a/src/y.rs": 1, "crates/a/src/z.rs": 1, "crates/a/tests/x.rs": 1}) ==
          {"a": ["--lib", "--test", "x"]}, "targets: one --lib per crate, one --test per file")
    try:
        targets({"crates/a/tests/common/m.rs": 1})
        check(False, "targets: a nested tests/ module is refused")
    except SystemExit:
        check(True, "targets: a nested tests/ module is refused")

    summary = {"platform": "Linux", "multiplier": 20, "planted": False, "crates": [{}], "seconds": 600,
               "failures": [dict(got[0], crate="rustledger-lsp", command="cargo test ...")],
               "crashed": [], "coverage": [], "regression_files": []}
    body = render([summary], missing=["Windows"])
    check(body.startswith(MARKER), "report: starts with the tracking marker")
    check("FAILED" in body and "**Windows**: produced no summary" in body,
          "report: a platform with no summary is a failure, not an omission")
    check("cc 0123abcd" in body and "Minimal failing input" in body and "cargo test ..." in body,
          "report: seed, minimal input and repro command are all in the body")
    ok = dict(summary, failures=[])
    check("passed" in render([ok]), "report: a clean run says passed")

    # Discovery over the real tree: not vacuous, and every source maps to a target.
    root = Path(__file__).resolve().parent.parent
    real = property_sources(root)
    check(len(real) >= 40, f"discovery: {len(real)} property sources found in the tree")
    check(bool(targets(real)), "discovery: every property source maps to a test target")

    print(f"\n{'all ok' if not fails else f'{fails} FAILED'}")
    return 1 if fails else 0


# ---------------------------------------------------------------------- main

def main() -> int:
    import argparse

    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    r = sub.add_parser("run")
    r.add_argument("--out", type=Path, required=True)
    r.add_argument("--multiplier", type=int, required=True)
    r.add_argument("--plant", action="store_true", help="add a property that always fails")
    r.add_argument("cargo_args", nargs="*", help="extra cargo test arguments, after --")
    p = sub.add_parser("report")
    p.add_argument("--publish", action="store_true")
    p.add_argument("--platform", action="append", default=[], help="NAME=DIR, one per platform")
    sub.add_parser("targets")
    a = ap.parse_args()
    root = Path(__file__).resolve().parent.parent
    if a.self_test:
        return self_test()
    if a.cmd == "run":
        if a.multiplier < 1:
            raise SystemExit("--multiplier must be at least 1")
        return run(root, a.out, a.multiplier, a.cargo_args, a.plant)
    if a.cmd == "report":
        names = [x.split("=", 1)[0] for x in a.platform]
        dirs = [Path(x.split("=", 1)[1]) for x in a.platform]
        if not names:
            raise SystemExit("report: no --platform given")
        return report(dirs, names, a.publish)
    if a.cmd == "targets":
        for crate, args in sorted(targets(property_sources(root)).items()):
            print(crate, *args)
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    # Echoed test output is UTF-8 whatever the console's code page is (#3343).
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.exit(main())
