#!/usr/bin/env python3
"""Deterministic instruction counts for what `rledger` is asked to do.

Usage:

    instr-bench.py list
    instr-bench.py run --rledger BIN [--rledger-lsp BIN] --out results.json [--jobs N] [--only REGEX]
    instr-bench.py compare BASE.json HEAD.json [--baseline perf-baseline.json] [--markdown OUT]
    instr-bench.py drift --baseline perf-baseline.json --current results.json [--threshold PCT]
    instr-bench.py table results.json
    instr-bench.py history-entry --results results.json --commit SHA --date ISO ...
    instr-bench.py baseline --results results.json --ref TAG --commit SHA ...
    instr-bench.py --self-test

Every workload runs the real `rledger` binary (or, for the `lsp/` workloads, a
real `rledger-lsp` session driven by `instr_bench_lsp.py`) under
`valgrind --tool=cachegrind` and records the total instruction count. The count is a property of the binary
and its input, not of the runner, so two numbers taken on different nights or
different machines can be compared to a fraction of a percent. Wall clock on a
shared runner cannot: its noise is about +/-15%, and that let fifteen changes of
1-5% each compound into +23% on `rledger check` without any benchmark noticing.

The workloads are the canonical list below. `profile.yml` runs it nightly and
appends the counts to the `profiling` branch, `bench-pr.yml` runs it on both
sides of a PR, and the nightly drift check compares it against the pinned
baseline in `scripts/perf-baseline.json`. Adding a workload here adds it to all
three.

Why these, and not only `rledger check` on one clean ledger (the previous
profile):
  * `check` on every shape `gen-profile-workload.py` makes: a single shape
    points optimization at the wrong subsystem (see that script).
  * cold AND warm: `rledger check` writes a parse cache, and a warm run never
    parses. The warm path is measured, but as its own workload, never instead
    of the cold one: timing only warm runs hid every parser regression.
  * `format`: the formatter was never measured, and grew 2.6x after v0.24.0.
  * error paths, in text and JSON output: text diagnostic rendering went
    quadratic in the line length (16M instructions to 20 billion on a 20 KB
    line) while every profiled workload loaded cleanly.
  * queries: a journal and a GROUP BY, the two shapes BQL work takes.
  * the LSP (`lsp/`): opening a ledger and receiving its diagnostics,
    formatting it, and one edit through the debounced re-validation. The
    editor runs the same pipeline under different code (VFS, debounce,
    LSP formatting, diagnostic conversion), so a regression there would
    otherwise reach us only as a user report (#3104).

Each workload has a timeout, and its input is sized so a regression to
quadratic behavior shows up as a big number rather than a hung job; a workload
that still times out is recorded as `timeout` and reported as a regression.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import dataclasses
import importlib.util
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
GEN_PATH = HERE / "gen-profile-workload.py"
sys.path.insert(0, str(HERE))
import instr_bench_lsp as lsp  # noqa: E402  (the sibling LSP driver)

# Bump when a workload's input or command changes, so a comparison across the
# change is visibly a comparison of two different suites.
SUITE_VERSION = 1

# Per-workload wall-clock cap under cachegrind (which runs ~20-50x slower than
# native). The largest healthy workload takes well under a minute.
DEFAULT_TIMEOUT = 600

Q_JOURNAL = "SELECT date, payee, account, position, balance WHERE account ~ 'Assets:Bank'"
Q_GROUPBY = "SELECT account, sum(position) GROUP BY account ORDER BY account"


@dataclasses.dataclass(frozen=True)
class Workload:
    id: str
    shape: str
    args: tuple[str, ...]  # `{file}` is replaced by the generated ledger
    expect_exit: int = 0
    warm: bool = False  # run once first with the parse cache ON, then measure
    why: str = ""
    # An `instr_bench_lsp.SCRIPTS` name: the workload is an `rledger-lsp`
    # session playing that script against the ledger, and `args` is unused.
    lsp: str = ""


WORKLOADS: tuple[Workload, ...] = (
    *(
        Workload(f"check/{s}", s, ("check", "{file}"), why=f"`rledger check`, cold, on `{s}`")
        for s in ("simple", "investment", "tagged", "multicurrency", "fifo", "metadata")
    ),
    Workload(
        "check-warm/simple",
        "simple",
        ("check", "{file}"),
        warm=True,
        why="`rledger check` on a parse-cache hit: what re-checking an unchanged ledger costs",
    ),
    Workload("format/simple", "simple", ("format", "{file}"), why="`rledger format`, clean ledger"),
    Workload(
        "format/metadata", "metadata", ("format", "{file}"), why="`rledger format`, metadata-heavy"
    ),
    Workload(
        "format/errors",
        "errors",
        ("format", "{file}"),
        expect_exit=2,
        why="`rledger format` copying through unparsable regions",
    ),
    Workload(
        "check/errors",
        "errors",
        ("check", "{file}"),
        expect_exit=1,
        why="error recovery + text diagnostics (~10% junk lines)",
    ),
    Workload(
        "check-json/errors",
        "errors",
        ("check", "-f", "json", "{file}"),
        expect_exit=1,
        why="error recovery + JSON diagnostics",
    ),
    Workload(
        "check/junkline",
        "junkline",
        ("check", "{file}"),
        expect_exit=1,
        why="text diagnostic for one 8 KB junk line (rendering was quadratic in line length)",
    ),
    Workload(
        "check-json/junkline",
        "junkline",
        ("check", "-f", "json", "{file}"),
        expect_exit=1,
        why="JSON diagnostic for one 8 KB junk line",
    ),
    Workload(
        "query/journal/simple",
        "simple",
        ("query", "{file}", Q_JOURNAL),
        why="BQL journal with running balance",
    ),
    Workload(
        "query/groupby/simple", "simple", ("query", "{file}", Q_GROUPBY), why="BQL GROUP BY"
    ),
    Workload(
        "query/groupby/investment",
        "investment",
        ("query", "{file}", Q_GROUPBY),
        why="BQL GROUP BY over lots at cost",
    ),
    # `rledger-lsp` sessions (instr_bench_lsp.py). Each count is the whole
    # server process, initialize to exit, so it includes startup and the
    # shutdown, which are small and fixed next to a 10k-transaction ledger.
    *(
        Workload(
            f"lsp/open-diagnostics/{s}",
            s,
            (),
            lsp="open-diagnostics",
            why=f"LSP `didOpen` of `{s}` until its `publishDiagnostics`",
        )
        for s in ("simple", "metadata")
    ),
    *(
        Workload(
            f"lsp/format/{s}",
            s,
            (),
            lsp="format",
            why=f"LSP open, then `textDocument/formatting` of `{s}`",
        )
        for s in ("simple", "metadata")
    ),
    Workload(
        "lsp/edit/simple",
        "simple",
        (),
        lsp="edit",
        why="LSP open, one single-line `didChange`, the debounced re-validation",
    ),
)

BY_ID = {w.id: w for w in WORKLOADS}
assert len(BY_ID) == len(WORKLOADS), "duplicate workload id"


def _load_generator():
    spec = importlib.util.spec_from_file_location("genworkload", GEN_PATH)
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    return gen


def generate(shape: str, dest: pathlib.Path) -> None:
    gen = _load_generator()
    size = gen.DEFAULT_SIZE.get(shape, gen.DEFAULT_TXNS)
    with dest.open("w", encoding="utf-8", newline="") as f, contextlib.redirect_stdout(f):
        gen.GENERATORS[shape](size)


IREFS = re.compile(r"I\s+refs:\s+([0-9,]+)")


def parse_irefs(log_text: str) -> int | None:
    m = IREFS.search(log_text)
    return int(m.group(1).replace(",", "")) if m else None


def hermetic_env(home: pathlib.Path, warm: bool) -> dict[str, str]:
    """Nothing from the caller's environment but PATH.

    A user config in ~/.config/rledger, a color setting or a locale would each
    change what the binary does, so the count would describe the machine.
    """
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": str(home),
        "XDG_CONFIG_HOME": str(home / ".config"),
        "XDG_CACHE_HOME": str(home / ".cache"),
        "RLEDGER_CONFIG_DIR": str(home / "rledger-config"),
        "LC_ALL": "C.UTF-8",
        "NO_COLOR": "1",
        "TERM": "dumb",
        # One rayon worker. With the default pool, idle workers spin for a
        # scheduling-dependent number of instructions, which made the same
        # binary on the same input differ by up to 1.3% between two runs
        # (query/journal) and 0.7% on the warm check: enough to bury a 1%
        # step, which is the size of change this suite exists to catch. With
        # one worker, repeat runs agree to 0.02%. It measures the work, not
        # the scheduler; parallel speedup is a wall-clock question.
        "RAYON_NUM_THREADS": "1",
    }
    if not warm:
        # Python beancount's own variable; rledger honors it to match.
        env["BEANCOUNT_DISABLE_LOAD_CACHE"] = "1"
    return env


def run_one(
    w: Workload,
    rledger: pathlib.Path,
    workdir: pathlib.Path,
    cg_dir: pathlib.Path | None,
    timeout: int,
) -> dict:
    """Measure one workload. For an `lsp` workload, `rledger` is `rledger-lsp`."""
    safe = w.id.replace("/", "_")
    wd = workdir / "runs" / safe
    wd.mkdir(parents=True, exist_ok=True)
    home = wd / "home"
    (home / "rledger-config").mkdir(parents=True, exist_ok=True)
    # Each workload gets its own copy, so a warm workload's cache file can
    # never be read by a cold one.
    ledger = wd / f"{w.shape}.beancount"
    shutil.copyfile(workdir / "inputs" / f"{w.shape}.beancount", ledger)
    args = [str(rledger), *(str(ledger) if a == "{file}" else a for a in w.args)]
    env = hermetic_env(home, w.warm)
    log = wd / "cachegrind.log"
    cg_out = (cg_dir / f"{safe}.cachegrind.out") if cg_dir else (wd / "cachegrind.out")
    cmd = [
        "valgrind", "--tool=cachegrind", "--cache-sim=no",
        f"--cachegrind-out-file={cg_out}", f"--log-file={log}", "--", *args,
    ]

    if w.lsp:
        r = lsp.drive(w.lsp, cmd, ledger, wd, env, timeout)
        if r["status"] in ("ok", "unexpected-diagnostics"):
            r["instructions"] = parse_irefs(log.read_text(errors="replace")) if log.exists() else None
            if r["instructions"] is None:
                r = {**r, "status": "error",
                     "detail": "no 'I refs' in the cachegrind log after a clean exit"}
        return r

    if w.warm:
        subprocess.run(args, env=env, cwd=wd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        cache = ledger.parent / f".{ledger.name}.cache"
        if not cache.exists():
            return {"status": "error", "instructions": None, "seconds": 0.0,
                    "detail": f"warm workload: priming run left no {cache.name}"}

    start = time.monotonic()
    with open(wd / "stdout", "wb") as out, open(wd / "stderr", "wb") as err:
        proc = subprocess.Popen(cmd, env=env, cwd=wd, stdout=out, stderr=err,
                                start_new_session=True)
        try:
            rc = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            return {"status": "timeout", "instructions": None,
                    "seconds": round(time.monotonic() - start, 1),
                    "detail": f"killed after {timeout}s under cachegrind"}
    seconds = round(time.monotonic() - start, 1)
    instr = parse_irefs(log.read_text(errors="replace")) if log.exists() else None
    if instr is None:
        return {"status": "error", "instructions": None, "seconds": seconds,
                "detail": f"no 'I refs' in the cachegrind log (exit {rc})"}
    if rc != w.expect_exit:
        # Still a valid count, but of a different program: a clean workload
        # that started failing measures the error path, and an error workload
        # that started passing measures the happy path.
        return {"status": "unexpected-exit", "instructions": instr, "seconds": seconds,
                "detail": f"exit {rc}, expected {w.expect_exit}"}
    return {"status": "ok", "instructions": instr, "seconds": seconds}


def cmd_run(a) -> int:
    rledger = pathlib.Path(a.rledger).resolve()
    if not os.access(rledger, os.X_OK):
        print(f"error: not executable: {rledger}", file=sys.stderr)
        return 2
    if shutil.which("valgrind") is None:
        print("error: valgrind not on PATH", file=sys.stderr)
        return 2
    rledger_lsp = None
    if a.rledger_lsp:
        rledger_lsp = pathlib.Path(a.rledger_lsp).resolve()
        if not os.access(rledger_lsp, os.X_OK):
            print(f"error: not executable: {rledger_lsp}", file=sys.stderr)
            return 2
    selected = [w for w in WORKLOADS if not a.only or re.search(a.only, w.id)]
    if rledger_lsp is None and any(w.lsp for w in selected):
        # Skipped, not failed: bench-pr.yml measures a base commit whose
        # rledger-lsp may not build there, and a workload absent from one
        # side is reported as `new`, not as a regression. The nightly always
        # passes it.
        print("::warning::no --rledger-lsp given: skipping the lsp/ workloads", file=sys.stderr)
        selected = [w for w in selected if not w.lsp]
    workdir = pathlib.Path(a.workdir or tempfile.mkdtemp(prefix="instr-bench-")).resolve()
    (workdir / "inputs").mkdir(parents=True, exist_ok=True)
    for shape in sorted({w.shape for w in selected}):
        generate(shape, workdir / "inputs" / f"{shape}.beancount")
    cg_dir = pathlib.Path(a.cg_dir).resolve() if a.cg_dir else None
    if cg_dir:
        cg_dir.mkdir(parents=True, exist_ok=True)

    version = subprocess.run([str(rledger), "--version"], capture_output=True, text=True).stdout.strip()
    vg = subprocess.run(["valgrind", "--version"], capture_output=True, text=True).stdout.strip()
    lsp_version = (subprocess.run([str(rledger_lsp), "--version"], capture_output=True,
                                  text=True).stdout.strip() if rledger_lsp else None)
    results: dict[str, dict] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        futs = {pool.submit(run_one, w, rledger_lsp if w.lsp else rledger, workdir, cg_dir,
                            a.timeout): w for w in selected}
        for fut in concurrent.futures.as_completed(futs):
            w = futs[fut]
            r = fut.result()
            results[w.id] = r
            n = f"{r['instructions']:,}" if r["instructions"] is not None else "-"
            print(f"{r['status']:16} {w.id:30} {n:>18}  {r['seconds']}s  {r.get('detail', '')}",
                  flush=True)

    doc = {
        "suite_version": SUITE_VERSION,
        "rledger_version": version,
        "rledger_lsp_version": lsp_version,
        "valgrind": vg,
        "workloads": {w.id: results[w.id] for w in selected},
    }
    pathlib.Path(a.out).write_text(json.dumps(doc, indent=2) + "\n")
    bad = [k for k, v in results.items() if v["status"] != "ok"]
    if bad:
        print(f"::warning::workloads not ok: {', '.join(sorted(bad))}", file=sys.stderr)
    return 1 if bad and a.strict else 0


# ---------------------------------------------------------------- reporting

def _counts(doc: dict) -> dict[str, dict]:
    """Normalize a results file or a baseline file to {id: {status, instructions}}."""
    out = {}
    for k, v in doc.get("workloads", {}).items():
        if isinstance(v, dict):
            out[k] = v
        else:  # baseline files store bare integers
            out[k] = {"status": "ok", "instructions": v}
    return out


def change_pct(base: int | None, head: int | None) -> float | None:
    if not base or head is None:
        return None
    return (head - base) / base * 100


def fmt_n(n: int | None) -> str:
    if n is None:
        return "—"
    if n >= 1e9:
        return f"{n / 1e9:.2f}G"
    return f"{n / 1e6:.1f}M"


def verdict(base: dict | None, head: dict | None, notable: float, bad: float) -> tuple[str, str]:
    """(text, severity) where severity is one of ok, better, notable, regression, missing."""
    if head is None:
        return "not measured", "missing"
    if head["status"] == "timeout":
        return "⏱️ timed out", "regression"
    if head["status"] != "ok":
        return f"⚠️ {head['status']}", "regression"
    if base is None or base.get("instructions") is None:
        tag = " (base timed out)" if base and base.get("status") == "timeout" else ""
        return f"new{tag}", "ok"
    pct = change_pct(base["instructions"], head["instructions"])
    txt = f"{pct:+.2f}%"
    if pct >= bad:
        return f"{txt} 🔴", "regression"
    if pct >= notable:
        return f"{txt} 🟡", "notable"
    if pct <= -notable:
        return f"{txt} 🟢", "better"
    return f"{txt} ✅", "ok"


def compare_table(base_doc: dict, head_doc: dict, baseline_doc: dict | None,
                  notable: float, bad: float) -> tuple[str, list[str]]:
    base, head = _counts(base_doc), _counts(head_doc)
    pinned = _counts(baseline_doc) if baseline_doc else {}
    ids = [w.id for w in WORKLOADS if w.id in head or w.id in base]
    ids += sorted((set(head) | set(base)) - set(ids))
    hdr = "| Workload | base | this PR | Change |"
    sep = "|----------|-----:|--------:|--------|"
    if baseline_doc:
        hdr += f" vs {baseline_doc.get('ref', 'baseline')} |"
        sep += "------:|"
    rows, regressed = [hdr, sep], []
    for i in ids:
        b, h = base.get(i), head.get(i)
        text, sev = verdict(b, h, notable, bad)
        if sev == "regression":
            regressed.append(i)
        row = f"| `{i}` | {fmt_n(b and b.get('instructions'))} | {fmt_n(h and h.get('instructions'))} | {text} |"
        if baseline_doc:
            p = pinned.get(i)
            pct = change_pct(p and p.get("instructions"), h and h.get("instructions"))
            row += f" {'—' if pct is None else f'{pct:+.1f}%'} |"
        rows.append(row)
    return "\n".join(rows), regressed


def cmd_compare(a) -> int:
    base = json.loads(pathlib.Path(a.base).read_text())
    head = json.loads(pathlib.Path(a.head).read_text())
    baseline = json.loads(pathlib.Path(a.baseline).read_text()) if a.baseline else None
    table, regressed = compare_table(base, head, baseline, a.notable, a.regression)
    out = [table, ""]
    if regressed:
        out.insert(0, f"> 🔴 **More instructions than base on: {', '.join(f'`{r}`' for r in regressed)}**\n")
    out.append(
        f"<sub>Instruction counts (cachegrind `I refs`) are deterministic: the same binary on the "
        f"same input gives the same count to within ~0.02%, so unlike wall clock a 1% change "
        f"is real. 🟡 ≥ {a.notable:g}%, 🔴 ≥ {a.regression:g}%."
        + (f" The last column is cumulative drift from the pinned `{baseline.get('ref')}` "
           f"baseline (`scripts/perf-baseline.json`)." if baseline else "")
        + "</sub>")
    text = "\n".join(out) + "\n"
    if a.markdown:
        pathlib.Path(a.markdown).write_text(text)
    print(text)
    return 1 if (regressed and a.fail_on_regression) else 0


def drift_report(baseline_doc: dict, current_doc: dict, threshold: float) -> tuple[str, list[str], list[str]]:
    """Markdown, ids over the threshold, ids not covered by the baseline."""
    pinned, cur = _counts(baseline_doc), _counts(current_doc)
    over, uncovered = [], sorted(set(cur) - set(pinned))
    rows = [f"| Workload | {baseline_doc.get('ref', 'baseline')} | now | Drift |",
            "|----------|-----:|----:|------:|"]
    for w in WORKLOADS:
        if w.id not in pinned:
            continue
        p, c = pinned[w.id], cur.get(w.id)
        if c is None:
            rows.append(f"| `{w.id}` | {fmt_n(p['instructions'])} | not measured | — |")
            over.append(w.id)
            continue
        if c["status"] == "timeout":
            rows.append(f"| `{w.id}` | {fmt_n(p['instructions'])} | timed out | ⏱️ |")
            over.append(w.id)
            continue
        pct = change_pct(p["instructions"], c["instructions"])
        flag = " 🔴" if pct is not None and pct > threshold else ""
        if flag or c["status"] != "ok":
            over.append(w.id)
        status = "" if c["status"] == "ok" else f" ({c['status']})"
        rows.append(f"| `{w.id}` | {fmt_n(p['instructions'])} | {fmt_n(c['instructions'])}{status} "
                    f"| {'—' if pct is None else f'{pct:+.1f}%'}{flag} |")
    return "\n".join(rows), over, uncovered


def cmd_drift(a) -> int:
    baseline = json.loads(pathlib.Path(a.baseline).read_text())
    current = json.loads(pathlib.Path(a.current).read_text())
    if not baseline.get("workloads"):
        text = ("No baseline is pinned (`scripts/perf-baseline.json` has no workloads), so "
                "there is nothing to drift from. Pin one from a `baseline_ref` dispatch of "
                "profile.yml.\n")
        if a.markdown:
            pathlib.Path(a.markdown).write_text(text)
        print(text)
        return 0
    table, over, uncovered = drift_report(baseline, current, a.threshold)
    out = [f"Cumulative instruction-count drift against `{baseline.get('ref')}` "
           f"(`{(baseline.get('commit') or '')[:12]}`), threshold +{a.threshold:g}%.", "", table, ""]
    excluded = baseline.get("excluded", {})
    for u in uncovered:
        if u in excluded:
            out.append(f"- `{u}` is deliberately not pinned: {excluded[u]}")
    rest = [u for u in uncovered if u not in excluded]
    if rest:
        out.append(f"Not in the baseline, so not checked: {', '.join(f'`{u}`' for u in rest)}.")
    note = baseline.get("toolchain")
    if note and a.toolchain and note != a.toolchain:
        out.append(f"⚠️ The baseline was measured with Rust {note}, this run with {a.toolchain}: "
                   "part of the drift may be the compiler. Re-pin the baseline after a toolchain bump.")
    text = "\n".join(out) + "\n"
    if a.markdown:
        pathlib.Path(a.markdown).write_text(text)
    print(text)
    return 1 if over else 0


def cmd_history_entry(a) -> int:
    """One `history.jsonl` line for the `profiling` branch.

    The pre-existing keys keep their meaning, so every existing reader (the
    dashboard, anyone's jq) still works: `instructions` is still the
    `profile_pipeline` example on the `simple` shape, as since the first
    entry. The new keys are additive: `workloads` maps each suite workload id
    to its instruction count (null when it timed out or failed).
    """
    res = json.loads(pathlib.Path(a.results).read_text())
    entry = {"date": a.date, "commit": a.commit, "txns": a.txns}
    if a.pipeline_instructions is not None:
        entry["instructions"] = a.pipeline_instructions
    if a.heap:
        d = json.loads(pathlib.Path(a.heap).read_text())
        entry["heap_total_bytes"] = sum(p["tb"] for p in d["pps"])
        entry["heap_peak_bytes"] = sum(p.get("gb", 0) for p in d["pps"])
        entry["heap_blocks"] = sum(p["tbk"] for p in d["pps"])
    entry["suite_version"] = res["suite_version"]
    if a.toolchain:
        entry["toolchain"] = a.toolchain
    entry["workloads"] = {k: v["instructions"] if v["status"] == "ok" else None
                          for k, v in res["workloads"].items()}
    print(json.dumps(entry, separators=(",", ":")))
    return 0


def cmd_baseline(a) -> int:
    """Turn a results file into a pinned baseline (only workloads that ran clean)."""
    res = json.loads(pathlib.Path(a.results).read_text())
    doc = {
        "ref": a.ref,
        "commit": a.commit,
        "toolchain": a.toolchain,
        "valgrind": res.get("valgrind"),
        "suite_version": res["suite_version"],
        "measured_by": a.measured_by,
        "workloads": {k: v["instructions"] for k, v in res["workloads"].items()
                      if v["status"] == "ok"},
    }
    print(json.dumps(doc, indent=2))
    return 0


def cmd_table(a) -> int:
    """A results file as a Markdown table (for job summaries)."""
    res = _counts(json.loads(pathlib.Path(a.results).read_text()))
    print("| Workload | Instructions | Status | Seconds under cachegrind |")
    print("|----------|-------------:|--------|-------------------------:|")
    for k, v in res.items():
        n = "—" if v.get("instructions") is None else f"{v['instructions']:,}"
        print(f"| `{k}` | {n} | {v['status']} | {v.get('seconds', '')} |")
    return 0


def cmd_list(_a) -> int:
    for w in WORKLOADS:
        what = f"rledger-lsp: {w.lsp}" if w.lsp else " ".join(w.args)
        print(f"{w.id:30} {what:40.40} {w.why}")
    return 0


# ---------------------------------------------------------------- self-test

def self_test() -> int:
    failures = 0

    def check(name: str, ok: bool) -> None:
        nonlocal failures
        print(f"  {'ok  ' if ok else 'FAIL'} {name}")
        failures += not ok

    log = "==123== \n==123== I   refs:      535,123,456\n==123== I1  misses: 1\n"
    check("parses I refs after the PID prefix", parse_irefs(log) == 535123456)
    check("no I refs -> None", parse_irefs("==1== ERROR SUMMARY") is None)

    ok = lambda n: {"status": "ok", "instructions": n}  # noqa: E731
    check("0.05% is within noise", verdict(ok(1000000), ok(1000500), 1, 5)[1] == "ok")
    check("+2% is notable", verdict(ok(100), ok(102), 1, 5)[1] == "notable")
    check("+5% is a regression", verdict(ok(100), ok(105), 1, 5)[1] == "regression")
    check("-3% is better", verdict(ok(100), ok(97), 1, 5)[1] == "better")
    check("a timeout is a regression",
          verdict(ok(100), {"status": "timeout", "instructions": None}, 1, 5)[1] == "regression")
    check("an unexpected exit is a regression",
          verdict(ok(100), {"status": "unexpected-exit", "instructions": 90}, 1, 5)[1] == "regression")
    check("a workload new in head is not a regression", verdict(None, ok(5), 1, 5)[1] == "ok")

    base = {"ref": "v0", "workloads": {"check/simple": 100, "format/simple": 100}}
    cur = {"workloads": {"check/simple": ok(109), "format/simple": ok(111), "check/errors": ok(1)}}
    _, over, unc = drift_report(base, cur, 10)
    check("drift: only the workload past the threshold trips", over == ["format/simple"])
    check("drift: workloads the baseline lacks are listed, not judged", unc == ["check/errors"])
    cur["workloads"]["check/simple"] = {"status": "timeout", "instructions": None}
    _, over, _ = drift_report(base, cur, 10)
    check("drift: a timeout trips", "check/simple" in over)
    del cur["workloads"]["check/simple"]
    _, over, _ = drift_report(base, cur, 10)
    check("drift: a baselined workload that was not measured trips", "check/simple" in over)

    # A workload the baseline neither pins nor excludes with a reason is
    # silently outside the drift gate; the gate only lists it.
    pinned = json.loads((HERE / "perf-baseline.json").read_text())
    check("every workload is pinned or excluded (with a reason) in perf-baseline.json",
          all(w.id in pinned["workloads"] or pinned.get("excluded", {}).get(w.id)
              for w in WORKLOADS))

    # Every workload's shape must exist, and every arg list must name the file.
    gen = _load_generator()
    check("every workload's shape is a generator shape",
          all(w.shape in gen.GENERATORS for w in WORKLOADS))
    check("every CLI workload reads its ledger",
          all("{file}" in w.args for w in WORKLOADS if not w.lsp))
    check("every LSP workload plays a known script and takes no CLI args",
          all(w.lsp in lsp.SCRIPTS and not w.args for w in WORKLOADS if w.lsp))
    check("LSP workloads run clean shapes (they expect zero diagnostics)",
          all(w.shape not in gen.ERROR_SHAPES and w.expect_exit == 0 for w in WORKLOADS if w.lsp))

    # LSP framing (instr_bench_lsp.py): Content-Length is in BYTES, the body
    # may contain newlines, header names are case-insensitive.
    import io
    msg = {"jsonrpc": "2.0", "id": 1, "result": {"t": "é\nx"}}
    framed = lsp.frame(msg)
    body_len = len(framed.split(b"\r\n\r\n", 1)[1])
    check("frame: Content-Length counts UTF-8 bytes, not characters",
          framed.startswith(b"Content-Length: %d\r\n\r\n" % body_len) and body_len > len(
              json.dumps(msg, ensure_ascii=False, separators=(",", ":"))))
    two = io.BytesIO(framed + lsp.frame({"jsonrpc": "2.0", "method": "m"}))
    check("read: two back-to-back messages round-trip",
          lsp.read_message(two) == msg and lsp.read_message(two) == {"jsonrpc": "2.0", "method": "m"})
    check("read: clean EOF between messages is None", lsp.read_message(io.BytesIO(b"")) is None)
    body = b'{"a":1}'
    check("read: lower-case name and an extra Content-Type header",
          lsp.read_message(io.BytesIO(b"content-length: 7\r\nContent-Type: application/"
                                      b"vscode-jsonrpc; charset=utf-8\r\n\r\n" + body)) == {"a": 1})

    def raises(data: bytes) -> bool:
        try:
            lsp.read_message(io.BytesIO(data))
        except lsp.ProtocolError:
            return True
        return False

    check("read: truncated body is an error", raises(b"Content-Length: 9\r\n\r\n" + body))
    check("read: EOF inside the header is an error", raises(b"Content-Length: 7\r\n"))
    check("read: missing Content-Length is an error", raises(b"Content-Type: x\r\n\r\n" + body))
    check("read: non-numeric Content-Length is an error", raises(b"Content-Length: x\r\n\r\n"))
    check("read: a header line without a colon is an error", raises(b"garbage\r\n\r\n"))
    with tempfile.TemporaryDirectory() as tmp:
        wd = pathlib.Path(tmp) / "a" / "b"
        wd.mkdir(parents=True)
        own = wd / "x.beancount"
        own.touch()
        (wd / "notes.txt").touch()
        root = pathlib.Path(tmp)

        def inside() -> list[pathlib.Path]:  # ignore whatever sits above the temp dir
            return [f for f in lsp.foreign_ledgers(own.parent, own) if root in f.parents]

        check("foreign_ledgers: the workload's own ledger and non-ledgers are not foreign",
              inside() == [])
        stray = root / "a" / "other.bean"
        stray.touch()
        check("foreign_ledgers: a ledger in an ancestor directory is found", inside() == [stray])
        stray.unlink()
        deep = wd.joinpath(*"12345678")
        deep.mkdir(parents=True)
        own = deep / "x.beancount"
        own.touch()
        (root / "a" / "other.bean").touch()
        check("foreign_ledgers: past the include search's 8 levels, other names are not read",
              inside() == [])
        (root / "a" / "main.bean").touch()
        check("foreign_ledgers: a COMMON_ROOT_NAMES file is found at any height",
              inside() == [root / "a" / "main.bean"])
    ledger = '2020-01-01 open A\n2020-01-02 * "P" "n"\n  A 1 USD\n2020-01-03 * "Q" "m"\n'
    edited, i = lsp.one_line_edit(ledger)
    diff = [k for k, (x, y) in enumerate(zip(ledger.split("\n"), edited.split("\n"))) if x != y]
    check("one_line_edit changes exactly one transaction header, and says which",
          diff == [i] and edited.split("\n")[i] == '2020-01-03 * "Q" "m (edited)"')
    check("error workloads use error shapes and expect failure",
          all((w.shape in gen.ERROR_SHAPES) == (w.expect_exit != 0) for w in WORKLOADS))
    print(f"{'FAILED' if failures else 'passed'}: {failures} failure(s)")
    return 1 if failures else 0


def main(argv: list[str]) -> int:
    if argv[:1] == ["--self-test"]:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)

    sub.add_parser("list").set_defaults(fn=cmd_list)

    t = sub.add_parser("table")
    t.add_argument("results")
    t.set_defaults(fn=cmd_table)

    r = sub.add_parser("run")
    r.add_argument("--rledger", required=True)
    r.add_argument("--rledger-lsp", help="rledger-lsp binary for the lsp/ workloads "
                   "(skipped without it)")
    r.add_argument("--out", required=True)
    r.add_argument("--workdir")
    r.add_argument("--cg-dir", help="keep each workload's cachegrind.out here (for cg_annotate)")
    r.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    r.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT)
    r.add_argument("--only", help="regex over workload ids")
    r.add_argument("--strict", action="store_true", help="exit 1 if any workload is not ok")
    r.set_defaults(fn=cmd_run)

    c = sub.add_parser("compare")
    c.add_argument("base")
    c.add_argument("head")
    c.add_argument("--baseline")
    c.add_argument("--markdown")
    c.add_argument("--notable", type=float, default=1.0)
    c.add_argument("--regression", type=float, default=5.0)
    c.add_argument("--fail-on-regression", action="store_true")
    c.set_defaults(fn=cmd_compare)

    d = sub.add_parser("drift")
    d.add_argument("--baseline", required=True)
    d.add_argument("--current", required=True)
    d.add_argument("--threshold", type=float, default=10.0)
    d.add_argument("--toolchain")
    d.add_argument("--markdown")
    d.set_defaults(fn=cmd_drift)

    h = sub.add_parser("history-entry")
    h.add_argument("--results", required=True)
    h.add_argument("--commit", required=True)
    h.add_argument("--date", required=True)
    h.add_argument("--txns", type=int, required=True)
    h.add_argument("--pipeline-instructions", type=int)
    h.add_argument("--heap")
    h.add_argument("--toolchain")
    h.set_defaults(fn=cmd_history_entry)

    b = sub.add_parser("baseline")
    b.add_argument("--results", required=True)
    b.add_argument("--ref", required=True)
    b.add_argument("--commit", required=True)
    b.add_argument("--toolchain", required=True)
    b.add_argument("--measured-by", required=True)
    b.set_defaults(fn=cmd_baseline)

    a = p.parse_args(argv)
    return a.fn(a)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
