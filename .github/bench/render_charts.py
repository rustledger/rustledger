#!/usr/bin/env python3
"""Record benchmark runs in the history files and render their charts and tables.

Used by `.github/workflows/bench.yml`; runnable locally on a run's artifacts:

    # Append the runs in results JSON files (written by run_bench.py) to the
    # history in <badges>, and write every chart and the tables from it.
    python3 .github/bench/render_charts.py update --badges badges --png results-*.json

    # Only draw the charts from a history file (no history is written), e.g.
    # the `benchmarks` branch's, to look at a chart change before it runs:
    git show origin/benchmarks:.github/badges/bench-history.json > bench-history.json
    python3 .github/bench/render_charts.py render --history bench-history.json --out charts --png

`--png` needs `rsvg-convert` (librsvg) on PATH.

Files in <badges> (the `benchmarks` branch's `.github/badges/`):

- `bench-history.json` (schema 2): one entry per run with every cell, per
  family (`hledger` journals, `native` shape), size, command, tool and mode:
  `{ms, min_ms, runs, rss_mb, status, reason}`; plus `booking` (per booking
  method and tool, with `crosscheck_vs`, each tool's verdict against
  rledger; entries from before hledger joined have no hledger cells and
  only the summary `crosscheck`; see run_bench.py), `versions`, `runner`,
  `crosscheck` and `load_errors`. The nightly run records 10K and 100K and the booking
  ledger, the weekly one 1M. Entries from before Beancount 2 was dropped
  still hold `beancount2` cells; nothing reads them any more.
- `validation-history.json`, `balance-history.json`: the 10K `check` and
  `balance` cells in their original flat shape (`<tool>_ms` cold,
  `<tool>_warm_ms` warm), which the website reads. An entry measured on a
  release carries `release` (the tag), for the website to mark the point.
- The charts, each as `<name>-light.svg`, `<name>-dark.svg` and, with
  `--png`, a `<name>.png` fallback (the light variant at 2x):
  - `commands-chart`: the README's headline, `check`, `balance` and
    `register` at 100K side by side, a dot each for the cold and warm runs;
  - `booking-chart`: `check` on the lot-heavy ledger once per booking
    method, a row per tool (rustledger, hledger, Beancount 3) in each;
  - `throughput-chart`: transactions per second against journal size,
    log-log, cold flat balance (as hledger's page), and `memory-chart`,
    peak RSS. `throughput-chart.svg` and `memory-chart.svg` (no suffix) are
    copies of the light variants, for links in already-published docs.
- `performance-tables.md`: the tables of `docs/reference/performance.md`.

The drawing itself is `charts_svg.py`.
"""

from __future__ import annotations

import argparse
import copy
import json
import math
import os
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import charts_svg as cs  # noqa: E402

HISTORY_LIMIT = 90
BENCH_HISTORY_LIMIT = 200
LEGACY_SIZE = "10000"
# The README chart's journal size: big enough that process startup is noise,
# small enough that every tool but Ledger's register finishes.
HEADLINE_SIZE = 100000
HEADLINE_COMMANDS = ["check", "balance", "register"]
BOOKING_METHODS = ["STRICT", "FIFO", "LIFO", "HIFO", "AVERAGE"]

KIND_COMMAND = {"validation": "check", "balance": "balance"}

# Every tool on the charts and tables, key and label. The charts put
# rustledger first and order the others by speed.
TOOLS = [
    ("rustledger", "rustledger"),
    ("tackler", "Tackler"),
    ("ledger", "Ledger"),
    ("hledger", "hledger"),
    ("beancount", "Beancount 3"),
]
TOOL_LABEL = dict(TOOLS)
# Tools with an on-disk load cache, i.e. whose warm run is a cache hit.
CACHED_TOOLS = ["rustledger", "beancount"]
COMMAND_TITLES = {
    "balance": "Flat balance report",
    "print": "Print",
    "register": "Register",
    "check": "Check (validate, no report)",
}
# Why a tool has no number for a command, where that is by design.
NO_COMMAND: dict[tuple[str, str], str] = {}  # (tool, command) -> note, for a tool with no such command


def _ms(value) -> float:
    """A timing as float ms; missing, empty or unparsable reads as 0 (no data)."""
    try:
        return float(value or 0)
    except (TypeError, ValueError):
        return 0.0


def _size_label(n: int) -> str:
    if n >= 1000000 and n % 1000000 == 0:
        return f"{n // 1000000}M"
    if n >= 1000 and n % 1000 == 0:
        return f"{n // 1000}K"
    return str(n)


def _version_number(s: str) -> str:
    """`hledger 2.0, linux-x86_64` -> `2.0`; `Ledger 3.4.1-20251025, ...` -> `3.4.1`."""
    for tok in str(s).replace(",", " ").split():
        tok = tok.lstrip("v")
        if tok[:1].isdigit():
            return tok.split("-")[0]
    return str(s)


def release_of(run: dict) -> str:
    """The release a run measured: its tag, or "" for a nightly or dispatch.

    >>> release_of({"versions": {"rustledger_release": "v0.25.0"}})
    'v0.25.0'
    >>> release_of({"versions": {"rustledger_release": ""}}), release_of({})
    ('', '')
    """
    return run.get("versions", {}).get("rustledger_release", "") or ""


def footer_parts(run: dict, tools: list[str]) -> list[str]:
    """The footer line, most important part first (`charts_svg.fit_line`
    drops parts from the end if the line is too long): rustledger's release
    tag (on a release run) or commit, and build, the date, the runner, the
    other tools' versions.

    >>> run = {"versions": {"rustledger_commit": "0123456789ab",
    ...                     "rustledger_build": "PGO"}, "timestamp": "2026-12-05T10:07:00Z"}
    >>> footer_parts(run, [])[:2]
    ['rustledger 0123456 (PGO)', '2026-12-05']
    >>> run["versions"]["rustledger_release"] = "v0.25.0"
    >>> footer_parts(run, [])[0]
    'rustledger v0.25.0 release, 0123456 (PGO)'
    """
    v = run.get("versions", {})
    commit = v.get("rustledger_commit", "")[:7] or _version_number(v.get("rustledger", ""))
    if release_of(run):
        commit = f"{release_of(run)} release, {commit}"
    # Entries from before the build was recorded timed a plain `--release`.
    build = v.get("rustledger_build") or "plain release build"
    names = {"tackler": f"Tackler {_version_number(v.get('tackler', ''))}",
             "ledger": f"Ledger {_version_number(v.get('ledger', ''))}",
             "hledger": f"hledger {_version_number(v.get('hledger', ''))}",
             "beancount": f"Beancount {v.get('beancount', '?')}"}
    runner = run.get("runner", {})
    cpu = runner.get("cpu", "").replace(" Processor", "").replace("(R)", "").replace("(TM)", "")
    cpu = " ".join(w for w in cpu.split() if not w.endswith("-Core"))
    where = "GitHub ubuntu-latest" + (f", {cpu}" if cpu else "")
    return [f"rustledger {commit} ({build})", run.get("timestamp", "")[:10], where,
            *[names[t] for t in tools if t in names]]


# --------------------------------------------------------------------------
# Website series (validation-history.json, balance-history.json)
# --------------------------------------------------------------------------


def legacy_entry(run: dict, kind: str) -> dict | None:
    """A run's 10K cells in the flat shape of validation/balance-history.json."""
    cells = (run.get("families", {}).get("hledger", {}).get(LEGACY_SIZE, {})
             .get("commands", {}).get(KIND_COMMAND[kind]))
    if not cells:
        return None
    ts = run.get("timestamp") or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    entry = {"date": ts[:10], "timestamp": ts}
    # Cold fields keep their original names, so every existing reader works.
    for tool, _ in TOOLS:
        entry[f"{tool}_ms"] = _ms(cells.get(tool, {}).get("cold", {}).get("ms"))
    entry["cache"] = "cold"
    for tool, _ in TOOLS:
        entry[f"{tool}_warm_ms"] = _ms(cells.get(tool, {}).get("warm", {}).get("ms"))
    entry["warm_load_cache"] = list(CACHED_TOOLS)
    entry["dataset"] = "hledger-10ktxns-1kaccts"
    entry["versions"] = run.get("versions", {})
    if release_of(run):
        entry["release"] = release_of(run)
    return entry


# --------------------------------------------------------------------------
# History lookups
# --------------------------------------------------------------------------


def latest_by_size(history: list[dict], family: str = "hledger") -> dict[int, dict]:
    """The most recent run's cells for every size in the history."""
    out: dict[int, dict] = {}
    for run in history:
        for size, res in run.get("families", {}).get(family, {}).items():
            out[int(size)] = {"run": run, "commands": res.get("commands", {})}
    return dict(sorted(out.items()))


def latest_booking(history: list[dict]) -> dict | None:
    """The most recent run that timed the booking ledger."""
    for run in reversed(history):
        if run.get("booking", {}).get("methods"):
            return run
    return None


def scaling_rows(history: list[dict], command: str = "balance", mode: str = "cold") -> list[dict]:
    rows = []
    for n, item in latest_by_size(history).items():
        for tool, modes in item["commands"].get(command, {}).items():
            cell = modes.get(mode, {})
            if tool not in TOOL_LABEL:
                continue
            row = {"tool": tool, "label": TOOL_LABEL[tool], "txns": n, "size": _size_label(n),
                   "date": item["run"].get("timestamp", "")[:10], "status": cell.get("status", "")}
            if cell.get("status") == "ok" and _ms(cell.get("ms")) > 0:
                row["tps"] = round(n / (_ms(cell["ms"]) / 1000))
                row["seconds"] = round(_ms(cell["ms"]) / 1000, 3)
                if _ms(cell.get("rss_mb")) > 0:
                    row["rss_mb"] = _ms(cell["rss_mb"])
            rows.append(row)
    return rows


# --------------------------------------------------------------------------
# Takeaway titles: each chart's title states its result, from the data
# --------------------------------------------------------------------------


def fmt_times(r: float) -> str:
    """A speed multiple for a title: one decimal below 10, whole above.

    >>> fmt_times(1.4951), fmt_times(9.96), fmt_times(98.6), fmt_times(288.4)
    ('1.5', '10', '99', '288')
    """
    return f"{r:.1f}" if round(r, 1) < 10 else f"{r:.0f}"


def times_range(ratios: list[float]) -> str:
    """`1.4–2.2×`, or `1.5×` where the ends round alike.

    >>> times_range([1.5, 1.42, 2.2]), times_range([54.2, 54.4])
    ('1.4–2.2×', '54×')
    """
    lo, hi = fmt_times(min(ratios)), fmt_times(max(ratios))
    return f"{lo}×" if lo == hi else f"{lo}–{hi}×"


def compare_phrase(name: str, ratios: list[float]) -> str:
    """rustledger against one tool, from that tool's times over rustledger's
    (above 1: rustledger is faster).

    >>> compare_phrase("Tackler", [1.5, 1.42, 2.2])
    '1.4–2.2× faster than Tackler'
    >>> compare_phrase("Tackler", [0.5, 0.8])
    '1.2–2.0× slower than Tackler'
    >>> compare_phrase("Tackler", [0.8, 1.5])
    'from 1.2× slower to 1.5× faster than Tackler'
    >>> compare_phrase("Tackler", [1.01, 0.98])
    'as fast as Tackler'
    """
    lo, hi = min(ratios), max(ratios)
    if fmt_times(max(hi, 1 / lo)) == "1.0":
        return f"as fast as {name}"
    if lo >= 1:
        return f"{times_range(ratios)} faster than {name}"
    if hi <= 1:
        return f"{times_range([1 / r for r in ratios])} slower than {name}"
    return f"from {fmt_times(1 / lo)}× slower to {fmt_times(hi)}× faster than {name}"


def _join(phrases: list[str]) -> str:
    return phrases[0] if len(phrases) == 1 else ", ".join(phrases[:-1]) + " and " + phrases[-1]


def takeaway_title(versus: list[tuple[str, list[float]]], tail: str) -> str | None:
    """`rustledger is <phrase> and <phrase> <tail>` for every tool with at
    least one ratio; None when no tool has one (the caller's descriptive
    title stands instead).

    >>> takeaway_title([("Tackler", [1.5, 1.42, 2.2]), ("Beancount 3", [99.1, 97.9, 288.5])],
    ...                "on 100K transactions")
    'rustledger is 1.4–2.2× faster than Tackler and 98–288× faster than Beancount 3 on 100K transactions'
    >>> takeaway_title([("Beancount 3", [])], "on 100K transactions") is None
    True
    """
    phrases = [compare_phrase(name, ratios) for name, ratios in versus if ratios]
    if not phrases:
        return None
    return f"rustledger is {_join(phrases)} {tail}"


def commands_title(rows: list[cs.Row], size: str) -> str:
    """The command chart's takeaway: rustledger against the fastest other
    tool and against Beancount 3 (the tool it reimplements), over the
    commands where both have a cold time. A killed or missing cell gives
    no ratio, so it narrows the range rather than inventing one.

    >>> rl = cs.Row("rustledger", "rustledger", [cs.Cell(cold=100), cs.Cell(cold=100)])
    >>> tk = cs.Row("tackler", "Tackler", [cs.Cell(cold=150, ratio=1.5), cs.Cell(cold=220, ratio=2.2)])
    >>> bc = cs.Row("beancount", "Beancount 3", [cs.Cell(note="killed: over 10 GB"),
    ...                                          cs.Cell(cold=9000, ratio=90)])
    >>> commands_title([rl, tk, bc], "100K")
    'rustledger is 1.5–2.2× faster than Tackler and 90× faster than Beancount 3 on 100K transactions'
    >>> commands_title([rl, bc], "100K")
    'rustledger is 90× faster than Beancount 3 on 100K transactions'
    >>> commands_title([rl], "100K")
    'Time per command on 100K transactions'
    """
    ratios = {r.key: [c.ratio for c in r.cells if c.ratio] for r in rows if r.key != "rustledger"}
    # `rows` lists the other tools fastest first (commands_rows).
    fastest = next((r for r in rows if r.key != "rustledger" and ratios[r.key]), None)
    named = [r for r in rows if r is fastest or r.key == "beancount"]
    named.sort(key=lambda r: r.key == "beancount")
    title = takeaway_title([(r.label, ratios[r.key]) for r in named], f"on {size} transactions")
    return title or f"Time per command on {size} transactions"


def booking_title(rows: list[cs.MethodRow], tools: list[tuple[str, str]]) -> str:
    """The booking chart's takeaway: rustledger against the fastest other
    tool and against Beancount 3 (as on the command chart), each over the
    methods it has a time for. `tools` lists the other tools fastest first
    (booking_tools).

    >>> def row(m, **ratios):
    ...     return cs.MethodRow(m, {"rustledger": cs.Cell(cold=30), **{
    ...         k: cs.Cell(cold=30 * r, ratio=r) if r else cs.Cell(note="n/a") for k, r in ratios.items()}})
    >>> rows = [row("STRICT", hledger=40.1, beancount=54.2), row("FIFO", hledger=31.5, beancount=51.0),
    ...         row("AVERAGE", hledger=48.0, beancount=None)]
    >>> tools = [("rustledger", "rustledger"), ("hledger", "hledger"), ("beancount", "Beancount 3")]
    >>> booking_title(rows, tools)
    'rustledger is 32–48× faster than hledger and 51–54× faster than Beancount 3 across booking methods'
    >>> booking_title(rows[:1], tools)
    'rustledger is 40× faster than hledger and 54× faster than Beancount 3 on STRICT booking'
    >>> old = [cs.MethodRow("LIFO", {"rustledger": cs.Cell(cold=20), "beancount": cs.Cell(cold=1120, ratio=56.1)})]
    >>> booking_title(old, [("rustledger", "rustledger"), ("beancount", "Beancount 3")])
    'rustledger is 56× faster than Beancount 3 on LIFO booking'
    >>> booking_title([], [("rustledger", "rustledger")])
    'Booking methods: rustledger against the other tools'
    """
    ratios = {k: [r.cells[k].ratio for r in rows if k in r.cells and r.cells[k].ratio]
              for k, _ in tools if k != "rustledger"}
    fastest = next((k for k, _ in tools if k != "rustledger" and ratios[k]), None)
    named = [k for k, _ in tools if k == fastest or k == "beancount"]
    named.sort(key=lambda k: k == "beancount")
    timed = [r.method for r in rows if any(k in r.cells and r.cells[k].ratio for k in named)]
    tail = "across booking methods" if len(timed) > 1 else f"on {next(iter(timed), '')} booking"
    title = takeaway_title([(dict(tools)[k], ratios[k]) for k in named], tail)
    return title or "Booking methods: rustledger against the other tools"


def throughput_title(series: list[cs.Series]) -> str:
    """The throughput chart's takeaway, at the largest size rustledger ran:
    its rate, and that rate against the fastest other tool's and Beancount
    3's at the same size.

    >>> s = [cs.Series("rustledger", "rustledger", [(10000, 609756), (1000000, 649351)]),
    ...      cs.Series("tackler", "Tackler", [(1000000, 497512)]),
    ...      cs.Series("ledger", "Ledger", [(10000, 26178)]),
    ...      cs.Series("beancount", "Beancount 3", [(1000000, 7312)])]
    >>> throughput_title(s)
    "rustledger processes 650k transactions/s at 1M, 1.3× Tackler's rate and 89× Beancount 3's"
    >>> throughput_title(s[:1])
    'rustledger processes 650k transactions/s at 1M'
    >>> throughput_title(s[1:])
    'Throughput: flat balance report, first run'
    """
    rl = next((s for s in series if s.key == "rustledger" and s.points), None)
    if not rl:
        return "Throughput: flat balance report, first run"
    n, rate = rl.points[-1]
    at = {s.key: (s.label, dict(s.points)[n]) for s in series if s.key != "rustledger" and n in dict(s.points)}
    title = f"rustledger processes {cs.fmt_count(float(f'{rate:.2g}'))} transactions/s at {_size_label(int(n))}"
    others = sorted(at.items(), key=lambda kv: -kv[1][1])
    named = [kv for i, kv in enumerate(others) if i == 0 or kv[0] == "beancount"]
    parts = [f"{fmt_times(rate / v)}× {label}'s" for _, (label, v) in named]
    if parts:
        parts[0] += " rate"
        title += ", " + _join(parts)
    return title


# --------------------------------------------------------------------------
# Charts
# --------------------------------------------------------------------------


def _cell(tool: str, command: str, modes: dict | None, cached: bool | None = None) -> cs.Cell:
    """A history cell (`{cold: {...}, warm: {...}}`) as a chart cell."""
    cached = tool in CACHED_TOOLS if cached is None else cached
    if not modes:
        return cs.Cell(cached=cached, note=NO_COMMAND.get((tool, command), "not measured"))
    cold, warm = modes.get("cold", {}), modes.get("warm", {})
    if cold.get("status") == "killed":
        return cs.Cell(cached=cached, note=f"killed: {cold.get('reason') or 'over the cap'}")
    if cold.get("status") != "ok" or _ms(cold.get("ms")) <= 0:
        return cs.Cell(cached=cached, note=cold.get("status") or "not measured")
    w = _ms(warm.get("ms")) if cached and warm.get("status") == "ok" else 0
    return cs.Cell(cold=_ms(cold["ms"]), warm=w or None, cached=cached)


def commands_rows(commands: dict) -> list[cs.Row]:
    """One row per tool, rustledger first and the rest by speed (geometric
    mean of their cold times), each cell with its multiplier: its cold time
    over rustledger's cold time for the same command."""
    present = [t for t, _ in TOOLS if any(t in commands.get(c, {}) for c in HEADLINE_COMMANDS)]
    rows = [cs.Row(t, TOOL_LABEL[t], [_cell(t, c, commands.get(c, {}).get(t)) for c in HEADLINE_COMMANDS])
            for t in present]
    base = next((r for r in rows if r.key == "rustledger"), None)
    if base:
        for i in range(len(HEADLINE_COMMANDS)):
            for r in rows:
                if base.cells[i].cold and r.cells[i].cold:
                    r.cells[i].ratio = r.cells[i].cold / base.cells[i].cold

    def speed(r: cs.Row) -> float:
        # A killed cell ran past the cap: count it as slower than anything.
        vals = [c.cold for c in r.cells if c.cold] + [1e9 for c in r.cells if c.note.startswith("killed")]
        return math.exp(sum(math.log(v) for v in vals) / len(vals)) if vals else float("inf")

    return sorted(rows, key=lambda r: (r.key != "rustledger", speed(r)))


def commands_chart(history: list[dict], theme: str) -> str | None:
    item = latest_by_size(history).get(HEADLINE_SIZE)
    if not item:
        return None
    rows = commands_rows(item["commands"])
    n = _size_label(HEADLINE_SIZE)
    return cs.commands_chart(
        theme, HEADLINE_COMMANDS, rows, commands_title(rows, n),
        f"Time per command on hledger's synthetic {n}-transaction journal, converted for each tool · "
        "one log time axis for all three · further left is faster",
        footer_parts(item["run"], [r.key for r in rows]))


def booking_rows(booking: dict) -> list[cs.MethodRow]:
    """One row per method, a cell per tool, each other tool's with its
    multiplier over rustledger's time. Entries from before hledger joined
    hold rustledger and Beancount cells only; they draw without an hledger row."""
    rows = []
    for m in BOOKING_METHODS:
        cells = booking.get("methods", {}).get(m)
        if not cells:
            continue
        out: dict[str, cs.Cell] = {}
        for tool, _ in TOOLS:
            cell = cells.get(tool)
            if not isinstance(cell, dict):
                continue
            # Cold only (a cache hit would skip booking, the thing measured), so
            # the cells carry no warm part and no "no cache" note.
            if cell.get("status") == "unsupported":
                out[tool] = cs.Cell(note=f"not implemented in {TOOL_LABEL[tool].split()[0]}")
            else:
                out[tool] = _cell(tool, "check", {"cold": cell}, cached=False)
        rl = out.get("rustledger")
        for tool, c in out.items():
            if tool != "rustledger" and rl and rl.cold and c.cold:
                c.ratio = c.cold / rl.cold
        rows.append(cs.MethodRow(m, out))
    return rows


def booking_tools(rows: list[cs.MethodRow]) -> list[tuple[str, str]]:
    """The tools with a cell in any row: rustledger first, the others by
    speed (geometric mean of their multipliers, over the methods they ran).

    >>> rows = [cs.MethodRow("FIFO", {"rustledger": cs.Cell(cold=20), "beancount": cs.Cell(cold=1100, ratio=55),
    ...                               "hledger": cs.Cell(cold=700, ratio=35)})]
    >>> booking_tools(rows)
    [('rustledger', 'rustledger'), ('hledger', 'hledger'), ('beancount', 'Beancount 3')]
    """
    present = [t for t, _ in TOOLS if any(t in r.cells for r in rows)]

    def speed(t: str) -> float:
        vals = [r.cells[t].ratio for r in rows if t in r.cells and r.cells[t].ratio]
        return math.exp(sum(math.log(v) for v in vals) / len(vals)) if vals else float("inf")

    present.sort(key=lambda t: (t != "rustledger", speed(t)))
    return [(t, TOOL_LABEL[t]) for t in present]


def booking_chart(history: list[dict], theme: str) -> str | None:
    run = latest_booking(history)
    if not run:
        return None
    b = run["booking"]
    n = _size_label(int(b.get("size", 0)))
    rows = booking_rows(b)
    tools = booking_tools(rows)
    # Runs from before hledger joined the booking comparison say why it was out.
    absent = ("Not shown: Tackler does no lot booking, and Ledger has no booking method to set"
              if "hledger" in dict(tools) else
              "Only these two: Tackler does no lot booking, and Ledger and hledger match lots differently")
    return cs.booking_chart(
        theme, tools, rows, booking_title(rows, tools),
        [f"check, first run, on a {n}-transaction lot-heavy ledger: repeated buys of four "
         "commodities at varying costs, partial sells matched by each method",
         absent],
        footer_parts(run, [k for k, _ in tools if k != "rustledger"]))


def _scaling(history: list[dict], theme: str, field: str) -> str | None:
    rows = scaling_rows(history)
    have = [r for r in rows if field in r]
    if not have:
        return None
    series = []
    for tool, label in TOOLS:
        pts = sorted((r["txns"], r[field]) for r in have if r["tool"] == tool)
        if pts:
            series.append(cs.Series(tool, label, pts))
    killed = sorted({f"{TOOL_LABEL[r['tool']]} {r['size']}" for r in rows if r["status"] == "killed"})
    note = (" · no point where killed: " + ", ".join(killed)) if killed else ""
    run = max((item["run"] for item in latest_by_size(history).values()), key=lambda r: r.get("timestamp", ""))
    foot = footer_parts(run, [s.key for s in series])
    if field == "tps":
        return cs.scaling_chart(
            theme, series, throughput_title(series),
            [f"Throughput of the flat balance report, first run: transactions per second, cold (no cache), "
             f"log-log · higher is better{note}"],
            foot, lambda v: f"{cs.fmt_count(float(f'{v:.2g}'))}/s", "transactions per second")
    return cs.scaling_chart(
        theme, [cs.Series(s.key, s.label, [(x, y) for x, y in s.points]) for s in series],
        "Memory: flat balance report, first run",
        [f"peak resident memory (GNU time), cold, log-log · lower is better{note}"],
        foot, cs.fmt_bytes_mb, "peak resident memory",
        lambda v: f"{v:g} MB" if v < 1000 else f"{v / 1000:g} GB")


CHARTS = {
    "commands-chart": commands_chart,
    "booking-chart": booking_chart,
    "throughput-chart": lambda h, t: _scaling(h, t, "tps"),
    "memory-chart": lambda h, t: _scaling(h, t, "rss_mb"),
}


def write_charts(history: list[dict], out: Path, png: bool) -> list[str]:
    """Every chart with data, in both themes (and the PNG fallback); returns
    the names written."""
    out.mkdir(parents=True, exist_ok=True)
    written = []
    for name, draw in CHARTS.items():
        svgs = {theme: draw(history, theme) for theme in cs.THEMES}
        if any(s is None for s in svgs.values()):
            print(f"{name}: no data in the history, not drawn")
            continue
        for theme, svg in svgs.items():
            (out / f"{name}-{theme}.svg").write_text(svg)
        if png:
            subprocess.run(["rsvg-convert", "--zoom", "2", "-o", str(out / f"{name}.png"),
                            str(out / f"{name}-light.svg")], check=True)
        written.append(name)
    for name in ("throughput-chart", "memory-chart"):
        if name in written:
            shutil.copyfile(out / f"{name}-light.svg", out / f"{name}.svg")
    return written


# --------------------------------------------------------------------------
# Markdown tables
# --------------------------------------------------------------------------


def fmt_cell(cell: dict | None) -> str:
    if not cell:
        return ""
    status = cell.get("status")
    if status == "killed":
        reason = cell.get("reason", "")
        return "killed cold" if reason.startswith("not run") else f"killed, {reason}"
    if status == "error":
        return f"error ({cell.get('reason', '')})"
    if status != "ok":
        return status or ""
    s = _ms(cell.get("ms")) / 1000
    t = "<0.01s" if s < 0.01 else (f"{s:.2f}s" if s < 1 else (f"{s:.1f}s" if s < 10 else f"{s:.0f}s"))
    if cell.get("runs") == 1:
        t += "¹"
    mb = _ms(cell.get("rss_mb"))
    m = f"{mb / 1024:.1f} GB" if mb >= 1024 else f"{mb:.0f} MB"
    return f"{t}, {m}"


def command_table(sizes: dict[int, dict], command: str) -> list[str]:
    cols = list(sizes)
    lines = ["| tool | " + " | ".join(f"{_size_label(n)} txns" for n in cols) + " |",
             "|---|" + "---:|" * len(cols)]
    rows = []
    for tool, label in TOOLS:
        for mode in ("cold", "warm"):
            if mode == "warm" and tool not in CACHED_TOOLS:
                continue  # a second run of the same thing, not a cache hit
            cells = [sizes[n]["commands"].get(command, {}).get(tool, {}).get(mode) for n in cols]
            if not any(cells):
                continue
            name = f"{label}{' (cached)' if mode == 'warm' else ''}"
            # Sorted as hledger's page: by the smallest size's time.
            first = next((c for c in cells if c), {})
            key = _ms(first.get("ms")) if first.get("status") == "ok" else float("inf")
            rows.append((key, f"| {name} | " + " | ".join(fmt_cell(c) for c in cells) + " |"))
    return lines + [r for _, r in sorted(rows, key=lambda x: x[0])]


def _tps(r: dict | None) -> str:
    if r is None:
        return ""
    if "tps" not in r:
        return r.get("status", "")
    v = r["tps"]
    return f"{v / 1e6:.2f}M" if v >= 1e6 else (f"{v / 1e3:.0f}k" if v >= 1e3 else str(v))


def booking_table(run: dict) -> list[str]:
    """The booking table: a column per tool (Beancount 3 and hledger each
    with its multiplier over rustledger's time), and whether each tool's
    balances agreed with rledger's. An entry from before hledger joined has
    no hledger cells and only the one `crosscheck` verdict (rledger against
    beancount); its table keeps the old columns."""
    b = run["booking"]
    methods = b.get("methods", {})
    has_hledger = any("hledger" in (methods.get(m) or {}) for m in BOOKING_METHODS)
    others = [("beancount", "Beancount 3", "Beancount")] + ([("hledger", "hledger", "hledger")] if has_hledger else [])
    head = "| method | rustledger | " + " | ".join(f"{label} | {short} / rustledger" for _, label, short in others)
    out = [f"#### Booking methods ({_size_label(int(b.get('size', 0)))} transactions, `check`, cold)\n",
           head + " | balances agree |",
           "|---|---:|" + "---:|---:|" * len(others) + "---|"]
    for m in BOOKING_METHODS:
        cells = methods.get(m)
        if not cells:
            continue
        rl = cells.get("rustledger", {})
        row = [m, fmt_cell(rl)]
        for tool, _, _ in others:
            c = cells.get(tool, {})
            ratio = (f"{_ms(c['ms']) / _ms(rl['ms']):.0f}x"
                     if rl.get("status") == "ok" and c.get("status") == "ok" and _ms(rl.get("ms")) else "")
            row += ["not supported" if c.get("status") == "unsupported" else fmt_cell(c), ratio]
        vs = cells.get("crosscheck_vs")
        agree = (", ".join(f"{TOOL_LABEL[t]}: {v}" for t, v in vs.items()) if vs
                 else cells.get("crosscheck", ""))
        out.append("| " + " | ".join(row + [agree]) + " |")
    out.append("")
    return out


def tables_markdown(history: list[dict]) -> str:
    sizes = latest_by_size(history)
    if not sizes:
        return "No benchmark runs recorded yet.\n"
    runner = sizes[max(sizes)]["run"].get("runner", {})
    dates = sorted({item["run"].get("timestamp", "")[:10] for item in sizes.values()})
    releases = sorted({release_of(item["run"]) for item in sizes.values()} - {""})
    measured = f"Measured {', '.join(dates)}" + (f", on release {', '.join(releases)}," if releases else "")
    out = [f"{measured} on `{runner.get('os', '?')}` ({runner.get('cpu', '?')}, "
           f"{runner.get('cpus', '?')} vCPUs, {runner.get('mem_gb', '?')} GB). Seconds (the hyperfine "
           "mean; ¹ marks a single run) and peak RSS (GNU time). \"(cached)\" rows are warm runs, "
           "each a hit on the tool's own load cache.\n"]
    for command in ("balance", "print", "register", "check"):
        out.append(f"#### {COMMAND_TITLES[command]}\n")
        out += command_table(sizes, command)
        out.append("")
    out.append("#### Throughput, first run (transactions per second, flat balance, cold)\n")
    rows = scaling_rows(history)
    cols = list(sizes)
    out.append("| tool | " + " | ".join(f"{_size_label(n)} txns" for n in cols) + " |")
    out.append("|---|" + "---:|" * len(cols))
    for tool, label in TOOLS:
        vals = {r["txns"]: r for r in rows if r["tool"] == tool}
        if vals:
            out.append(f"| {label} | " + " | ".join(_tps(vals.get(n)) for n in cols) + " |")
    out.append("")
    booking = latest_booking(history)
    if booking:
        out += booking_table(booking)
    nat = latest_by_size(history, "native")
    if nat:
        out.append("#### Beancount-native shape (rustledger and Beancount only)\n")
        for command in ("balance", "check"):
            if any(item["commands"].get(command) for item in nat.values()):
                out.append(f"{COMMAND_TITLES[command]}:\n")
                out += command_table(nat, command)
                out.append("")
    xc: dict[int, dict] = {}
    for item in sizes.values():
        for n, res in item["run"].get("crosscheck", {}).items():
            xc[int(n)] = res
    if xc:
        out.append("#### Flat balance cross-check (each tool against hledger)\n")
        out.append("| size | result | " + " | ".join(label for _, label in TOOLS) + " |")
        out.append("|---|---|" + "---|" * len(TOOLS))
        for n, res in sorted(xc.items()):
            cells = []
            for t, _ in TOOLS:
                e = res.get("tools", {}).get(t, {})
                cells.append(f"{e.get('status')}, {e.get('rows')} rows" if e.get("rows") is not None
                             else e.get("status", ""))
            out.append(f"| {_size_label(n)} | {res.get('status')} | " + " | ".join(cells) + " |")
        out.append("")
    last = sizes[max(sizes)]["run"]
    out.append("#### Versions\n")
    out += [f"- {k}: `{v}`" for k, v in sorted(last.get("versions", {}).items())]
    errs = [e for item in sizes.values() for e in item["run"].get("load_errors") or []]
    if errs:
        out.append("\n#### Load errors\n")
        out += [f"- {e}" for e in sorted(set(errs))]
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------


def strip_run(run: dict) -> dict:
    """A run as stored in bench-history.json: no stderr tails."""
    run = copy.deepcopy(run)
    for fam in run.get("families", {}).values():
        for res in fam.values():
            for tools in res.get("commands", {}).values():
                for modes in tools.values():
                    for cell in modes.values():
                        cell.pop("stderr", None)
    for cells in run.get("booking", {}).get("methods", {}).values():
        for cell in cells.values():
            if isinstance(cell, dict):
                cell.pop("stderr", None)
    if os.environ.get("GITHUB_RUN_ID"):
        run["run_id"] = os.environ["GITHUB_RUN_ID"]
    return run


def cmd_update(args: argparse.Namespace) -> None:
    badges = Path(args.badges)
    badges.mkdir(parents=True, exist_ok=True)
    runs = [json.loads(Path(p).read_text()) for p in args.results]

    hist_file = badges / "bench-history.json"
    history = json.loads(hist_file.read_text()) if hist_file.exists() else []
    history = (history + [strip_run(r) for r in runs])[-BENCH_HISTORY_LIMIT:]
    hist_file.write_text(json.dumps(history, indent=1))

    for kind in ("validation", "balance"):
        history_file = badges / f"{kind}-history.json"
        legacy = json.loads(history_file.read_text()) if history_file.exists() else []
        added = [e for e in (legacy_entry(r, kind) for r in runs) if e]
        if added:
            legacy = (legacy + added)[-HISTORY_LIMIT:]
            history_file.write_text(json.dumps(legacy, indent=2))

    write_charts(history, badges, args.png)
    tables = tables_markdown(history)
    (badges / "performance-tables.md").write_text(tables)
    print(tables)


def cmd_render(args: argparse.Namespace) -> None:
    history = json.loads(Path(args.history).read_text())
    for name in write_charts(history, Path(args.out), args.png):
        print(f"{args.out}/{name}-{{light,dark}}.svg" + (f", {name}.png" if args.png else ""))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    update = sub.add_parser("update", help="record runs, write the charts and tables")
    update.add_argument("--badges", required=True, help="directory holding the history files")
    update.add_argument("--png", action="store_true", help="also write each chart's PNG fallback")
    update.add_argument("results", nargs="+", help="results JSON files from run_bench.py")
    update.set_defaults(func=cmd_update)
    render = sub.add_parser("render", help="draw the charts from a bench-history.json, writing no history")
    render.add_argument("--history", required=True)
    render.add_argument("--out", required=True, help="directory for the charts")
    render.add_argument("--png", action="store_true", help="also write each chart's PNG fallback")
    render.set_defaults(func=cmd_render)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
