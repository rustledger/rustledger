#!/usr/bin/env python3
"""Record benchmark runs in the history files and render their charts and tables.

Used by `.github/workflows/bench.yml`; runnable locally on a run's artifacts:

    # Append the runs in results JSON files (written by run_bench.py) to the
    # history in <badges>, and write every chart spec and the tables from it.
    python3 .github/bench/render_charts.py update --badges badges results-*.json

    # Render one legacy history entry (default: the last) to a bar-chart spec,
    # e.g. to check that an entry from before warm runs existed still renders.
    python3 .github/bench/render_charts.py render \
        --history validation-history.json --kind validation --out spec.json

Files in <badges> (the `benchmarks` branch's `.github/badges/`):

- `bench-history.json` (new, schema 2): one entry per run with every cell,
  per family (`hledger` journals, `native` shape), size, command, tool and
  mode: `{ms, min_ms, runs, rss_mb, status, reason}`; plus `versions`,
  `runner`, `crosscheck` and `load_errors`. The nightly run records 10K and
  100K, the weekly one 1M.
- `validation-history.json`, `balance-history.json` (the README charts'
  series, kept in their original flat shape: `<tool>_ms` cold, `<tool>_warm_ms`
  warm). Each run with a 10K hledger-journal result appends its `check` and
  `balance` cells there, with `dataset` and `versions` added; entries without
  `dataset` timed the old generated 10K ledger, and entries without `cache`
  timed whatever cache state the warmup left (before #3103).
- `validation-chart.vega.json`, `balance-chart.vega.json`: the README's 10K
  cold/warm bars (template `chart-spec.json`).
- `throughput-chart.vl.json`: transactions per second against journal size,
  log-log, one line per tool, cold flat balance (as hledger's page).
- `memory-chart.vl.json`: peak RSS against size, same lines.
- `performance-tables.md`: the tables of `docs/reference/performance.md`.

Speedup labels on the bar charts compare each bar with Beancount 3's bar of
the SAME mode.
"""

from __future__ import annotations

import argparse
import copy
import json
import os
from datetime import datetime, timezone
from pathlib import Path

TEMPLATE = Path(__file__).with_name("chart-spec.json")
HISTORY_LIMIT = 90
BENCH_HISTORY_LIMIT = 200
LEGACY_SIZE = "10000"

KIND_COMMAND = {"validation": "check", "balance": "balance"}

# Drawing order (top to bottom), label and color of each tool on every chart.
TOOLS = [
    ("rustledger", "rustledger", "#00d4aa"),
    ("tackler", "Tackler (Rust)", "#3498db"),
    ("ledger", "ledger (C++)", "#9b59b6"),
    ("hledger", "hledger (Haskell)", "#e74c3c"),
    ("beancount", "beancount 3 (Python)", "#f4b942"),
    ("beancount2", "beancount 2 (Python)", "#c0882a"),
]
TOOL_LABEL = {t: label for t, label, _ in TOOLS}
TOOL_COLOR = {t: color for t, _, color in TOOLS}
# Tools with an on-disk load cache, i.e. whose warm run is a cache hit.
CACHED_TOOLS = ["rustledger", "beancount", "beancount2"]
COMMAND_TITLES = {
    "balance": "Flat balance report",
    "print": "Print",
    "register": "Register",
    "check": "Check (validate, no report)",
}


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


def versions_line(v: dict) -> str:
    if not v:
        return ""
    commit = v.get("rustledger_commit", "")
    # How the rledger binary was built (bench.yml's `build` job: as shipped).
    # Entries from before it was recorded were a plain `--release` build.
    build = v.get("rustledger_build", "")
    return (f"rustledger {commit[:9] or _version_number(v.get('rustledger', ''))}"
            f"{f' ({build})' if build else ''} · "
            f"Tackler {_version_number(v.get('tackler', ''))} · ledger {_version_number(v.get('ledger', ''))} · "
            f"hledger {_version_number(v.get('hledger', ''))} · "
            f"beancount {v.get('beancount', '?')} / {v.get('beancount2', '?')}")


# --------------------------------------------------------------------------
# Legacy 10K bar charts (README)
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
    for tool, _, _ in TOOLS:
        entry[f"{tool}_ms"] = _ms(cells.get(tool, {}).get("cold", {}).get("ms"))
    entry["cache"] = "cold"
    for tool, _, _ in TOOLS:
        entry[f"{tool}_warm_ms"] = _ms(cells.get(tool, {}).get("warm", {}).get("ms"))
    entry["warm_load_cache"] = list(CACHED_TOOLS)
    entry["dataset"] = "hledger-10ktxns-1kaccts"
    entry["versions"] = run.get("versions", {})
    return entry


def chart_values(entry: dict) -> list[dict]:
    """The `benchmarks` data rows for one history entry.

    A bar whose timing is missing or zero is left out, so an entry from before
    warm runs existed renders cold bars only (and an entry from before the
    cold switch renders its numbers as they were recorded).
    """
    cached = set(entry.get("warm_load_cache", ["rustledger", "beancount"]))
    rows = []
    for mode, suffix in (("cold", "_ms"), ("warm", "_warm_ms")):
        baseline = _ms(entry.get(f"beancount{suffix}"))
        for tool, label, color in TOOLS:
            time_ms = _ms(entry.get(f"{tool}{suffix}"))
            if time_ms <= 0:
                continue
            rows.append({
                "tool": tool,
                "label": label,
                "mode": mode,
                "time_ms": time_ms,
                "baseline_ms": baseline,
                "color": color,
                "cached": mode == "cold" or tool in cached,
            })
    order = {tool: i for i, (tool, _, _) in enumerate(TOOLS)}
    rows.sort(key=lambda r: (order[r["tool"]], r["mode"]))
    return rows


def render_spec(template: dict, kind: str, entry: dict) -> dict:
    """Fill a copy of the chart template with one entry's values."""
    spec = copy.deepcopy(template)
    rows = chart_values(entry)
    has_warm = any(r["mode"] == "warm" for r in rows)
    max_ms = max((r["time_ms"] for r in rows), default=1.0)
    shown = {r["tool"] for r in rows}
    cached = set(entry.get("warm_load_cache", ["rustledger", "beancount"]))
    uncached = [TOOL_LABEL[t].split(" (")[0] for t, _, _ in TOOLS if t in shown and t not in cached]
    notes = []
    if has_warm and uncached:
        notes.append(f"{', '.join(uncached)}: no load cache, their warm bar is a second run")
    if kind == "validation" and "dataset" in entry:
        notes.append("ledger: no validating command")
    signals = {
        "max_ms": max_ms,
        "bench_date": entry.get("date", ""),
        "footnote": " · ".join(notes),
        "versions": versions_line(entry.get("versions", {})),
    }
    for signal in spec.get("signals", []):
        if signal["name"] in signals:
            signal["value"] = signals[signal["name"]]
    for data in spec.get("data", []):
        if data["name"] == "benchmarks":
            data["values"] = rows
    # 75 px per tool, as the template's 300 px for the original four.
    spec["height"] = 75 * max(len(shown), 4)
    what = {"validation": "Validation: Parse + Check", "balance": "Balance Report: Parse + Compute"}[kind]
    if "dataset" in entry:
        spec["title"]["text"] = f"{what} (hledger's 10K-txn journal)"
    else:
        spec["title"]["text"] = f"{what} (10K transactions)"
    if "cache" not in entry:
        # Recorded before #3103: the `*_ms` fields timed whatever cache state
        # the warmup left, so they are neither cold nor warm in this sense.
        spec["title"]["subtitle"] = "recorded before cold/warm timing: cache state unknown"
    elif not has_warm:
        spec["title"]["subtitle"] = "cold: caches off, every run parses the whole file"
    return spec


# --------------------------------------------------------------------------
# Scaling charts (throughput, memory)
# --------------------------------------------------------------------------


def latest_by_size(history: list[dict], family: str = "hledger") -> dict[int, dict]:
    """The most recent run's cells for every size in the history."""
    out: dict[int, dict] = {}
    for run in history:
        for size, res in run.get("families", {}).get(family, {}).items():
            out[int(size)] = {"run": run, "commands": res.get("commands", {})}
    return dict(sorted(out.items()))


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


FONT = "JetBrains Mono, Fira Code, SF Mono, Menlo, monospace"


def _scaling_spec(title: str, subtitle: list[str], rows: list[dict], field: str, axis_title: str) -> dict:
    labels = [label for _, label, _ in TOOLS]
    colors = [TOOL_COLOR[t] for t, _, _ in TOOLS]
    sizes = sorted({r["txns"] for r in rows}) or [10000]
    return {
        "$schema": "https://vega.github.io/schema/vega-lite/v5.json",
        "width": 550,
        "height": 320,
        "background": "#0d1117",
        "padding": 12,
        "title": {"text": title, "subtitle": [s for s in subtitle if s], "color": "#e6edf3",
                  "subtitleColor": "#8b949e", "fontSize": 16, "subtitleFontSize": 12,
                  "font": FONT, "subtitleFont": FONT, "anchor": "start", "subtitlePadding": 6},
        "config": {
            "font": FONT,
            "axis": {"labelColor": "#8b949e", "titleColor": "#e6edf3", "gridColor": "#21262d",
                     "domainColor": "#30363d", "tickColor": "#30363d", "labelFontSize": 12,
                     "titleFontSize": 12},
            "legend": {"labelColor": "#e6edf3", "titleColor": "#e6edf3", "labelFontSize": 12,
                       "labelLimit": 260},
            "view": {"stroke": None},
        },
        "data": {"values": [r for r in rows if field in r]},
        "encoding": {
            "x": {"field": "txns", "type": "quantitative",
                  "scale": {"type": "log", "domain": [sizes[0] / 1.5, sizes[-1] * 1.5]},
                  "axis": {"title": "transactions in the journal (log scale)", "values": sizes,
                           "labelExpr": "datum.value >= 1000000 ? format(datum.value / 1000000, 'd') + 'M'"
                                        " : format(datum.value / 1000, 'd') + 'K'"}},
            "y": {"field": field, "type": "quantitative", "scale": {"type": "log"},
                  "axis": {"title": axis_title, "format": "~s"}},
            "color": {"field": "label", "type": "nominal", "title": None,
                      "scale": {"domain": labels, "range": colors}, "legend": {"orient": "right"}},
        },
        "layer": [
            {"mark": {"type": "line", "strokeWidth": 2.5}},
            {"mark": {"type": "point", "filled": True, "size": 60, "opacity": 1},
             "encoding": {"tooltip": [{"field": "label"}, {"field": "size"},
                                      {"field": field}, {"field": "date"}]}},
        ],
    }


def _killed_note(rows: list[dict]) -> str:
    killed = sorted({f"{TOOL_LABEL[r['tool']].split(' (')[0]} {r['size']}" for r in rows if r["status"] == "killed"})
    return ("no point where killed (over the time or memory cap): " + ", ".join(killed)) if killed else ""


def throughput_spec(history: list[dict]) -> dict:
    rows = scaling_rows(history)
    last = history[-1] if history else {}
    return _scaling_spec("Throughput: flat balance report, first run",
                         ["transactions per second, cold (no cache), higher is better",
                          versions_line(last.get("versions", {})), _killed_note(rows)],
                         rows, "tps", "transactions / second (log scale)")


def memory_spec(history: list[dict]) -> dict:
    rows = [dict(r, rss_bytes=r["rss_mb"] * 1024 * 1024) for r in scaling_rows(history) if "rss_mb" in r]
    last = history[-1] if history else {}
    return _scaling_spec("Memory: flat balance report, first run",
                         ["peak resident memory (GNU time), cold, lower is better",
                          versions_line(last.get("versions", {})), _killed_note(scaling_rows(history))],
                         rows, "rss_bytes", "peak RSS, bytes (log scale)")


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
    for tool, label, _ in TOOLS:
        for mode in ("cold", "warm"):
            if mode == "warm" and tool not in CACHED_TOOLS:
                continue  # a second run of the same thing, not a cache hit
            cells = [sizes[n]["commands"].get(command, {}).get(tool, {}).get(mode) for n in cols]
            if not any(cells):
                continue
            name = f"{label.split(' (')[0]}{' (cached)' if mode == 'warm' else ''}"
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


def tables_markdown(history: list[dict]) -> str:
    sizes = latest_by_size(history)
    if not sizes:
        return "No benchmark runs recorded yet.\n"
    runner = sizes[max(sizes)]["run"].get("runner", {})
    dates = sorted({item["run"].get("timestamp", "")[:10] for item in sizes.values()})
    out = [f"Measured {', '.join(dates)} on `{runner.get('os', '?')}` ({runner.get('cpu', '?')}, "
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
    for tool, label, _ in TOOLS:
        vals = {r["txns"]: r for r in rows if r["tool"] == tool}
        if vals:
            out.append(f"| {label.split(' (')[0]} | " + " | ".join(_tps(vals.get(n)) for n in cols) + " |")
    out.append("")
    nat = latest_by_size(history, "native")
    if nat:
        out.append("#### Beancount-native shape (rustledger and beancount only)\n")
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
        out.append("| size | result | " + " | ".join(TOOL_LABEL[t].split(" (")[0] for t, _, _ in TOOLS) + " |")
        out.append("|---|---|" + "---|" * len(TOOLS))
        for n, res in sorted(xc.items()):
            cells = []
            for t, _, _ in TOOLS:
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
    if os.environ.get("GITHUB_RUN_ID"):
        run["run_id"] = os.environ["GITHUB_RUN_ID"]
    return run


def cmd_update(args: argparse.Namespace) -> None:
    badges = Path(args.badges)
    badges.mkdir(parents=True, exist_ok=True)
    template = json.loads(TEMPLATE.read_text())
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
        if legacy:
            spec = render_spec(template, kind, legacy[-1])
            (badges / f"{kind}-chart.vega.json").write_text(json.dumps(spec, indent=2))

    (badges / "throughput-chart.vl.json").write_text(json.dumps(throughput_spec(history), indent=2))
    (badges / "memory-chart.vl.json").write_text(json.dumps(memory_spec(history), indent=2))
    tables = tables_markdown(history)
    (badges / "performance-tables.md").write_text(tables)
    print(tables)


def cmd_render(args: argparse.Namespace) -> None:
    template = json.loads(TEMPLATE.read_text())
    history = json.loads(Path(args.history).read_text())
    spec = render_spec(template, args.kind, history[args.index])
    Path(args.out).write_text(json.dumps(spec, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    update = sub.add_parser("update", help="record runs, write chart specs and tables")
    update.add_argument("--badges", required=True, help="directory holding the history files")
    update.add_argument("results", nargs="+", help="results JSON files from run_bench.py")
    update.set_defaults(func=cmd_update)
    render = sub.add_parser("render", help="render one legacy history entry to a chart spec")
    render.add_argument("--history", required=True)
    render.add_argument("--kind", required=True, choices=sorted(KIND_COMMAND))
    render.add_argument("--index", type=int, default=-1)
    render.add_argument("--out", required=True)
    render.set_defaults(func=cmd_render)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
