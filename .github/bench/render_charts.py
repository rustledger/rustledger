#!/usr/bin/env python3
"""Record a nightly benchmark run and render its Vega chart specs.

Used by `.github/workflows/bench.yml`; runnable locally to try a chart change:

    # CI mode: read tonight's timings from the environment, append them to
    # <badges>/{validation,balance}-history.json and write
    # <badges>/{validation,balance}-chart.vega.json from the new entries.
    python3 .github/bench/render_charts.py update --badges .github/badges

    # Render one history entry (default: the last) to a spec, e.g. to check
    # that an old entry, timed before warm runs existed, still renders.
    python3 .github/bench/render_charts.py render \
        --history validation-history.json --kind validation --out spec.json

Each chart has two bars per tool:

- cold: `BEANCOUNT_DISABLE_LOAD_CACHE=1`, so neither rledger's nor beancount's
  on-disk load cache is read or written and every run parses the whole file;
- warm: each tool's own load cache on and written before the timed runs, so
  every timed run of rledger and beancount is a cache hit. ledger and hledger
  have no load cache, so their warm run is just a second measurement of the
  same thing (listed in `warm_load_cache` as absent, and footnoted on the chart).

Speedup labels compare each bar with beancount's bar of the SAME mode.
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

TITLES = {
    "validation": "Validation: Parse + Check (10K transactions)",
    "balance": "Balance Report: Parse + Compute (10K transactions)",
}
# Env-var infix of each benchmark's step outputs (`RUSTLEDGER_VAL_MS`, ...).
ENV_INFIX = {"validation": "VAL", "balance": "BAL"}

# Drawing order (top to bottom), label and color of each tool.
TOOLS = [
    ("rustledger", "rustledger", "#00d4aa"),
    ("ledger", "ledger (C++)", "#9b59b6"),
    ("hledger", "hledger (Haskell)", "#e74c3c"),
    ("beancount", "beancount (Python)", "#f4b942"),
]
# Tools with an on-disk load cache, i.e. whose warm run is a cache hit.
CACHED_TOOLS = ["rustledger", "beancount"]
FOOTNOTE = "ledger and hledger have no load cache: their warm bar is a second run"


def _ms(value) -> float:
    """A timing as float ms; missing, empty or unparsable reads as 0 (no data)."""
    try:
        return float(value or 0)
    except (TypeError, ValueError):
        return 0.0


def entry_from_env(kind: str, now: datetime) -> dict:
    """Tonight's history entry for `kind`, from the bench steps' outputs."""
    infix = ENV_INFIX[kind]
    entry = {
        "date": now.strftime("%Y-%m-%d"),
        "timestamp": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    # Cold fields keep their original names, so every existing reader works.
    for tool, _, _ in TOOLS:
        entry[f"{tool}_ms"] = _ms(os.environ.get(f"{tool.upper()}_{infix}_MS"))
    # `cache` marks the series break: entries without it timed a cache hit in
    # the `*_ms` fields; entries with 'cold' parse every run there.
    entry["cache"] = "cold"
    for tool, _, _ in TOOLS:
        entry[f"{tool}_warm_ms"] = _ms(os.environ.get(f"{tool.upper()}_WARM_{infix}_MS"))
    entry["warm_load_cache"] = list(CACHED_TOOLS)
    return entry


def chart_values(entry: dict) -> list[dict]:
    """The `benchmarks` data rows for one history entry.

    A bar whose timing is missing or zero is left out, so an entry from before
    warm runs existed renders cold bars only (and an entry from before the
    cold switch renders its numbers as they were recorded).
    """
    cached = set(entry.get("warm_load_cache", CACHED_TOOLS))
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
    # Group by tool in drawing order, cold above warm.
    order = {tool: i for i, (tool, _, _) in enumerate(TOOLS)}
    rows.sort(key=lambda r: (order[r["tool"]], r["mode"]))
    return rows


def render_spec(template: dict, kind: str, entry: dict) -> dict:
    """Fill a copy of the chart template with one entry's values."""
    spec = copy.deepcopy(template)
    rows = chart_values(entry)
    has_warm = any(r["mode"] == "warm" for r in rows)
    max_ms = max((r["time_ms"] for r in rows), default=1.0)
    signals = {
        "max_ms": max_ms,
        "bench_date": entry.get("date", ""),
        "footnote": FOOTNOTE if has_warm else "",
    }
    for signal in spec.get("signals", []):
        if signal["name"] in signals:
            signal["value"] = signals[signal["name"]]
    for data in spec.get("data", []):
        if data["name"] == "benchmarks":
            data["values"] = rows
    spec["title"]["text"] = TITLES[kind]
    if "cache" not in entry:
        # Recorded before #3103: the `*_ms` fields timed whatever cache state
        # the warmup left, so they are neither cold nor warm in this sense.
        spec["title"]["subtitle"] = "recorded before cold/warm timing: cache state unknown"
    elif not has_warm:
        spec["title"]["subtitle"] = "cold: caches off, every run parses the whole file"
    return spec


def cmd_update(args: argparse.Namespace) -> None:
    badges = Path(args.badges)
    template = json.loads(TEMPLATE.read_text())
    now = datetime.now(timezone.utc)
    for kind in ("validation", "balance"):
        history_file = badges / f"{kind}-history.json"
        history = json.loads(history_file.read_text()) if history_file.exists() else []
        entry = entry_from_env(kind, now)
        history.append(entry)
        history = history[-HISTORY_LIMIT:]
        history_file.write_text(json.dumps(history, indent=2))

        spec = render_spec(template, kind, entry)
        (badges / f"{kind}-chart.vega.json").write_text(json.dumps(spec, indent=2))

        print(f"\n{TITLES[kind]}  (ms, cold / warm)")
        for tool, label, _ in TOOLS:
            print(f"  {label:<20} {entry[f'{tool}_ms']:>8} / {entry[f'{tool}_warm_ms']}")


def cmd_render(args: argparse.Namespace) -> None:
    template = json.loads(TEMPLATE.read_text())
    history = json.loads(Path(args.history).read_text())
    spec = render_spec(template, args.kind, history[args.index])
    Path(args.out).write_text(json.dumps(spec, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="cmd", required=True)
    update = sub.add_parser("update", help="record tonight's run, write chart specs")
    update.add_argument("--badges", required=True, help="directory holding the history files")
    update.set_defaults(func=cmd_update)
    render = sub.add_parser("render", help="render one history entry to a chart spec")
    render.add_argument("--history", required=True)
    render.add_argument("--kind", required=True, choices=sorted(TITLES))
    render.add_argument("--index", type=int, default=-1)
    render.add_argument("--out", required=True)
    render.set_defaults(func=cmd_render)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
