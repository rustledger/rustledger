#!/usr/bin/env python3
"""Cross-tool wall-clock benchmark: rledger against ledger, hledger, beancount and Tackler.

Run by `.github/workflows/bench.yml`; runnable locally with the tools installed:

    python3 .github/bench/run_bench.py --work ~/.cache/bench --sizes 10000 \
        --native-sizes 10000 --out results.json

It follows hledger's comparison of plain text accounting apps
(https://hledger.org/PERFORMANCE.html#other-apps), so the numbers can be set
beside it:

- Data (`hledger` family). hledger's own synthetic journals,
  `generatejournal N 1000 10` (`examples/*txns-1kaccts.journal`): N two-posting
  transactions over 1000 accounts, 26 commodities, a cost on two postings in
  three and N `P` price directives. `generatejournal.py` writes them (a
  byte-for-byte port, proven against the copy hledger commits; see there).
  ledger and hledger read the journal itself. rledger and beancount read
  `hledger print --export -O beancount` of it, and Tackler reads `hledger
  print` of it with each description quoted (`'`), `@@` written as `=` and no
  price directives (Tackler keeps prices in a separate database), as on
  hledger's page. One step hledger's page leaves out is needed by both
  conversions: the generated top-level account names are hex numbers (`1`,
  `b`, ...), which neither beancount (whose roots must be Assets, Liabilities,
  ...) nor Tackler (whose roots must start with a letter) accepts, so the
  conversions put every account under `Assets:` (`--alias '/^/=Assets:'`).
  hledger also renames each one-letter commodity for beancount (`A` -> `AA`,
  `L` -> `HNL`, ...); the cross-check maps both back.
- Data (`native` family). `scripts/gen-profile-workload.py native`: lots
  sold at dated costs, metadata, balance assertions and prices, the features
  the hledger journals lack. beancount syntax, so rledger and beancount only.
- Data (booking, `--booking-size`). `gen_booking.py N METHOD`: a seeded,
  lot-heavy ledger (repeated buys of four commodities at varying costs,
  partial sells), one variant per booking method (STRICT, FIFO, LIFO, HIFO,
  AVERAGE) set by `option "booking_method"`, and `gen_booking.py N METHOD
  --hledger`, the same transactions as an hledger 2 journal whose
  brokerage account carries the matching cost basis method (`lots:` tag;
  STRICT is SPECID, each sell naming its lots). Only `check`, only cold (a
  cache hit would skip booking; hledger has no cache), rledger, beancount
  and hledger (`hledger check`, whose default `lots` check runs hledger 2's
  lot tracking and gain calculation: about half its time here, against
  `check -I`). Tackler does no lot booking, and ledger's lot matching has
  no booking method to set. Every method must load without errors in every
  tool, and each tool must agree with rledger on every account's balance
  (the realized gains depend on the lots chosen); hledger must also agree
  on every sale's gain (`BOOKING_ROUNDED_GAINS`: AVERAGE to the cent), or
  the run fails. The one exception is `KNOWN_UNSUPPORTED`, a method a tool
  does not implement, which must fail with exactly that tool's own error
  for it.
- Commands, per tool where it has one: flat `balance`, `print`, `register`,
  and `check`, a run that validates the file and reports nothing.
- Modes. COLD: `BEANCOUNT_DISABLE_LOAD_CACHE=1` (beancount's variable, which
  rledger honors too) and no cache file, so every run parses. WARM: each
  tool's own load cache on and written first (rledger's `.FILE.cache`,
  beancount's `.FILE.picklecache` via `beancount_cache.py seed`), and proven
  hit afterwards. ledger, hledger and Tackler have no load cache: at the
  smallest size their warm cell is a plain second measurement (kept so the
  README's 10K charts keep every bar); above it they are not run warm, as it
  would only repeat the cold number.
- Timing. Every cell first runs once under a watchdog that kills it past
  `--cap-seconds` of wall clock or `--cap-gb` of resident memory (the process
  tree's), as hledger's page kills runs over 5 minutes or 10 GB; a killed
  cell is recorded as `killed`, not a failure. That run's GNU `time -v` peak
  RSS is the cell's memory. Then
  hyperfine times it up to `--runs-by-size` more times, as many as fit in
  `CELL_BUDGET_S`, and the cell's time is hyperfine's mean; where fewer than
  two fit, and at sizes with one run, the watchdog run's wall time is used.
- Cross-check. Each tool's flat balance is normalized to (account,
  commodity) -> amount, each account's OWN balance (ledger's `--flat` totals
  include subaccounts, so they are differenced), and compared exactly with
  hledger's. Every disagreement not listed in `KNOWN_GAPS` fails the run.

Writes one JSON document (`--out`) that `render_charts.py update` turns into
history entries, charts and the tables of `docs/reference/performance.md`.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from decimal import ROUND_HALF_EVEN, Decimal, InvalidOperation
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
GENERATOR = HERE / "generatejournal.py"
NATIVE_GENERATOR = REPO / "scripts" / "gen-profile-workload.py"
BOOKING_GENERATOR = HERE / "gen_booking.py"
BOOKING_METHODS = ["STRICT", "FIFO", "LIFO", "HIFO", "AVERAGE"]
# The tools timed on the booking ledger: rledger and beancount read
# gen_booking.py's beancount variant, hledger its `--hledger` journal (the
# same transactions, the method set by a `lots:` tag; see gen_booking.py).
BOOKING_TOOLS = ("rustledger", "beancount", "hledger")
# The account each sell's realized gain is booked to (gen_booking.py).
BOOKING_GAIN_ACCOUNT = "Income:Gains"
# Each sale's gain, in order (one transaction a day, so the date identifies it).
BOOKING_GAINS_QUERY = f"select date, str(number) as n where account = '{BOOKING_GAIN_ACCOUNT}'"
# Methods whose gains hledger and rledger book at different precisions, so the
# cross-check compares each sale's gain to the cent instead of exactly.
# AVERAGE: the pool's average cost is non-terminating; beancount's
# interpolation (rledger's too) books the gain posting rounded to the cent,
# while hledger books the exact gain and only shows it rounded ("Gains" in
# hledger's manual: "hledger then uses the exact calculated gain"). Every
# sale agrees to the cent, but the gain account's total differs by the
# accumulated sub-cent remainders, so that total is compared as the sum of
# hledger's rounded gains. Every other method's gains are whole cents in
# both tools and are compared exactly.
BOOKING_ROUNDED_GAINS = {"AVERAGE"}
CENT = Decimal("0.01")
# hledger shows amounts at the commodity's display precision (USD: 2
# decimals); the cross-check reads them at 18, enough to see every digit of
# the exact methods' gains and to round AVERAGE's once.
HLEDGER_EXACT = ["-c", "1.000000000000000000 USD"]
# (tool, method) -> the error the tool reports for every reduction under a
# booking method it does not implement. That cell is recorded as
# `unsupported` only if the tool's output holds this error and no other;
# any other error, or a run that passes, is handled as for any method.
# Beancount 3 declares AVERAGE but rejects every reduction under it
# (beancount/parser/booking_method.py, `booking_method_AVERAGE`).
KNOWN_UNSUPPORTED = {("beancount", "AVERAGE"): "AVERAGE method is not supported"}

COMMANDS = ["balance", "print", "register", "check"]
# Wall-clock budget for one cell's hyperfine runs: a cell gets as many runs
# (up to its size's maximum) as fit, and none past its watchdog run when two
# do not fit. A beancount register at 100K takes about a minute a run on a CI
# runner, and repeating it would not tighten a number whose noise is the
# runner's anyway; a 10 ms rledger run gets the full count.
CELL_BUDGET_S = 15.0
BEANCOUNT_QUERY = "select account, sum(position) group by account"
# The exact per-currency numbers, for the cross-check. Every balance report
# of the beancount family renders each amount at its currency's display
# precision (beancount's display context: the most common precision in the
# file), which is right for reading and useless for comparing: on these
# journals `bean-query ... sum(position)` and `rledger report balances` (its
# CSV and JSON too) show -637.31 HH as -637. `str()` of the sum is exact in
# both (older beancount wrote it `Decimal('-637.31')`; the parser takes either).
BEANCOUNT_XCHECK_QUERY = "select account, currency, str(sum(number)) as n group by account, currency"

# Disagreements the cross-check tolerates, tool -> reason. Empty: every tool
# agrees exactly. (Tackler's dropped price directives would belong here if
# they changed a balance; they don't, since flat balances are in units.)
KNOWN_GAPS: dict[str, str] = {}


@dataclass
class Tool:
    key: str
    label: str
    reads: str  # "journal" | "beancount" | "tackler"
    cache: bool  # has an on-disk load cache (warm runs are cache hits)
    families: tuple[str, ...] = ("hledger",)
    notes: dict[str, str] = field(default_factory=dict)


TOOLS = [
    Tool("rustledger", "rustledger", "beancount", True, ("hledger", "native")),
    Tool("ledger", "Ledger", "journal", False,
         notes={"check": "`ledger source`: parses the journal and checks it for "
                "errors (balancing, balance assertions), printing nothing when "
                "it is clean",
                "balance": "`--flat` lists each account's subaccount-inclusive "
                "total (not its own balance, as the others do), slightly more work"}),
    Tool("hledger", "hledger", "journal", False),
    Tool("tackler", "Tackler", "tackler", False,
         notes={"register": "a running balance per account in one commodity, "
                "much less to render than the others' running totals",
                "print": "`--exports identity`, written to a file",
                "check": "a run with no reports or exports"}),
    Tool("beancount", "Beancount 3", "beancount", True, ("hledger", "native")),
]
# The tools that read beancount syntax, each with its own copy of every file
# (a load cache is named after its file).
BEANCOUNT_READERS = ("rustledger", "beancount")
TOOL_BY_KEY = {t.key: t for t in TOOLS}


@dataclass
class Bins:
    rledger: str
    ledger: str
    hledger: str
    tackler: str
    hyperfine: str
    bc3: Path  # venv bin dir holding bean-check / bean-query / python


def tool_argv(tool: str, command: str, files: dict[str, Path], bins: Bins, workdir: Path) -> list[str] | None:
    """The benchmarked command line, or None where the tool has no such report."""
    j, t = str(files.get("journal", "")), str(files.get("tackler", ""))
    b = str(files.get(tool, ""))
    if tool == "rustledger":
        sub = {"balance": ["report", b, "balances"], "print": ["report", b, "journal"],
               "register": ["report", b, "register"], "check": ["check", b]}
        return [bins.rledger, *sub[command]]
    if tool == "beancount":
        if command == "check":
            return [str(bins.bc3 / "bean-check"), b]
        query = {"balance": BEANCOUNT_QUERY, "print": "print", "register": "journal"}[command]
        return [str(bins.bc3 / "bean-query"), b, query]
    if tool == "ledger":
        # --args-only: no ~/.ledgerrc or LEDGER_* environment.
        # `source` checks the -f journal and exits non-zero on an error,
        # printing nothing when it is clean (`ledger source FILE` without -f
        # refuses: "No journal file was specified").
        sub = {"balance": ["balance", "--flat"], "print": ["print"], "register": ["register"],
               "check": ["source"]}
        return [bins.ledger, "--args-only", "-f", j, *sub[command]]
    if tool == "hledger":
        # -n: no hledger.conf.
        return [bins.hledger, "-n", "-f", j, command]
    if tool == "tackler":
        base = [bins.tackler, "--config", str(workdir / "tackler" / "tackler.toml"), "--input.file", t]
        return base + {
            "balance": ["--reports", "balance"],
            "register": ["--reports", "register"],
            "print": ["--exports", "identity", "--output.dir", str(workdir / "tackler" / "out"),
                      "--output.prefix", "identity"],
            "check": [],
        }[command]
    raise KeyError(tool)


def leftovers(tool: str, command: str, workdir: Path) -> list[Path]:
    """Files a run writes that must not exist before the next one: Tackler
    refuses to overwrite its own export."""
    if tool == "tackler" and command == "print":
        return [workdir / "tackler" / "out" / "identity.identity.txn"]
    return []


def xcheck_argv(tool: str, files: dict[str, Path], bins: Bins, workdir: Path) -> list[str]:
    """The machine-readable flat balance the cross-check parses."""
    if tool == "rustledger":
        return [bins.rledger, "query", "-f", "csv", str(files[tool]), BEANCOUNT_XCHECK_QUERY]
    if tool == "beancount":
        return [str(bins.bc3 / "bean-query"), "-f", "csv", str(files[tool]), BEANCOUNT_XCHECK_QUERY]
    if tool == "hledger":
        return [bins.hledger, "-n", "-f", str(files["journal"]), "balance", "-O", "csv"]
    argv = tool_argv(tool, "balance", files, bins, workdir)
    assert argv is not None
    return argv


TACKLER_TOML = """\
# Written by .github/bench/run_bench.py. Non-strict (the journals declare no
# chart of accounts), every account in every report, flat balances, and the
# scale wide enough to print every amount exactly.
[kernel]
strict = false
audit = { mode = false, hash = "SHA-256" }
ext-id = { unique = false }
timestamp = { default-time = 00:00:00, timezone = { name = "UTC" } }

[kernel.input]
storage = "fs"
fs = { path = "..", dir = "txns", ext = "txn" }

[transaction]
accounts = { path = "none" }
commodities = { path = "none" }
tags = { path = "none" }

[report]
report-timezone = "UTC"
scale = { min = 2, max = 7 }
formats = [ "txt" ]
accounts = [ ]
targets = [ ]
balance = { title = "Balance Report", type = "flat" }
balance-group = { title = "Balance Group Report", type = "flat", group-by = "month" }
register = { title = "Register Report" }

[export]
targets = [ ]
equity = { accounts = [ ], equity-account = "Equity:Balance" }
"""

HLEDGER_ALIAS = "/^/=Assets:"
# GNU time (`time -v`'s "Maximum resident set size" is its `%M`).
TIME_BIN = os.environ.get("GNU_TIME", "/usr/bin/time")


def log(msg: str) -> None:
    print(msg, flush=True)


# --------------------------------------------------------------------------
# Running a command under the watchdog
# --------------------------------------------------------------------------


@dataclass
class Capped:
    status: str  # ok | error | killed
    wall_s: float
    rss_kb: int
    rc: int | None
    reason: str = ""
    stderr_tail: str = ""


def _session_rss_kb(sid: int) -> int:
    """Resident memory of every process in session `sid`, in KB."""
    total = 0
    page_kb = os.sysconf("SC_PAGE_SIZE") // 1024
    for entry in os.scandir("/proc"):
        if not entry.name.isdigit():
            continue
        try:
            with open(f"/proc/{entry.name}/stat", "rb") as f:
                stat = f.read()
            # Fields after the parenthesized comm: state ppid pgrp session ...
            fields = stat[stat.rindex(b")") + 2:].split()
            if int(fields[3]) != sid:
                continue
            with open(f"/proc/{entry.name}/statm", "rb") as f:
                total += int(f.read().split()[1]) * page_kb
        except (OSError, ValueError, IndexError):
            continue
    return total


def run_capped(argv: list[str], env: dict[str, str], cap_s: float, cap_kb: int,
               stdout: Path | None = None, scratch: Path | None = None) -> Capped:
    """Run once under GNU time, killing the process tree past either cap."""
    scratch = scratch or Path(os.environ.get("RUNNER_TEMP", "."))
    timef = scratch / "gnu-time.out"
    errf = scratch / "stderr.out"
    timef.unlink(missing_ok=True)
    cmd = [TIME_BIN, "-f", "%e %M %x", "-o", str(timef), *argv]
    out = open(stdout, "wb") if stdout else open(os.devnull, "wb")
    with out, open(errf, "wb") as err:
        start = time.monotonic()
        proc = subprocess.Popen(cmd, env=env, stdout=out, stderr=err, start_new_session=True)
        peak, killed = 0, ""
        while proc.poll() is None:
            elapsed = time.monotonic() - start
            time.sleep(0.05 if elapsed < 5 else 0.2)
            rss = _session_rss_kb(proc.pid)
            peak = max(peak, rss)
            if rss > cap_kb:
                killed = f"over {cap_kb / 1024 / 1024:.0f} GB"
            elif time.monotonic() - start > cap_s:
                killed = f"over {cap_s / 60:.0f} min" if cap_s >= 60 else f"over {cap_s:.0f} s"
            if killed:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    # The group already exited between the check and the kill.
                    pass
                proc.wait()
                break
        wall = time.monotonic() - start
    tail = errf.read_text(errors="replace")[-2000:] if errf.exists() else ""
    if killed:
        return Capped("killed", wall, peak, None, killed, tail)
    try:
        e, m, x = timef.read_text().strip().splitlines()[-1].split()
        wall_s, rss_kb, rc = float(e), int(m), int(x)
    except (OSError, ValueError, IndexError):
        return Capped("error", wall, peak, proc.returncode, "no GNU time output", tail)
    if rc != 0:
        return Capped("error", wall_s, rss_kb, rc, f"exit {rc}", tail)
    return Capped("ok", wall_s, rss_kb, 0, "", "")


def hyperfine_mean_ms(bins: Bins, argv: list[str], env: dict[str, str], runs: int, scratch: Path,
                      remove: list[Path]) -> tuple[float, float]:
    """Mean and min wall clock (ms) of `runs` hyperfine runs, no shell.

    The timed command runs without a shell (`--shell=none`, hyperfine 2's
    default, kept explicit); `--prepare` always runs in `sh` (hyperfine 2), so
    it is quoted for one.
    """
    export = scratch / "hyperfine.json"
    prepare = ["--prepare", shlex.join(["rm", "-f", *map(str, remove)])] if remove else []
    subprocess.run(
        [bins.hyperfine, "--shell=none", "--warmup", "0", "--runs", str(runs), "--style", "basic",
         *prepare, "--export-json", str(export), shlex.join(argv)],
        env=env, check=True, stdout=subprocess.DEVNULL,
    )
    return hyperfine_wall_clock_ms(json.loads(export.read_text()))


def hyperfine_wall_clock_ms(export: dict) -> tuple[float, float]:
    """Mean and min wall clock (ms) of the first result of a hyperfine --export-json.

    Schema version 2 (hyperfine 2.x): a result's statistics are under
    `summary.<metric>`, the wall clock's `summary.time_wall_clock`, in
    seconds. Any other schema fails loudly instead of reading a wrong field.

    >>> hyperfine_wall_clock_ms({"schema_version": 2, "results": [{"summary": {
    ...     "time_wall_clock": {"unit": "second", "mean": 0.25, "min": 0.125}}}]})
    (250.0, 125.0)
    >>> hyperfine_wall_clock_ms({"results": [{"mean": 0.25, "min": 0.125}]})
    Traceback (most recent call last):
    ...
    SystemExit: unexpected hyperfine --export-json schema None (run_bench.py reads version 2: hyperfine 2.x, pinned in install-tools.sh)
    """
    schema = export.get("schema_version")
    if schema != 2:
        raise SystemExit(f"unexpected hyperfine --export-json schema {schema!r} "
                         "(run_bench.py reads version 2: hyperfine 2.x, pinned in install-tools.sh)")
    wall = export["results"][0]["summary"]["time_wall_clock"]
    if wall.get("unit") != "second":
        raise SystemExit(f"unexpected hyperfine wall-clock unit {wall.get('unit')!r}")
    return wall["mean"] * 1000, wall["min"] * 1000


# --------------------------------------------------------------------------
# Data
# --------------------------------------------------------------------------


def write_tackler(journal_print: str, dest: Path) -> None:
    """hledger print -> Tackler: quote descriptions with `'`, `@@` as `=`."""
    header = re.compile(r"^(\d{4}-\d{2}-\d{2}) (.+)$")
    with open(dest, "w", encoding="utf-8") as out:
        for line in journal_print.splitlines():
            m = header.match(line)
            if m:
                line = f"{m.group(1)} '{m.group(2)}"
            else:
                line = line.replace(" @@ ", " = ")
            out.write(line + "\n")


def commodity_map(bins: Bins, scratch: Path) -> dict[str, str]:
    """How `hledger print -O beancount` renames each commodity A..Z."""
    letters = [chr(c) for c in range(ord("A"), ord("Z") + 1)]
    src = scratch / "commodities.journal"
    src.write_text("".join(f"2000-01-01 t{c}\n  a:{c}  1 {c}\n  b:{c}  -1 {c}\n\n" for c in letters))
    out = subprocess.run([bins.hledger, "-n", "-f", str(src), "--alias", HLEDGER_ALIAS, "print", "-O", "beancount"],
                         check=True, capture_output=True, text=True).stdout
    mapping = {}
    # hledger capitalizes each account segment for beancount (`a` -> `A`).
    for m in re.finditer(r"Assets:a:(\S+)\s+1 (\S+)", out, re.IGNORECASE):
        mapping[m.group(2)] = m.group(1)
    missing = set(letters) - set(mapping.values())
    if missing:
        raise SystemExit(f"could not learn hledger's beancount names for {sorted(missing)}")
    return mapping  # beancount name -> journal name


def prepare_hledger(n: int, root: Path, bins: Bins) -> dict[str, Path]:
    d = root / f"hledger-{n}"
    d.mkdir(parents=True, exist_ok=True)
    journal = d / f"{n}txns-1kaccts.journal"
    with open(journal, "wb") as f:
        subprocess.run([sys.executable, str(GENERATOR), str(n), "1000", "10"], stdout=f, check=True)
    bean = d / "converted.beancount"
    subprocess.run([bins.hledger, "-n", "-f", str(journal), "--alias", HLEDGER_ALIAS,
                    "print", "--export", "-o", str(bean)], check=True)
    printed = subprocess.run([bins.hledger, "-n", "-f", str(journal), "--alias", HLEDGER_ALIAS, "print"],
                             check=True, capture_output=True, text=True).stdout
    tackler = d / "journal.txn"
    write_tackler(printed, tackler)
    files = {"journal": journal, "tackler": tackler}
    # One copy per beancount-reading tool: each load cache is named after the
    # file, and one tool's cache must not stand in for the other's.
    for tool in BEANCOUNT_READERS:
        files[tool] = d / f"{tool}.beancount"
        shutil.copyfile(bean, files[tool])
    return files


def prepare_native(n: int, root: Path) -> dict[str, Path]:
    d = root / f"native-{n}"
    d.mkdir(parents=True, exist_ok=True)
    src = d / "native.beancount"
    with open(src, "wb") as f:
        subprocess.run([sys.executable, str(NATIVE_GENERATOR), "native", str(n)], stdout=f, check=True)
    files = {}
    for tool in BEANCOUNT_READERS:
        files[tool] = d / f"{tool}.beancount"
        shutil.copyfile(src, files[tool])
    return files


def cache_files(path: Path) -> list[Path]:
    return [path.with_name(f".{path.name}.cache"), path.with_name(f".{path.name}.picklecache")]


def clear_caches(files: dict[str, Path]) -> None:
    for tool in BEANCOUNT_READERS:
        if tool in files:
            for c in cache_files(files[tool]):
                c.unlink(missing_ok=True)


# --------------------------------------------------------------------------
# Cross-check
# --------------------------------------------------------------------------


Balances = dict[tuple[str, str], Decimal]


def _add(acc: Balances, account: str, commodity: str, amount: str) -> None:
    try:
        value = Decimal(amount.replace(",", ""))
    except InvalidOperation:
        raise ValueError(f"bad amount {amount!r} for {account} {commodity}") from None
    key = (account, commodity)
    acc[key] = acc.get(key, Decimal(0)) + value


def parse_bql_csv(text: str) -> Balances:
    """`BEANCOUNT_XCHECK_QUERY` as CSV (rledger, beancount)."""
    acc: Balances = {}
    rows = csv.reader(io.StringIO(text))
    next(rows, None)
    for row in rows:
        if len(row) >= 3 and row[2].strip():
            number = row[2].strip()
            m = re.fullmatch(r"Decimal\('(.*)'\)", number)
            _add(acc, row[0].strip(), row[1].strip(), m.group(1) if m else number)
    return acc


def parse_hledger_csv(text: str) -> Balances:
    acc: Balances = {}
    rows = csv.reader(io.StringIO(text))
    next(rows, None)
    for row in rows:
        if len(row) < 2 or row[0] in ("Total:", "total"):
            continue
        for amount in row[1].split(", "):
            parts = amount.strip().split()
            if len(parts) == 2:
                _add(acc, row[0], parts[1].strip('"'), parts[0])
    return acc


_LEDGER_LINE = re.compile(r"^\s*(-?[\d,]*\.?\d+)\s+(\S+)(?:\s{2,}(\S.*))?$")


def parse_ledger_flat(text: str) -> Balances:
    """`ledger balance --flat`: each account's amounts, one commodity a line,
    the account name on the block's last line; the totals after `----`.
    Those are subaccount-INCLUSIVE totals, differenced here into each
    account's own balance (missing accounts have a zero total)."""
    inclusive: Balances = {}
    block: list[tuple[str, str]] = []
    for line in text.splitlines():
        if line.startswith("-----"):
            break
        m = _LEDGER_LINE.match(line)
        if not m:
            continue
        block.append((m.group(2), m.group(1)))
        if m.group(3):
            for commodity, amount in block:
                _add(inclusive, m.group(3).strip(), commodity, amount)
            block = []
    own: Balances = dict(inclusive)
    for (account, commodity), value in inclusive.items():
        if ":" in account:
            parent = account.rsplit(":", 1)[0]
            own[(parent, commodity)] = own.get((parent, commodity), Decimal(0)) - value
    return own


_TACKLER_LINE = re.compile(r"^\s*(-?[\d.]+)\s+(\S+)\s+(\S+)\s*$")


def parse_tackler_flat(text: str) -> Balances:
    acc: Balances = {}
    in_body = False
    for line in text.splitlines():
        if line.startswith("-----"):
            in_body = True
            continue
        if line.startswith("====="):
            break
        if in_body:
            m = _TACKLER_LINE.match(line)
            if m:
                _add(acc, m.group(3), m.group(2), m.group(1))
    return acc


PARSERS = {
    "rustledger": parse_bql_csv,
    "beancount": parse_bql_csv,
    "hledger": parse_hledger_csv,
    "ledger": parse_ledger_flat,
    "tackler": parse_tackler_flat,
}


def normalize(tool: str, bal: Balances, cmap: dict[str, str]) -> Balances:
    """To the journal's own names (no `Assets:` root, one-letter commodities);
    zero balances dropped, as not every tool lists them. Account names are
    compared lowercased: hledger capitalizes each segment for beancount
    (`b:c` -> `B:C`), and the journals' names are all lowercase hex."""
    out: Balances = {}
    renamed = TOOL_BY_KEY[tool].reads in ("beancount", "tackler")
    for (account, commodity), value in bal.items():
        if renamed:
            account = account.removeprefix("Assets:")
        if TOOL_BY_KEY[tool].reads == "beancount":
            commodity = cmap.get(commodity, commodity)
        if value != 0:
            key = (account.lower(), commodity)
            out[key] = out.get(key, Decimal(0)) + value
    return {k: v for k, v in out.items() if v != 0}


def crosscheck(n: int, files: dict[str, Path], tools: list[str], bins: Bins, workdir: Path,
               cmap: dict[str, str], cap_s: float, cap_kb: int) -> dict:
    env = dict(os.environ, BEANCOUNT_DISABLE_LOAD_CACHE="1")
    clear_caches(files)
    normalized: dict[str, Balances] = {}
    result: dict = {"reference": "hledger", "tools": {}}
    for tool in tools:
        outf = workdir / f"xcheck-{tool}-{n}.out"
        run = run_capped(xcheck_argv(tool, files, bins, workdir), env, cap_s, cap_kb, stdout=outf, scratch=workdir)
        if run.status != "ok":
            result["tools"][tool] = {"status": "not run", "reason": f"{run.status}: {run.reason}"}
            continue
        try:
            normalized[tool] = normalize(tool, PARSERS[tool](outf.read_text()), cmap)
        except ValueError as e:
            result["tools"][tool] = {"status": "fail", "reason": f"unparsable output: {e}"}
    ref = normalized.get("hledger")
    if ref is None:
        result["status"] = "fail"
        result["reason"] = "no hledger balance to compare against"
        return result
    failed = False
    for tool, bal in normalized.items():
        diff = sorted(k for k in set(ref) | set(bal) if ref.get(k) != bal.get(k))
        entry = {"status": "pass" if not diff else "fail", "rows": len(bal), "mismatches": len(diff),
                 "totals": {c: str(sum((v for (a, cc), v in bal.items() if cc == c), Decimal(0)))
                            for c in sorted({c for _, c in bal})}}
        if diff:
            entry["examples"] = [f"{a} {c}: hledger {ref.get((a, c))} vs {bal.get((a, c))}" for a, c in diff[:5]]
            if tool in KNOWN_GAPS:
                entry["status"] = "known gap"
                entry["reason"] = KNOWN_GAPS[tool]
            else:
                failed = True
        result["tools"][tool] = entry
    for tool, entry in result["tools"].items():
        if entry["status"] == "fail":
            failed = True
    result["status"] = "fail" if failed else "pass"
    clear_caches(files)
    return result


# --------------------------------------------------------------------------
# Measuring
# --------------------------------------------------------------------------


def seed_cache(tool: str, files: dict[str, Path], bins: Bins, env: dict[str, str],
               cap_s: float, cap_kb: int, scratch: Path) -> Capped:
    path = files[tool]
    if tool == "rustledger":
        return run_capped([bins.rledger, "check", str(path)], env, cap_s, cap_kb, scratch=scratch)
    return run_capped([str(bins.bc3 / "python"), str(HERE / "beancount_cache.py"), "seed", str(path)],
                      env, cap_s, cap_kb, scratch=scratch)


def verify_cache(tool: str, files: dict[str, Path], bins: Bins, env: dict[str, str]) -> str:
    """'' if the warm runs were cache hits, else why not."""
    path = files[tool]
    if tool == "rustledger":
        return "" if cache_files(path)[0].is_file() else f"no {cache_files(path)[0].name} after the warm runs"
    proc = subprocess.run([str(bins.bc3 / "python"), str(HERE / "beancount_cache.py"), "verify", str(path)],
                          env=env, capture_output=True, text=True)
    return "" if proc.returncode == 0 else (proc.stderr.strip() or proc.stdout.strip())[-300:]


def measure_family(family: str, n: int, files: dict[str, Path], tools: list[str], commands: list[str],
                   bins: Bins, workdir: Path, runs: int, warm_all: bool, cap_s: float, cap_kb: int) -> dict:
    cells: dict = {c: {} for c in commands}
    cold_env = dict(os.environ, BEANCOUNT_DISABLE_LOAD_CACHE="1")
    warm_env = {k: v for k, v in os.environ.items() if k != "BEANCOUNT_DISABLE_LOAD_CACHE"}
    failures: list[str] = []
    load_errors: list[str] = []
    for mode, env in (("cold", cold_env), ("warm", warm_env)):
        clear_caches(files)
        for tool in tools:
            info = TOOL_BY_KEY[tool]
            if mode == "warm" and not info.cache and not warm_all:
                continue
            seeded = None
            if mode == "warm" and info.cache:
                seeded = seed_cache(tool, files, bins, env, cap_s, cap_kb, workdir)
                if seeded.status != "ok":
                    log(f"  {family} {n} {tool}: cache seed {seeded.status} {seeded.reason}")
            for command in commands:
                argv = tool_argv(tool, command, files, bins, workdir)
                if argv is None:
                    continue
                cell: dict = {}
                if seeded is not None and seeded.status != "ok":
                    cell = {"status": seeded.status, "reason": f"cache seed: {seeded.reason}"}
                elif mode == "warm" and cells[command].get(tool, {}).get("cold", {}).get("status") == "killed":
                    cell = {"status": "killed", "reason": "not run: killed cold"}
                else:
                    remove = leftovers(tool, command, workdir)
                    for path in remove:
                        path.unlink(missing_ok=True)
                    probe = run_capped(argv, env, cap_s, cap_kb, scratch=workdir)
                    cell = {"status": probe.status, "rss_mb": round(probe.rss_kb / 1024, 1)}
                    extra = min(runs, int(CELL_BUDGET_S // max(probe.wall_s, 0.001)))
                    if probe.status == "ok":
                        if extra >= 2:
                            mean, best = hyperfine_mean_ms(bins, argv, env, extra, workdir, remove)
                            cell.update(ms=round(mean, 1), min_ms=round(best, 1), runs=extra)
                        else:
                            cell.update(ms=round(probe.wall_s * 1000, 1), runs=1)
                    else:
                        cell["reason"] = probe.reason
                        if probe.status == "error":
                            # Recorded, not fatal: a tool that cannot read a
                            # converted file is a finding for the summary.
                            cell["stderr"] = probe.stderr_tail[-600:]
                            load_errors.append(f"{family} {n} {command} {tool} {mode}: {probe.reason}: "
                                               f"{probe.stderr_tail.strip()[-200:]}")
                    if mode == "warm" and info.cache and probe.status == "ok":
                        miss = verify_cache(tool, files, bins, env)
                        if miss:
                            cell["status"] = "error"
                            cell["reason"] = f"warm run was not a cache hit: {miss}"
                            failures.append(f"{family} {n} {command} {tool} warm: not a cache hit")
                cells[command].setdefault(tool, {})[mode] = cell
                shown = f"{cell['ms']:.0f} ms" if "ms" in cell else f"{cell['status']} {cell.get('reason', '')}"
                log(f"  {family} {n:>8} {command:<8} {tool:<10} {mode:<4} {shown}, {cell.get('rss_mb', '-')} MB")
        clear_caches(files)
    return {"commands": cells, "failures": failures, "load_errors": load_errors}


# --------------------------------------------------------------------------
# Booking methods
# --------------------------------------------------------------------------


def _error_messages(text: str) -> list[str]:
    """The messages of beancount-style error lines, `PATH:LINE: MESSAGE`."""
    return [m.group(1).strip() for m in re.finditer(r"^\S+:\d+:\s*(.+)$", text, re.MULTILINE)]


def _booking_balances(bal: Balances) -> Balances:
    """Account names compared lowercased (as `normalize` does), zero balances
    dropped. The beancount ledger and the hledger journal use the same names,
    so no renaming is needed."""
    out: Balances = {}
    for (account, commodity), value in bal.items():
        key = (account.lower(), commodity)
        out[key] = out.get(key, Decimal(0)) + value
    return {k: v for k, v in out.items() if v != 0}


def parse_bql_gains(text: str) -> list[tuple[str, Decimal]]:
    """`BOOKING_GAINS_QUERY` as CSV: (date, gain) per sale."""
    rows = csv.reader(io.StringIO(text))
    next(rows, None)
    return [(r[0].strip(), Decimal(r[1].strip())) for r in rows if len(r) >= 2 and r[1].strip()]


def parse_hledger_register(text: str) -> list[tuple[str, Decimal]]:
    """`hledger register -O csv`: (date, amount) per posting (one commodity)."""
    rows = csv.reader(io.StringIO(text))
    next(rows, None)
    out = []
    for r in rows:
        parts = r[5].split() if len(r) >= 7 else []
        if len(parts) != 2:
            raise ValueError(f"unexpected register row {r!r}")
        out.append((r[1], Decimal(parts[0])))
    return out


def booking_xcheck_hledger(method: str, files: dict[str, Path], bins: Bins, workdir: Path,
                           env: dict[str, str], cap_s: float, cap_kb: int) -> tuple[str, str]:
    """hledger against rledger on one method's ledger: every sale's realized
    gain and every account's closing balance. Returns (status, detail)."""
    journal, bean = str(files["journal"]), str(files["rustledger"])
    gain_query = f"acct:^{BOOKING_GAIN_ACCOUNT}$"
    runs = {
        "rl-bal": [bins.rledger, "query", "-f", "csv", bean, BEANCOUNT_XCHECK_QUERY],
        "rl-gains": [bins.rledger, "query", "-f", "csv", bean, BOOKING_GAINS_QUERY],
        "hl-bal": [bins.hledger, "-n", "-f", journal, "balance", "-O", "csv", *HLEDGER_EXACT],
        "hl-gains": [bins.hledger, "-n", "-f", journal, "register", gain_query, "-O", "csv", *HLEDGER_EXACT],
    }
    text = {}
    for name, argv in runs.items():
        outf = workdir / f"booking-xcheck-{method}-{name}.out"
        run = run_capped(argv, env, cap_s, cap_kb, stdout=outf, scratch=workdir)
        if run.status != "ok":
            return "fail", f"{name}: {run.status} {run.reason}"
        text[name] = outf.read_text()
    try:
        rl_gains, hl_gains = parse_bql_gains(text["rl-gains"]), parse_hledger_register(text["hl-gains"])
        rl_bal, hl_bal = parse_bql_csv(text["rl-bal"]), parse_hledger_csv(text["hl-bal"])
    except (ValueError, IndexError, InvalidOperation) as e:
        return "fail", f"unparsable output: {e}"
    rounded = method in BOOKING_ROUNDED_GAINS
    if rounded:
        # Each sale's gain as beancount's interpolation books it, to the cent.
        hl_gains = [(d, g.quantize(CENT, ROUND_HALF_EVEN)) for d, g in hl_gains]
        hl_bal[(BOOKING_GAIN_ACCOUNT, "USD")] = sum((g for _, g in hl_gains), Decimal(0))
    # A sale whose gain is zero may have no gain posting: compare the rest.
    rl_gains = [(d, g) for d, g in rl_gains if g != 0]
    hl_gains = [(d, g) for d, g in hl_gains if g != 0]
    if len(rl_gains) != len(hl_gains):
        return "fail", f"{len(rl_gains)} gain postings in rledger, {len(hl_gains)} in hledger"
    bad = [(a, b) for a, b in zip(rl_gains, hl_gains) if a != b]
    if bad:
        return "fail", f"{len(bad)} sales' gains differ, e.g. " + ", ".join(
            f"{a[0]} rledger {a[1]} vs hledger {b[0]} {b[1]}" for a, b in bad[:3])
    a, b = _booking_balances(rl_bal), _booking_balances(hl_bal)
    diff = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
    if diff:
        return "fail", f"{len(diff)} balances differ, e.g. " + ", ".join(
            f"{k[0]} {k[1]}: rledger {a.get(k)} vs hledger {b.get(k)}" for k in diff[:3])
    return ("pass, gains to the cent" if rounded else "pass"), f"{len(rl_gains)} sales, {len(a)} balances"


def measure_booking(n: int, seed: int, methods: list[str], bins: Bins, workdir: Path, runs: int,
                    cap_s: float, cap_kb: int, tools: tuple[str, ...] = BOOKING_TOOLS) -> tuple[dict, list[str]]:
    """`check` on the booking ledger, once per method and tool, cold, and
    each tool's balances cross-checked against rledger's."""
    env = dict(os.environ, BEANCOUNT_DISABLE_LOAD_CACHE="1")
    d = workdir / f"booking-{n}"
    d.mkdir(parents=True, exist_ok=True)
    result: dict = {"size": n, "seed": seed, "command": "check", "mode": "cold", "methods": {}}
    failures: list[str] = []
    readers = [t for t in BEANCOUNT_READERS if t in tools]
    for method in methods:
        files: dict[str, Path] = {}
        src = d / f"{method}.beancount"
        with open(src, "wb") as f:
            subprocess.run([sys.executable, str(BOOKING_GENERATOR), str(n), method, "--seed", str(seed)],
                           stdout=f, check=True)
        for tool in readers:
            files[tool] = d / f"{method}-{tool}.beancount"
            shutil.copyfile(src, files[tool])
        if "hledger" in tools:
            files["journal"] = d / f"{method}.journal"
            with open(files["journal"], "wb") as f:
                subprocess.run([sys.executable, str(BOOKING_GENERATOR), str(n), method, "--seed", str(seed),
                                "--hledger"], stdout=f, check=True)
        clear_caches(files)
        cells: dict = {}
        for tool in tools:
            argv = tool_argv(tool, "check", files, bins, workdir)
            assert argv is not None
            outf = workdir / f"booking-{method}-{tool}.out"
            probe = run_capped(argv, env, cap_s, cap_kb, stdout=outf, scratch=workdir)
            cell: dict = {"status": probe.status, "rss_mb": round(probe.rss_kb / 1024, 1)}
            if probe.status == "ok":
                extra = min(runs, int(CELL_BUDGET_S // max(probe.wall_s, 0.001)))
                if extra >= 2:
                    mean, best = hyperfine_mean_ms(bins, argv, env, extra, workdir, [])
                    cell.update(ms=round(mean, 1), min_ms=round(best, 1), runs=extra)
                else:
                    cell.update(ms=round(probe.wall_s * 1000, 1), runs=1)
            else:
                output = outf.read_text(errors="replace") + "\n" + probe.stderr_tail
                known = KNOWN_UNSUPPORTED.get((tool, method))
                msgs = []
                if known and probe.status == "error":
                    # The watchdog keeps only stderr's tail: read all of it.
                    full = subprocess.run(argv, env=env, capture_output=True, text=True, errors="replace")
                    msgs = _error_messages(full.stdout + "\n" + full.stderr)
                if probe.status == "error" and known and msgs and all(m == known for m in msgs):
                    cell = {"status": "unsupported", "reason": known}
                else:
                    cell["reason"] = probe.reason
                    cell["stderr"] = output.strip()[-600:]
                    failures.append(f"booking {method} {tool}: {probe.status} {probe.reason}: "
                                    f"{output.strip()[-300:]}")
            cells[tool] = cell
            shown = f"{cell['ms']:.0f} ms" if "ms" in cell else f"{cell['status']} {cell.get('reason', '')}"
            log(f"  booking {n:>8} {method:<8} {tool:<10} cold {shown}")
        # Every tool against rledger: the realized gains depend on which lots
        # each sell took, so this checks the booking, not only the load. A
        # tool that does not implement the method (`unsupported`) has nothing
        # to compare; any other tool that did not run fails the check.
        vs: dict[str, str] = {}
        rl_ok = cells.get("rustledger", {}).get("status") == "ok"
        for tool in (t for t in tools if t != "rustledger"):
            status = cells[tool]["status"]
            if status == "unsupported":
                continue
            if status != "ok" or not rl_ok:
                vs[tool] = "not run: " + ", ".join(
                    f"{t} {cells[t]['status']}" for t in ("rustledger", tool) if cells[t]["status"] != "ok")
                continue
            if tool == "hledger":
                verdict, detail = booking_xcheck_hledger(method, files, bins, workdir, env, cap_s, cap_kb)
                vs[tool] = verdict
                if verdict == "fail":
                    failures.append(f"booking {method}: rledger and hledger disagree: {detail}")
                log(f"  booking {n:>8} {method:<8} vs hledger: {verdict} ({detail})")
                continue
            bal = {}
            for t in ("rustledger", tool):
                outf = workdir / f"booking-xcheck-{method}-{t}.out"
                run = run_capped(xcheck_argv(t, files, bins, workdir), env, cap_s, cap_kb,
                                 stdout=outf, scratch=workdir)
                bal[t] = parse_bql_csv(outf.read_text()) if run.status == "ok" else None
            a, b = bal["rustledger"], bal[tool]
            if a is not None and a == b:
                vs[tool] = "pass"
            else:
                diff = sorted(k for k in set(a or {}) | set(b or {}) if (a or {}).get(k) != (b or {}).get(k))
                vs[tool] = "fail"
                failures.append(f"booking {method}: rledger and {tool} disagree on {len(diff)} balances, "
                                f"e.g. {diff[:3]}")
        # `crosscheck` (the one verdict history entries before hledger joined
        # carry, then rledger against beancount) sums up `crosscheck_vs`.
        # A tool that did not run is already a failure (above).
        cells["crosscheck_vs"] = vs
        if any(v == "fail" for v in vs.values()):
            cells["crosscheck"] = "fail"
        elif vs and all(v.startswith("pass") for v in vs.values()):
            cells["crosscheck"] = "pass"
        else:
            cells["crosscheck"] = "not run: " + ", ".join(
                f"{t} {cells[t]['status']}" for t in tools if cells[t]["status"] != "ok")
        log(f"  booking {n:>8} {method:<8} balances: {cells['crosscheck']} {vs}")
        result["methods"][method] = cells
        clear_caches(files)
    return result, failures


# --------------------------------------------------------------------------
# Versions
# --------------------------------------------------------------------------


def _first_line(argv: list[str], cwd: Path | None = None) -> str:
    try:
        out = subprocess.run(argv, capture_output=True, text=True, timeout=60, cwd=cwd)
        if out.returncode != 0:
            return "unknown"
        return (out.stdout or out.stderr).strip().splitlines()[0]
    except (OSError, IndexError, subprocess.TimeoutExpired):
        return "unknown"


def _pkg_version(bindir: Path, pkg: str) -> str:
    return _first_line([str(bindir / "python"), "-c",
                        f"import importlib.metadata as m; print(m.version('{pkg}'))"])


def collect_versions(bins: Bins) -> dict:
    v = {
        "rustledger": _first_line([bins.rledger, "--version"]),
        "rustledger_commit": os.environ.get("GITHUB_SHA", "")[:12] or _first_line(["git", "rev-parse", "--short=12", "HEAD"], REPO),
        # The release tag when bench.yml ran on a `release: published` event
        # (empty otherwise): it marks the release on the charts and in the
        # website's series. `rustledger --version` cannot: main reports the
        # last released version until the next release bumps it.
        "rustledger_release": (os.environ.get("GITHUB_REF_NAME", "")
                               if os.environ.get("GITHUB_EVENT_NAME") == "release" else ""),
        "ledger": _first_line([bins.ledger, "--version"]),
        "hledger": _first_line([bins.hledger, "--version"]),
        "tackler": _first_line([bins.tackler, "--version"]),
        "beancount": _pkg_version(bins.bc3, "beancount"),
        "beanquery": _pkg_version(bins.bc3, "beanquery"),
        "python": _first_line([str(bins.bc3 / "python"), "--version"]),
        "hyperfine": _first_line([bins.hyperfine, "--version"]),
    }
    return v


def collect_runner() -> dict:
    cpu = "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break
        mem_kb = int(next(l for l in Path("/proc/meminfo").read_text().splitlines()
                          if l.startswith("MemTotal")).split()[1])
    except (OSError, StopIteration, ValueError):
        mem_kb = 0
    return {
        "os": f"{os.environ.get('ImageOS', platform.system())} {os.environ.get('ImageVersion', platform.release())}".strip(),
        "cpu": cpu,
        "cpus": os.cpu_count(),
        "mem_gb": round(mem_kb / 1024 / 1024, 1),
    }


# --------------------------------------------------------------------------


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--work", required=True, type=Path, help="scratch directory for data and outputs")
    ap.add_argument("--out", required=True, type=Path, help="results JSON to write")
    ap.add_argument("--sizes", default="10000,100000", help="hledger-journal sizes, comma-separated")
    ap.add_argument("--native-sizes", default="", help="beancount-native sizes, comma-separated")
    ap.add_argument("--commands", default=",".join(COMMANDS))
    ap.add_argument("--native-commands", default="balance,check",
                    help="commands for the native shape (its register is beancount's slowest report)")
    ap.add_argument("--tools", default=",".join(t.key for t in TOOLS))
    ap.add_argument("--runs-by-size", default="10000:10,100000:2",
                    help="hyperfine runs per size, SIZE:RUNS,...; sizes not listed run once")
    ap.add_argument("--warm-all-max", type=int, default=10000,
                    help="largest size at which tools without a load cache run warm too")
    ap.add_argument("--xcheck-max", type=int, default=100000, help="largest size to cross-check")
    ap.add_argument("--cap-seconds", type=float, default=300)
    ap.add_argument("--cap-gb", type=float, default=10)
    ap.add_argument("--hledger-example", type=Path,
                    help="hledger's committed examples/1ktxns-100accts.journal: fail unless "
                    "generatejournal.py reproduces it byte for byte")
    ap.add_argument("--rledger", default=os.environ.get("RLEDGER", "rledger"))
    ap.add_argument("--rledger-build", default=os.environ.get("RLEDGER_BUILD", ""),
                    help="how --rledger was built (e.g. 'release + mimalloc + PGO, as shipped'); "
                         "recorded in the versions and shown on the charts")
    ap.add_argument("--ledger", default=os.environ.get("LEDGER_BIN", "ledger"))
    ap.add_argument("--hledger", default=os.environ.get("HLEDGER_BIN", "hledger"))
    ap.add_argument("--tackler", default=os.environ.get("TACKLER_BIN", "tackler"))
    ap.add_argument("--hyperfine", default=os.environ.get("HYPERFINE_BIN", "hyperfine"))
    ap.add_argument("--bc3", type=Path, default=Path(os.environ.get("BC3_BIN", "venv-bc3/bin")))
    ap.add_argument("--booking-size", type=int, default=0,
                    help="transactions in the booking-method ledger (0: skip it)")
    ap.add_argument("--booking-seed", type=int, default=1, help="gen_booking.py's seed")
    ap.add_argument("--booking-methods", default=",".join(BOOKING_METHODS))
    args = ap.parse_args()

    bins = Bins(args.rledger, args.ledger, args.hledger, args.tackler, args.hyperfine,
                args.bc3.resolve())
    work: Path = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / "tackler" / "out").mkdir(parents=True, exist_ok=True)
    (work / "tackler" / "tackler.toml").write_text(TACKLER_TOML)
    cap_kb = int(args.cap_gb * 1024 * 1024)
    tools = [t for t in args.tools.split(",") if t]
    commands = [c for c in args.commands.split(",") if c]
    runs_by_size = {int(k): int(v) for k, v in (p.split(":") for p in args.runs_by_size.split(",") if p)}

    doc: dict = {
        "schema": 2,
        "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "versions": collect_versions(bins) | ({"rustledger_build": args.rledger_build} if args.rledger_build else {}),
        "runner": collect_runner(),
        "caps": {"seconds": args.cap_seconds, "gb": args.cap_gb},
        "datasets": {
            "hledger": "hledger's synthetic journals, generatejournal N 1000 10 "
                       "(examples/*txns-1kaccts.journal); beancount and Tackler read conversions",
            "native": "scripts/gen-profile-workload.py native N: lots, metadata, balance "
                      "assertions, prices (rledger and beancount only)",
            "booking": ".github/bench/gen_booking.py N METHOD --seed S [--hledger]: lot-heavy buys and "
                       "partial sells, one variant per booking method (rledger, beancount and hledger)",
        },
        "families": {},
        "crosscheck": {},
        "failures": [],
        "load_errors": [],
    }
    log(json.dumps(doc["versions"], indent=2))

    if args.hledger_example:
        regen = subprocess.run([sys.executable, str(GENERATOR), "1000", "100", "10"],
                               capture_output=True, check=True).stdout
        same = regen == args.hledger_example.read_bytes()
        doc["generator_verified"] = same
        if not same:
            raise SystemExit("generatejournal.py no longer reproduces hledger's examples/1ktxns-100accts.journal")
        log("generatejournal.py reproduces hledger's 1ktxns-100accts.journal byte for byte")

    plan = [("hledger", int(s)) for s in args.sizes.split(",") if s]
    plan += [("native", int(s)) for s in args.native_sizes.split(",") if s]
    # Only the hledger journals need hledger's commodity names.
    cmap = commodity_map(bins, work) if any(f == "hledger" for f, _ in plan) else {}
    for family, n in plan:
        t0 = time.monotonic()
        files = prepare_hledger(n, work, bins) if family == "hledger" else prepare_native(n, work)
        fam_tools = [t for t in tools if family in TOOL_BY_KEY[t].families]
        log(f"== {family} {n}: prepared in {time.monotonic() - t0:.0f}s; tools {', '.join(fam_tools)}")
        fam_commands = commands if family == "hledger" else [c for c in args.native_commands.split(",") if c]
        res = measure_family(family, n, files, fam_tools, fam_commands, bins, work,
                             runs_by_size.get(n, 1), n <= args.warm_all_max, args.cap_seconds, cap_kb)
        res["elapsed_s"] = round(time.monotonic() - t0)
        doc["failures"] += res.pop("failures")
        doc["load_errors"] += res.pop("load_errors")
        doc["families"].setdefault(family, {})[str(n)] = res
        if family == "hledger" and n <= args.xcheck_max and "balance" in commands and "hledger" in fam_tools:
            xc = crosscheck(n, files, fam_tools, bins, work, cmap, args.cap_seconds, cap_kb)
            doc["crosscheck"][str(n)] = xc
            log(f"== cross-check {n}: {xc['status']} " + ", ".join(
                f"{t}={e['status']}" for t, e in xc["tools"].items()))
            if xc["status"] != "pass":
                doc["failures"].append(f"cross-check {n}: tools disagree on the flat balance")
        log(f"== {family} {n}: done in {res['elapsed_s']}s")
        # The 1M journals are hundreds of MB; keep the disk for the next size.
        if n >= 1000000:
            shutil.rmtree(work / f"{family}-{n}", ignore_errors=True)

    if args.booking_size:
        t0 = time.monotonic()
        methods = [m for m in args.booking_methods.split(",") if m]
        res, fails = measure_booking(args.booking_size, args.booking_seed, methods, bins, work,
                                     runs_by_size.get(args.booking_size, 1), args.cap_seconds, cap_kb,
                                     tuple(t for t in BOOKING_TOOLS if t in tools))
        doc["booking"] = res
        doc["failures"] += fails
        log(f"== booking {args.booking_size}: done in {time.monotonic() - t0:.0f}s")

    args.out.write_text(json.dumps(doc, indent=2))
    for f in doc["load_errors"]:
        log(f"::warning::{f}")
    for f in doc["failures"]:
        log(f"::error::{f}")
    return 1 if doc["failures"] else 0


if __name__ == "__main__":
    sys.exit(main())
