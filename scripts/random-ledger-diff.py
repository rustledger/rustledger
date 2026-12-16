#!/usr/bin/env python3
"""Differential checks over random ledgers from `scripts/gen-random-ledger.py`.

Two checks, each over a range of seeds:

  fastpath   rledger with every fast path on (the default) against rledger
             with every one switched off, byte for byte, over: `check`
             (text and JSON), a BQL dump of every posting (location, units,
             booked cost, price, weight, running balance; text and JSON),
             `report balances / balsheet / income / register / holdings`
             (text and JSON), the same reports and an `OPEN ON ... CLOSE ON`
             query over `--from` / `--to` windows on the dates the generator
             marks (sale days, the close), and the default run a second time
             (a difference there is nondeterminism, not a fast path).

  python     beancount 3.2.3 / beanquery 0.2.0 as a black box against
             rledger on the same ledger: check results (error presence and
             kinds), the booked-posting dump and the per-account balances.
             Normalized exactly as `scripts/compat-values.py` normalizes
             them: its loaders, row shapes, `_num_agrees` precision rule,
             error-kind families and agreement buckets are imported, not
             copied. The only things masked are the deliberate deviations of
             `docs/reference/compatibility.md`, each by its ID in
             `DEVIATIONS` with a predicate on the exact observable.
             AVERAGE booking, which beancount refuses (B-15), is compared
             through an equivalent ledger beancount can book: see
             `lower_average`. The `tolerance` mix's lots bought with their
             units elided get their lot date written for beancount (B-10,
             `lower`), and a quotient's 28th digit is compared to one unit
             (B-4, `_b4_last_digit`); the generator itself avoids the
             deviations it can (B-20, B-4 verdicts, B-6, B-9).

The switches the `fastpath` check turns off are read from
`scripts/random-ledger-switches.txt` (one `NAME=VALUE` per line), so a new
switch is one line there.

Every divergence is minimized (`--minimize`, on by default): blocks of the
ledger are removed while the same divergence persists, and the smallest
ledger is written beside the report, flattened to one file when the
divergence survives flattening. Exit status: 0 when nothing diverged, 1 when
something did, 2 when the check could not run at all (a missing tool fails
loudly, it is never a skip).

    python3 -I scripts/random-ledger-diff.py fastpath --rledger target/release/rledger \\
        --seeds 1-200 --size 300 --out /tmp/rl-diff
    python3 -I scripts/random-ledger-diff.py python --rledger target/release/rledger \\
        --seeds 1-50 --mix python --out /tmp/rl-py
    python3 -I scripts/random-ledger-diff.py python --rledger target/release/rledger \\
        --seeds 1-50 --mix tolerance --out /tmp/rl-tol

Reproduce one seed with `--seeds N`; the generated ledger of every
divergent seed is kept under `--out`.
"""

from __future__ import annotations

import argparse
import difflib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from decimal import Context, Decimal, InvalidOperation
from pathlib import Path

HERE = Path(__file__).resolve().parent
SWITCHES = HERE / "random-ledger-switches.txt"
TIMEOUT = 600


def load_module(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, HERE / filename)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


gen = load_module("gen_random_ledger", "gen-random-ledger.py")


def log(msg: str) -> None:
    print(msg, file=sys.stderr, flush=True)


def parse_seeds(spec: str) -> list[int]:
    out = []
    for part in spec.split(","):
        a, _, b = part.partition("-")
        out += list(range(int(a), int(b) + 1)) if b else [int(a)]
    return out


def read_switches(path: Path) -> dict[str, str]:
    """`NAME=VALUE` per line; `#` starts a comment."""
    switches = {}
    for line in path.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        name, sep, value = line.partition("=")
        if not sep or not re.fullmatch(r"[A-Z][A-Z0-9_]*", name.strip()):
            raise SystemExit(f"{path}: not NAME=VALUE: {line!r}")
        switches[name.strip()] = value.strip()
    if not switches:
        raise SystemExit(f"{path}: no switches")
    return switches


# ------------------------------------------------------------- ledgers
def ledger_units(root: Path) -> list[tuple[str, str]]:
    """The removable units of a ledger directory: (file, text) blocks."""
    units = []
    for rel in sorted((p.relative_to(root).as_posix() for p in root.rglob("*.beancount")),
                      key=lambda r: (r != "main.beancount", r != "accounts.beancount", r)):
        text = (root / rel).read_text(encoding="utf-8")
        if rel.startswith("journal/") or rel == "flat.beancount":
            parts = [b + "\n" for b in text.split("\n\n") if b.strip()]
        else:
            parts = [line + "\n" for line in text.splitlines()]
        units += [(rel, p) for p in parts]
    return units


def write_units(root: Path, units: list[tuple[str, str]], files: list[str]) -> Path:
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    content: dict[str, list[str]] = {f: [] for f in files}
    for rel, text in units:
        content.setdefault(rel, []).append(text)
    for rel, parts in content.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        sep = "\n" if rel.startswith("journal/") or rel == "flat.beancount" else ""
        path.write_text(sep.join(parts), encoding="utf-8")
    main = root / "main.beancount"
    return main if main.exists() else root / "flat.beancount"


def flatten(root: Path) -> list[tuple[str, str]]:
    """The same ledger as one file: main's lines (includes dropped), every
    `open`, then every entry in the journal's (date) order."""
    rank = lambda rel: (rel != "main.beancount", rel != "accounts.beancount", rel)
    units = sorted(ledger_units(root), key=lambda u: rank(u[0]))  # stable within a file
    return [("flat.beancount", text) for _, text in units if not text.startswith("include ")]


def ddmin(units, still_fails, budget_s: float):
    """Remove chunks of `units` while `still_fails(units)`: halving chunk
    sizes, one greedy pass each, then single units until nothing goes.
    Time-bounded; returns the smallest failing list found."""
    deadline = time.monotonic() + budget_s
    chunk = max(1, len(units) // 2)
    while time.monotonic() < deadline:
        i, removed = 0, False
        while i < len(units) and time.monotonic() < deadline:
            candidate = units[:i] + units[i + chunk:]
            if candidate and still_fails(candidate):
                units, removed = candidate, True
            else:
                i += chunk
        if chunk > 1:
            chunk = max(1, chunk // 2)
        elif not removed:
            break
    return units


# ------------------------------------------------------------ fastpath
POSTING_DUMP = (
    "SELECT filename, lineno, date, flag, payee, narration, tags, links, account, "
    "number, currency, cost_number, cost_currency, cost_date, cost_label, price, "
    "weight, balance, position"
)
POSTING_DUMP_LARGE = POSTING_DUMP.replace(", balance, position", ", position")
REPORTS = ("balances", "balsheet", "income", "register", "holdings")
PANIC_THREAD = re.compile(r"thread ('[^']*') \(\d+\)")


def base_env(home: Path) -> dict[str, str]:
    """A hermetic environment: no caller config, cache, pager or color, and
    none of the caller's `RLEDGER_*` / `BEANCOUNT_*` settings."""
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("RLEDGER_", "BEANCOUNT_", "XDG_"))}
    env.update(HOME=str(home), XDG_CONFIG_HOME=str(home / "config"),
               XDG_CACHE_HOME=str(home / "cache"), XDG_DATA_HOME=str(home / "data"),
               NO_COLOR="1", TERM="dumb", PAGER="cat", BEANCOUNT_DISABLE_LOAD_CACHE="1",
               LC_ALL="C.UTF-8")
    return env


def commands(main: Path, manifest: dict | None) -> list[tuple[str, list[str]]]:
    """(key, argv after the binary) of every output the check compares."""
    m = str(main)
    # The running `balance` is every account's inventory on every row:
    # quadratic in output, so a large ledger is dumped without it (its
    # running totals are still compared, per account, by `register`).
    dump = POSTING_DUMP if (manifest or {}).get("size", 0) <= 3000 else POSTING_DUMP_LARGE
    out = [
        ("check", ["check", "--no-cache", m]),
        ("check-json", ["check", "--no-cache", "-f", "json", m]),
        ("postings", ["query", "--no-cache", m, dump]),
        ("postings-json", ["query", "--no-cache", "-f", "json", m, dump]),
    ]
    for rep in REPORTS:
        out.append((f"report-{rep}", ["report", "--no-cache", "--no-pager", rep, m]))
        out.append((f"report-{rep}-json", ["report", "--no-cache", "--no-pager", "-f", "json", rep, m]))
    dates = (manifest or {}).get("window_dates") or []
    for i, d in enumerate(dates[:3]):
        for rep in REPORTS:
            out.append((f"report-{rep}-from-{d}", ["report", "--no-cache", "--no-pager", rep, "--from", d, m]))
        if i + 1 < len(dates):
            nxt = dates[i + 1]
            out.append((f"report-register-{d}-to-{nxt}",
                        ["report", "--no-cache", "--no-pager", "-f", "json", "register",
                         "--from", d, "--to", nxt, m]))
            out.append((f"open-close-{d}-{nxt}",
                        ["query", "--no-cache", "-f", "json", m,
                         f"SELECT account, sum(position) AS total FROM OPEN ON {d} "
                         f"CLOSE ON {nxt} GROUP BY account ORDER BY account"]))
    return out


def run(binary: str, argv: list[str], env: dict[str, str], cwd: Path) -> str:
    try:
        p = subprocess.run([binary, *argv], capture_output=True, env=env, cwd=cwd,
                           timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return "<timeout>"
    err = p.stderr.decode("utf-8", "replace")
    # A panic message names the thread by its OS id, which differs on every
    # run; it is not output, so it is not compared.
    err = PANIC_THREAD.sub(r"thread \1 (<tid>)", err)
    return (p.stdout.decode("utf-8", "replace") + "\n--- stderr ---\n"
            + err + f"\n--- exit {p.returncode} ---\n")


class FastPath:
    """Each command's output, default against every switch off (and, with
    `each`, against each switch off on its own: the intermediate paths)."""

    def __init__(self, binary: str, switches: dict[str, str], home: Path, each=False):
        self.binary = binary
        self.on = base_env(home)
        self.configs = [("all-off", {**self.on, **switches})]
        if each and len(switches) > 1:
            self.configs += [(f"{k}={v}", {**self.on, k: v}) for k, v in switches.items()]

    def diverging(self, main: Path, manifest, only: set[str] | None = None, valid=False):
        """[(key, kind, a, b)]: kind `panic` / `timeout` (the default run
        crashed), `refused` (a report or query of a ledger `check` accepts
        failed), `fast-path:<config>` (default vs that config) or
        `nondeterminism` (default vs default)."""
        found = []
        for key, argv in commands(main, manifest):
            if only is not None and key not in only:
                continue
            a = run(self.binary, argv, self.on, main.parent)
            if "panicked at" in a or a == "<timeout>":
                # A crash is a finding whatever the other paths do.
                found.append((key, "panic" if a != "<timeout>" else "timeout", a, ""))
                continue
            if valid and not key.startswith("check") and not a.endswith("--- exit 0 ---\n"):
                # A valid ledger must be reportable: a refusal is a finding
                # even when every path refuses alike (#3236).
                found.append((key, "refused", a, ""))
                continue
            for name, env in self.configs:
                b = run(self.binary, argv, env, main.parent)
                if a != b:
                    found.append((key, f"fast-path:{name}", a, b))
                    break
            else:
                if only is None and key in ("postings-json", "report-register-json"):
                    again = run(self.binary, argv, self.on, main.parent)
                    if again != a:
                        found.append((key, "nondeterminism", a, again))
        return found


def show_diff(a: str, b: str, left: str, right: str, limit: int = 60) -> str:
    lines = list(difflib.unified_diff(a.splitlines(), b.splitlines(), left, right, lineterm="", n=1))
    return "\n".join(lines[:limit]) + ("\n..." if len(lines) > limit else "")


# -------------------------------------------------------------- python
def _avg_accounts(manifest: dict | None) -> set[str]:
    accts = {"Assets:Broker:Average"}
    if (manifest or {}).get("booking_method") == "AVERAGE":
        # Every account without its own method books AVERAGE.
        accts |= {"Assets:Broker:Default", "Assets:Broker:Euro", "Equity:Opening-Balances"}
    return accts


def _residual(msg: str) -> Decimal | None:
    m = re.search(r"does not balance: \((-?[0-9.]+(?:E[-+]?[0-9]+)?) [A-Z]", msg)
    try:
        return Decimal(m.group(1)) if m else None
    except InvalidOperation:
        return None


def _entry_text(entry) -> str:
    """The source text of a transaction beancount reports, by its meta."""
    meta = getattr(entry, "meta", None) or {}
    try:
        lines = Path(meta["filename"]).read_text(encoding="utf-8").splitlines()
        start = int(meta["lineno"]) - 1
    except (KeyError, OSError, ValueError):
        return ""
    end = start + 1
    while end < len(lines) and lines[end].startswith((" ", "\t")):
        end += 1
    return "\n".join(lines[start:end])


POOL_NOTE = re.compile(r"^" + re.escape(gen.POOL_NOTE) + r" (\S+) (\S+) (\S+) (\S+) (\S+)$")
POOL_TAG = "rl-average-pool"


#: A posting that buys a lot with its units elided (`Assets:X  {41.25 USD}`,
#: `Assets:X  DYNE {41.25 USD}`), the `tolerance` preset's `tol_cost` and
#: `tol_units_ccy` shapes: groups (head, cost spec contents, tail).
ELIDED_LOT = re.compile(r"^(\s+[A-Z][^\s]*\s\s+(?:[A-Z][A-Z0-9'._-]*\s+)?)\{([^{}]*)\}(.*)$")
TXN_HEAD = re.compile(r"^(\d{4}-\d\d-\d\d) [*!]")


def lower_average(main: Path) -> tuple[Path, set[tuple[str, int]]]:
    """`lower(main, average=True, elided_lots=False)`."""
    return lower(main, average=True, elided_lots=False)


def lower(main: Path, average: bool, elided_lots: bool) -> tuple[Path, set[tuple[str, int]]]:
    """The ledger beancount reads in place of this one, and the (file,
    line) of every entry added to it. Two lowerings, each for one
    deliberate deviation:

    `elided_lots` (B-10, `manifest.json`'s `elided_unit_lots`): beancount
    leaves the date of a lot bought with its units elided unset, rledger
    gives it the transaction's date. Beancount gets the lot date written
    (`{41.25 USD, 2021-03-04}`), which changes nothing else it books, so
    the lot is compared on every other field and dated alike.

    `average` (`average_pools`): an exact-average ledger, as follows.

    Beancount refuses every reduction of an AVERAGE account (B-15), so it
    cannot book the generated ledger. It can book this one, which means the
    same: each `rl-average-pool` comment the generator wrote above an AVERAGE
    sale becomes, just before the sale, a transaction that sells the whole
    pool at its lots' own costs and buys it back as one lot at the pool's
    total cost (`{{T}}`: beancount divides out the average itself, and
    checks the buy-back balances against the lots it really holds), and every
    AVERAGE account books STRICT. The sale then reduces the one lot. So
    beancount's booked sale cost, interpolated gain, cash and balances are an
    independent answer to what rledger's AVERAGE pool gives. The added
    transactions (and the prices `implicit_prices` makes of them) exist only
    on this side, and are left out of the comparison by the returned lines.
    """
    src = main.parent
    dst = src.with_name(src.name + ".beancount-average")
    shutil.rmtree(dst, ignore_errors=True)
    added: set[tuple[str, int]] = set()
    pools = 0
    for path in sorted(src.rglob("*.beancount")):
        rel = path.relative_to(src)
        lines = path.read_text(encoding="utf-8").splitlines()
        out: list[str] = []
        day = None
        for i, line in enumerate(lines):
            head = TXN_HEAD.match(line)
            if head:
                day = head.group(1)
            lot = ELIDED_LOT.match(line) if elided_lots else None
            if lot and day and not re.search(r"\d{4}-\d\d-\d\d", lot.group(2)):
                line = f"{lot.group(1)}{{{lot.group(2)}, {day}}}{lot.group(3)}"
            m = POOL_NOTE.match(line) if average else None
            if m and i + 1 < len(lines) and re.match(r"\d{4}-\d\d-\d\d ", lines[i + 1]):
                acct, cur, units, total, cost_cur = m.groups()
                pools += 1
                first = len(out) + 1
                out += [f'{lines[i + 1].split()[0]} * "Average pool {pools}" #{POOL_TAG}',
                        f"  {acct}  -{units} {cur} {{}}",
                        f"  {acct}  {units} {cur} {{{{{total} {cost_cur}}}}}"]
                added |= {(str((dst / rel).resolve()), first + k) for k in range(3)}
                continue
            if average and line.endswith(' "AVERAGE"') and (
                    line.startswith('option "booking_method" ') or " open " in line):
                line = line[: -len('"AVERAGE"')] + '"STRICT"'
            out.append(line)
        target = dst / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("\n".join(out) + "\n", encoding="utf-8")
    return dst / main.name, added


def _pool_skip(entries, added: set[tuple[str, int]]):
    """What to leave out of beancount's side of a lowered ledger: the
    buy-backs `lower_average` added, and the prices `implicit_prices` made of
    them, except a price an entry of the ledger itself also makes.

    That exception is beancount's dedup: `implicit_prices` keeps one price
    per (date, commodity, number, currency), the first. A buy-back's price is
    the pool's average on the sale's date, and when the sale (`@` at that
    number) or a purchase at that cost follows it that day, the ledger's own
    price was dropped as the duplicate and only the buy-back's is left. So
    which postings the plugin would price is replayed here the plugin's way
    (`Inventory.add_position`; a cost prices a posting that does not reduce),
    over beancount's own booked entries."""
    from beancount.core import data, inventory

    def added_here(entry) -> bool:
        meta = entry.meta or {}
        return (str(Path(meta.get("filename", "")).resolve()), meta.get("lineno")) in added

    own: set = set()
    balances: dict = {}
    for e in entries:
        if not isinstance(e, data.Transaction):
            continue
        for p in e.postings:
            inv = balances.setdefault(p.account, inventory.Inventory())
            _, booking = inv.add_position(p)
            if added_here(e):
                continue
            if p.price is not None:
                own.add((e.date, p.units.currency, p.price.number, p.price.currency))
            elif p.cost is not None and booking != inventory.MatchResult.REDUCED:
                own.add((e.date, p.units.currency, p.cost.number, p.cost.currency))

    def skip(entry) -> bool:
        if not added_here(entry):
            return False
        if isinstance(entry, data.Price):
            key = (entry.date, entry.currency, entry.amount.number, entry.amount.currency)
            return key not in own
        return True
    return skip


def _b15(ctx) -> bool:
    """B-15: beancount refuses AVERAGE booking; rledger books it. Explains a
    ledger beancount rejects with the refusal and what follows from the
    refused transactions being dropped (a balance assertion on an account
    one of them posts to), and with nothing else, or nothing else than
    errors of the kinds rledger rejects it with (a `--error-every` shape
    both tools report). Its postings cannot be compared then: beancount
    books none of the refused sales.

    Only a ledger with repeating averages gets here: an exact-average one is
    lowered (`lower_average`), and beancount refuses nothing of it."""
    refused, dropped = 0, set()
    for e in ctx["bc_errors"]:
        if "AVERAGE method is not supported" in e.message:
            refused += 1
            dropped |= {p.account for p in getattr(e.entry, "postings", None) or []}
    if not refused:
        return False
    others = [e for e in ctx["bc_errors"] if "AVERAGE method is not supported" not in e.message]
    if ctx["bucket"] == "beancount_only":
        return all(type(e).__name__ == "BalanceError"
                   and getattr(e.entry, "account", None) in dropped for e in others)
    # Both reject. A balance error on a dropped account may be one rledger
    # reports too (an injected wrong balance), so every other error counts.
    kinds = {f"{type(e).__module__}.{type(e).__name__}" for e in others}
    rl_err, rl_codes = ctx["rledger_errors"]()
    return bool(kinds) and bool(rl_err) and ctx["cv"].compare_error_kinds(kinds, rl_codes)[0] == "agree"


def _b1_b3(marker: str):
    """B-1 (`@@`) / B-3 (`{{}}`): beancount rounds an uneven total to 28
    digits and reports the leftover (|residual| < 1e-20) as an imbalance;
    rledger weighs the written total and balances. Explains a beancount-only
    rejection whose every error is such a residual on a transaction whose
    text carries the construct."""
    def pred(ctx) -> bool:
        if ctx["bucket"] != "beancount_only" or not ctx["bc_errors"]:
            return False
        for e in ctx["bc_errors"]:
            r = _residual(e.message)
            if r is None or abs(r) >= Decimal("1E-20") or marker not in _entry_text(e.entry):
                return False
        return True
    return pred


def _b4_last_digit(bc, rl) -> bool:
    """B-4 / compatibility.md section 18, digit by digit: a number solved by a
    division that does not terminate (`EUR @ 17374 USD` against `-3552760
    USD`, the `tolerance` preset's `tol_divide`) is beancount's quotient
    rounded to 28 significant digits, and rledger's `rust_decimal` quotient,
    which keeps a 29th where it fits (pinned by
    `crates/rustledger/tests/exact_quotient_digits_test.rs`). Rounding that
    to beancount's exponent rounds twice and can land one unit off in the
    28th digit, and a balance summing several such quotients (and, as
    `100 + q`, carrying fewer of q's digits) a few units. Explains a
    beancount number of 25 or more significant digits that rledger's
    matches to 25."""
    try:
        x, y = Decimal(str(bc)), Decimal(str(rl))
    except (InvalidOperation, ValueError):
        return False
    t = x.as_tuple()
    if not isinstance(t.exponent, int) or len(t.digits) < 25 or not x:
        return False
    return abs(x - y) <= Decimal(1).scaleb(x.adjusted() - 24)


#: beancount's arithmetic (the `decimal` default context).
BC_CONTEXT = Context(prec=28)


def _b4_rows(rows):
    """rledger's posting rows with every number past 28 significant digits
    rounded to 28 as beancount's context does (B-4, `_b4_last_digit`), and
    re-sorted: the rows are paired by a sort over their numbers, and a 29th
    digit alone must not reorder them."""
    out = []
    for row in rows:
        row = list(row)
        for i in (2, 4, 7):  # number, cost_number, price_number
            v = row[i]
            if isinstance(v, Decimal) and len(v.as_tuple().digits) > 28:
                row[i] = BC_CONTEXT.plus(v)
        out.append(tuple(row))
    return sorted(out, key=_compat_values()._row_sort_key)


def _compat_values():
    return sys.modules["compat_values"]


#: Deliberate deviations (docs/reference/compatibility.md), by ID. Each
#: predicate looks at one ledger's comparison and says whether the deviation
#: explains ALL of it; a ledger it does not fully explain stays a finding.
#: Only rows the generator can produce are here (the rest it never writes).
DEVIATIONS = {
    "B-15": _b15,
    "B-1": _b1_b3("@@"),
    "B-3": _b1_b3("{{"),
}


class Python:
    def __init__(self, binary: str, home: Path):
        self.binary = binary
        # compat-values runs rledger and beancount in this process's
        # environment: make it the hermetic one.
        env = base_env(home)
        os.environ.clear()
        os.environ.update(env)
        self.cv = load_module("compat_values", "compat-values.py")
        import beancount  # noqa: F401 -- fail loudly here, not per ledger
        from beancount import loader
        self.loader = loader
        if beancount.__version__ != "3.2.3":
            raise SystemExit(f"beancount {beancount.__version__}, want 3.2.3")

    def diverging(self, main: Path, manifest) -> tuple[list[tuple[str, str]], str | None]:
        """([(key, detail)], deviation ID or None)."""
        cv = self.cv
        ref, skip = main, None
        average = bool((manifest or {}).get("average_pools"))
        elided_lots = bool((manifest or {}).get("elided_unit_lots"))
        if average or elided_lots:
            ref, added = lower(main, average, elided_lots)
        bucket, detail = cv.classify_error_agreement(self.binary, main, reference=ref)
        entries, bc_errors, _ = self.loader.load_file(str(ref))
        if ref != main:
            skip = _pool_skip(entries, added)
        ctx = {"bucket": bucket, "detail": detail, "bc_errors": bc_errors, "manifest": manifest,
               "cv": cv, "rledger_errors": lambda: cv.rledger_errors(self.binary, main)}
        for dev_id, pred in DEVIATIONS.items():
            if pred(ctx):
                return [], dev_id
        found, last_digit = [], 0
        if bucket not in ("agree",):
            found.append((f"errors:{bucket}", f"{detail}; beancount: "
                          + "; ".join(e.message.splitlines()[0][:160] for e in bc_errors[:3])))
        bc, rl = cv.beancount_postings(ref, skip), cv.rledger_postings(self.binary, main)
        if rl is not None:
            rl = _b4_rows(rl)
        if (bc is None) != (rl is None):
            found.append(("postings:comparable", f"beancount={bc is not None} rledger={rl is not None}"))
        elif bc is not None:
            for where, field, x, y in cv.compare_postings(bc, rl):
                if field in ("number", "cost_number", "price_number") and _b4_last_digit(x, y):
                    last_digit += 1
                elif len(found) < 40:
                    found.append((f"postings:{field}", f"{where}: beancount={x} rledger={y}"))
        # The buy-backs net to nothing per account: no skip needed.
        bt, rt = cv.beancount_totals(ref), cv.rledger_totals(self.binary, main)
        if bt is not None and rt is not None:
            for key, x, y in cv.compare(bt, rt):
                if _b4_last_digit(x, y):
                    last_digit += 1
                elif len(found) < 60:
                    found.append(("balances", f"{key}: beancount={x} rledger={y}"))
        elif (bt is None) != (rt is None):
            found.append(("balances:comparable", f"beancount={bt is not None} rledger={rt is not None}"))
        bp, rp = cv.beancount_prices(ref, skip), cv.rledger_prices(self.binary, main)
        if bp is not None and rp is not None:
            for where, field, x, y in cv.compare_prices(bp, rp):
                if field == "price_number" and _b4_last_digit(x, y):
                    last_digit += 1
                elif len(found) < 80:
                    found.append((f"prices:{field}", f"{where}: beancount={x} rledger={y}"))
        return found, ("B-4" if last_digit and not found else None)


# ---------------------------------------------------------------- main
def minimize(root: Path, manifest, still_fails, work: Path, budget: float) -> Path:
    """The smallest ledger (a directory) on which `still_fails(main)` holds."""
    files = sorted(p.relative_to(root).as_posix() for p in root.rglob("*.beancount"))

    def check(units, layout):
        return still_fails(write_units(work, units, layout))

    flat = flatten(root)
    if check(flat, ["flat.beancount"]):
        units, layout = flat, ["flat.beancount"]
    else:
        units, layout = ledger_units(root), files
    units = ddmin(units, lambda u: check(u, layout), budget)
    out = root.parent / f"{root.name}-min"
    write_units(out, units, layout)
    if (root / "manifest.json").exists():
        shutil.copy(root / "manifest.json", out / "manifest.json")
    return out


def ledger_text(root: Path) -> str:
    parts = []
    for p in sorted(root.rglob("*.beancount")):
        parts.append(f";; ---- {p.relative_to(root)}\n{p.read_text(encoding='utf-8')}")
    return "\n".join(parts)


_ENGINE = None


def _engine(opts: dict):
    """This process's engine (one per worker; beancount loads once)."""
    global _ENGINE
    if _ENGINE is None:
        home = Path(tempfile.mkdtemp(prefix="rl-diff-home-"))
        # Removed when the process ends, pool workers included (they run
        # multiprocessing finalizers, not atexit handlers).
        from multiprocessing import util
        util.Finalize(None, shutil.rmtree, args=(home, True), exitpriority=10)
        if opts["check"] == "fastpath":
            _ENGINE = FastPath(opts["binary"], opts["switches"], home, each=opts["each"])
        else:
            _ENGINE = Python(opts["binary"], home)
    return _ENGINE


def check_seed(opts: dict, n: int, seed: int) -> dict:
    """Generate one ledger and compare it. Keeps the ledger under `out` when
    something diverged or it is invalid."""
    size = opts["big_size"] if opts["big_every"] and n % opts["big_every"] == 0 else opts["size"]
    error = None
    if opts["error_every"] and n % opts["error_every"] == 0:
        error = gen.ERRORS[(n // opts["error_every"]) % len(gen.ERRORS)]
    engine = _engine(opts)
    work = Path(tempfile.mkdtemp(prefix=f"rl-diff-{seed}-"))
    root = work / f"seed-{seed}"
    files, manifest = gen.generate(seed, size, opts["mix"], error)
    main_path = gen.write(root, files, manifest)
    res = {"seed": seed, "size": size, "mix": opts["mix"], "error": error, "dir": None,
           "manifest": manifest}
    keep = Path(opts["out"]) / root.name
    try:
        # The generator's contract: a ledger without an error shape is valid.
        if error is None:
            env = engine.on if isinstance(engine, FastPath) else dict(os.environ)
            chk = subprocess.run([opts["binary"], "check", "--no-cache", str(main_path)],
                                 capture_output=True, text=True, env=env)
            if chk.returncode != 0:
                shutil.rmtree(keep, ignore_errors=True)
                shutil.copytree(root, keep)
                res.update(status="invalid", dir=str(keep), check=chk.stdout[-2000:])
                return res
        if isinstance(engine, FastPath):
            found = [(k, kind, a[-3000:] if kind in ("panic", "timeout", "refused") else
                      show_diff(a, b, "default", kind if kind != "nondeterminism" else "default again"))
                     for k, kind, a, b in engine.diverging(main_path, manifest, valid=error is None)]
            deviation = None
        else:
            pairs, deviation = engine.diverging(main_path, manifest)
            found = [(k, "python", d) for k, d in pairs]
        res["deviation"] = deviation
        if not found:
            res["status"] = "clean"
            return res
        shutil.rmtree(keep, ignore_errors=True)
        shutil.copytree(root, keep)
        lowered = root.with_name(root.name + ".beancount-average")
        if lowered.is_dir():
            dst = keep.with_name(keep.name + ".beancount-average")
            shutil.rmtree(dst, ignore_errors=True)
            shutil.copytree(lowered, dst)
        res.update(status="divergent", dir=str(keep),
                   divergences=[{"key": k, "kind": kind, "detail": d} for k, kind, d in found])
        return res
    finally:
        shutil.rmtree(work, ignore_errors=True)


def self_test(binary: str) -> int:
    """Prove both checks report what they exist to report: a wrapper that
    changes rledger's output under one switch must trip `fastpath`, one that
    changes a booked number must trip `python`, an exact-average ledger must
    be compared clean through its lowering and trip `python` when rledger
    books its AVERAGE accounts any other way, a repeating-average ledger
    must be explained by B-15 and nothing else, and an unchanged ledger is
    clean."""
    tmp = Path(tempfile.mkdtemp(prefix="rl-diff-selftest-"))
    home = tmp / "home"
    home.mkdir()
    failures = []

    def wrapper(name: str, body: str) -> str:
        path = tmp / name
        path.write_text(f'#!/bin/sh\n{body}\n')
        path.chmod(0o755)
        return str(path)

    files, manifest = gen.generate(3, 150, "python")
    main = gen.write(tmp / "l", files, manifest)
    switches = read_switches(SWITCHES)
    name, value = next(iter(switches.items()))

    clean = FastPath(binary, switches, home).diverging(main, manifest)
    if clean:
        failures.append(f"fastpath: an unchanged binary diverges: {[k for k, *_ in clean]}")
    lying = wrapper("fast", f'"{binary}" "$@"; rc=$?\n'
                            f'[ "${name}" = "{value}" ] && echo extra\nexit $rc')
    if not FastPath(lying, switches, home).diverging(main, manifest, {"postings"}):
        failures.append(f"fastpath: output that changes under {name}={value} was not reported")
    refusing = wrapper("refuse", f'[ "$1" = report ] && exit 1; exec "{binary}" "$@"')
    found = FastPath(refusing, switches, home).diverging(main, manifest, {"report-register"}, True)
    if not any(kind == "refused" for _, kind, _, _ in found):
        failures.append("fastpath: a report refusing a valid ledger was not reported")

    py = Python(binary, home)
    found, dev = py.diverging(main, manifest)
    if found or dev:
        failures.append(f"python: the unchanged ledger diverges: {found} {dev}")
    changed = wrapper("py", f'if [ "$1" = query ]; then "{binary}" "$@" | '
                            f'sed "s/250000.00/250001.00/"; else exec "{binary}" "$@"; fi')
    py.binary = changed
    found, dev = py.diverging(main, manifest)
    if not any(k == "postings:number" for k, _ in found):
        failures.append(f"python: a changed booked number was not reported: {found}")
    py.binary = binary
    # AVERAGE, exact: compared (not masked) through `lower_average`, so a
    # wrong pool cost is a finding. FIFO stands in for a broken AVERAGE.
    files, manifest = gen.generate(4, 200, "python-average")
    avg = gen.write(tmp / "avg", files, manifest)
    sales = sum(v for k, v in manifest["counts"].items() if k.startswith("sell_average_"))
    pools = len(lower_average(avg)[1]) // 3
    if not manifest["average_pools"] or sales < 10 or pools < 5:
        failures.append(f"python: the AVERAGE ledger has too little to compare: "
                        f"{sales} sales, {pools} pools")
    found, dev = py.diverging(avg, manifest)
    if found or dev:
        failures.append(f"python: an exact-average ledger diverges: {dev} {found}")
    fifo_dir = tmp / "fifo-copies"
    fifo_dir.mkdir()
    fifo = tmp / "fifo"
    fifo.write_text(f"""#!{sys.executable} -I
import os, shutil, sys, tempfile
from pathlib import Path
args = sys.argv[1:]
for i, a in enumerate(args):
    if a.endswith(".beancount"):
        copy = Path(tempfile.mkdtemp(dir={str(fifo_dir)!r})) / "l"
        shutil.copytree(Path(a).parent, copy)
        for f in copy.rglob("*.beancount"):
            f.write_text(f.read_text().replace(' "AVERAGE"\n', ' "FIFO"\n'))
        args[i] = str(copy / Path(a).name)
os.execv({binary!r}, [{binary!r}, *args])
""")
    fifo.chmod(0o755)
    py.binary = str(fifo)
    found, dev = py.diverging(avg, manifest)
    if not found or dev:
        failures.append(f"python: AVERAGE booked as FIFO was not reported: {dev} {found}")
    py.binary = binary
    # AVERAGE with repeating averages, which beancount cannot be lowered to
    # check: B-15 alone.
    for seed in range(1, 200):
        files, manifest = gen.generate(seed, 200, "booking,inexact=0.001")
        if not manifest["average_pools"] and any(
                k.startswith("sell_average_") for k in manifest["counts"]):
            break
    rep = gen.write(tmp / "rep", files, manifest)
    found, dev = py.diverging(rep, manifest)
    if dev != "B-15" or found:
        failures.append(f"python: a repeating-average ledger is not B-15 alone: {dev} {found}")
    # ... also with an error both tools report beside the refusal, and not
    # with one only beancount reports.
    files, manifest = gen.generate(seed, 200, "booking,inexact=0.001", "unopened")
    rep = gen.write(tmp / "rep-err", files, manifest)
    found, dev = py.diverging(rep, manifest)
    if dev != "B-15" or found:
        failures.append(f"python: a repeating-average ledger with an error both report "
                        f"is not B-15 alone: {dev} {found}")
    # The `tolerance` mix: compared clean (or with B-4's 28th digits) through
    # the B-10 lowering, and the lowering is what makes it so: without it the
    # elided-units lots' dates differ.
    for tseed in range(1, 60):
        tfiles, tman = gen.generate(tseed, 200, "tolerance")
        if tman["counts"].get("tol_cost"):
            break
    tol = gen.write(tmp / "tol", tfiles, tman)
    found, dev = py.diverging(tol, tman)
    if found or dev not in (None, "B-4"):
        failures.append(f"python: a tolerance ledger diverges: {dev} {found}")
    found, dev = py.diverging(tol, {**tman, "elided_unit_lots": False})
    if not any(k == "postings:cost_date" for k, _ in found):
        failures.append(f"python: an elided-units lot's date was not compared: {dev} {found}")
    hiding = wrapper("hide", f'[ "$1" = check ] && exit 0; exec "{binary}" "$@"')
    py.binary = hiding
    found, dev = py.diverging(rep, manifest)
    if dev or not found:
        failures.append(f"python: B-15 explained an error rledger did not report: {dev} {found}")
    py.binary = binary
    shutil.rmtree(tmp, ignore_errors=True)
    for f in failures:
        log(f"self-test FAILED: {f}")
    if not failures:
        log("self-test ok")
    return 1 if failures else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("check", choices=("fastpath", "python", "self-test"))
    ap.add_argument("--rledger", required=True)
    ap.add_argument("--seeds", default="1-20", help="e.g. 1-100,250")
    ap.add_argument("--size", type=int, default=300)
    ap.add_argument("--big-every", type=int, default=0,
                    help="every Nth seed is generated at --big-size (parallel paths)")
    ap.add_argument("--big-size", type=int, default=25000)
    ap.add_argument("--mix", default=None, help="default: all (fastpath), python (python)")
    ap.add_argument("--error-every", type=int, default=0,
                    help="every Nth seed carries one error shape (cycled)")
    ap.add_argument("--switches", type=Path, default=SWITCHES)
    ap.add_argument("--each", action="store_true",
                    help="fastpath: also each switch on its own")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--no-minimize", action="store_true")
    ap.add_argument("--minimize-budget", type=float, default=600)
    ap.add_argument("--max-findings", type=int, default=5,
                    help="minimize at most this many divergent seeds")
    args = ap.parse_args()

    binary = shutil.which(args.rledger) or args.rledger
    if not os.access(binary, os.X_OK):
        log(f"error: rledger not runnable: {args.rledger}")
        return 2
    binary = str(Path(binary).resolve())
    if args.check == "self-test":
        return self_test(binary)
    if args.out is None:
        ap.error("--out is required")
    mix = args.mix or ("python" if args.check == "python" else "all")
    args.out.mkdir(parents=True, exist_ok=True)
    opts = {"check": args.check, "binary": binary, "each": args.each, "mix": mix,
            "size": args.size, "big_every": args.big_every, "big_size": args.big_size,
            "error_every": args.error_every, "out": str(args.out.resolve())}
    if args.check == "fastpath":
        opts["switches"] = read_switches(args.switches)
        log("switches off: " + " ".join(f"{k}={v}" for k, v in opts["switches"].items()))
    else:
        _engine(opts)  # fail loudly now if beancount is missing or the wrong version

    seeds = parse_seeds(args.seeds)
    results = {"check": args.check, "mix": mix, "seeds": len(seeds), "clean": 0,
               "deviations": {}, "findings": [], "invalid": []}
    started = time.monotonic()
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futures = [pool.submit(check_seed, opts, n, seed) for n, seed in enumerate(seeds, 1)]
        for done, fut in enumerate(futures, 1):
            res = fut.result()
            if res.get("deviation"):
                d = res["deviation"]
                results["deviations"][d] = results["deviations"].get(d, 0) + 1
            if res["status"] == "clean":
                results["clean"] += 1
            elif res["status"] == "invalid":
                results["invalid"].append(res)
                log(f"seed {res['seed']}: INVALID generated ledger")
            else:
                results["findings"].append(res)
                log(f"seed {res['seed']}: " + ", ".join(
                    f"{d['key']} ({d['kind']})" for d in res["divergences"]))
            if done % 100 == 0:
                log(f"{done}/{len(seeds)} seeds, {time.monotonic() - started:.0f}s")

    if not args.no_minimize:
        engine = _engine(opts)
        for res in results["findings"][: args.max_findings]:
            key, manifest = res["divergences"][0]["key"], res["manifest"]
            env = engine.on if isinstance(engine, FastPath) else dict(os.environ)

            def valid(m, env=env):
                return subprocess.run([binary, "check", "--no-cache", str(m)], env=env,
                                      capture_output=True).returncode == 0

            # A ledger generated valid is minimized to a VALID ledger: a
            # divergence that needs an invalid ledger is a different finding.
            need_valid = res["error"] is None
            if args.check == "fastpath":
                def still(m, key=key, manifest=manifest):
                    return (any(k == key for k, _, _, _ in engine.diverging(m, manifest, {key}, need_valid))
                            and (not need_valid or valid(m)))
            else:
                def still(m, key=key, manifest=manifest):
                    return (any(k == key for k, _ in engine.diverging(m, manifest)[0])
                            and (not need_valid or valid(m)))
            scratch = Path(tempfile.mkdtemp(prefix="rl-diff-min-"))
            mdir = minimize(Path(res["dir"]), manifest, still, scratch / "l", args.minimize_budget)
            shutil.rmtree(scratch, ignore_errors=True)
            res["minimized"] = str(mdir)
            res["minimized_text"] = ledger_text(mdir)
            log(f"seed {res['seed']}: minimized to {mdir}")

    for res in results["findings"] + results["invalid"]:
        res.pop("manifest", None)
    (args.out / "summary.json").write_text(json.dumps(results, indent=1) + "\n")
    (args.out / "report.md").write_text(report(results))
    log(f"{args.check}: {len(seeds)} seeds in {time.monotonic() - started:.0f}s, "
        f"{results['clean']} clean, {len(results['findings'])} divergent, "
        f"{len(results['invalid'])} invalid, deviations {results['deviations']}")
    return 1 if results["findings"] or results["invalid"] else 0


def report(results: dict) -> str:
    out = [f"## Random ledgers: {results['check']} ({results['mix']} mix)", "",
           f"{results['seeds']} seeds: {results['clean']} clean, "
           f"{len(results['findings'])} divergent, {len(results['invalid'])} invalid.", ""]
    if results["deviations"]:
        out.append("Explained by documented deviations: " + ", ".join(
            f"{k} x{v}" for k, v in sorted(results["deviations"].items())) + ".")
        out.append("")
    for inv in results["invalid"]:
        out += [f"### Seed {inv['seed']}: generated ledger rejected by `rledger check`", "",
                f"`gen-random-ledger.py --seed {inv['seed']} --size {inv['size']} --mix {inv['mix']}`",
                "", "```", inv["check"].strip()[-1500:], "```", ""]
    for f in results["findings"]:
        out += [f"### Seed {f['seed']} (size {f['size']}, error {f['error']})", ""]
        for d in f["divergences"][:5]:
            out += [f"- `{d['key']}` ({d['kind']})", "", "```", d["detail"][:3000], "```", ""]
        if f.get("minimized_text"):
            out += ["Minimized ledger:", "", "```beancount", f["minimized_text"][:6000], "```", ""]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    sys.exit(main())
