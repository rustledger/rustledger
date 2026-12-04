#!/usr/bin/env python3
"""Generate the deterministic ledgers the profiling jobs run against.

Usage:

    python3 scripts/gen-profile-workload.py <shape> [transactions] > workload.beancount
    python3 scripts/gen-profile-workload.py --list

`profile.yml` calls this instead of carrying its own generator, so a profile
can be reproduced locally byte-for-byte. It used to be a heredoc inside the
workflow, which meant the only way to see what was being measured was to read
the YAML — and what it measured had drifted a long way from what rledger is
asked to do:

    subsystem            share of instructions on `simple`
    rustledger-parser    48%
    allocator            14.5%
    rowan (CST)          9.6%
    booking              0.3%   <-- the entire inventory engine

`simple` has no `{`, `^` or `#` anywhere in it. So it never books a lot, never
matches a reduction, and never triggers the three cost-brace / link / taglink
error passes that only run when those characters are present. Optimizing
against it would tune the cheapest path through the parser and leave the
subsystems real ledgers actually exercise unmeasured.

Every shape is seeded, so night-over-night instruction counts stay comparable;
the seed is per-shape so shapes do not accidentally share a transaction
sequence. Every CLEAN shape must also LOAD CLEANLY — a workload with errors
profiles the diagnostic paths instead of the happy path, which is a different
program.

The ERROR shapes (`ERROR_SHAPES`) are the opposite, on purpose: they exist to
profile those diagnostic paths, which a clean-only suite never runs. That is
how text-mode diagnostic rendering went quadratic in the length of the line
(a 20 KB junk line cost 16M instructions in v0.24.0 and 20 billion since)
without any profile noticing. An error shape must FAIL to load, with many
diagnostics; one that started loading cleanly would quietly measure the happy
path again.

`scripts/check-profile-workloads.sh` asserts all of these properties.
"""

from __future__ import annotations

import datetime
import random
import sys
from collections.abc import Sequence

# One transaction count for every shape, so cross-shape comparison is a
# comparison of WORK PER TRANSACTION rather than of ledger size.
DEFAULT_TXNS = 10000

SHAPES: dict[str, str] = {
    "simple": "Two-posting transfers, one currency. The historical workload — "
    "keep as the floor, not as the benchmark.",
    "investment": "Cost specs, per-unit prices and lot reductions. Exercises "
    "booking and inventory, which `simple` leaves at 0.3%.",
    "tagged": "Tags, links and posting metadata. Triggers the cost-brace, "
    "link and taglink error passes that `simple` skips entirely.",
    "multicurrency": "Several currencies with price directives and @ "
    "conversions. Exercises price lookup and multi-currency balancing.",
    "fifo": "Bare `{}` reductions against a FIFO account — how FIFO sells are "
    "normally written. The other four shapes reach the ordered-selection path "
    "twice in 2k transactions between them, so it was effectively unprofiled "
    "until it turned out to be quadratic (#2083).",
    "metadata": "Imported-ledger shape: several metadata keys of every value "
    "type on each transaction and posting. The largest regression since "
    "v0.24.0 (+38.6% instructions) was on this shape, which no profile ran.",
    "hledger": "The journal of hledger's cross-app benchmark (hledger.org/"
    "PERFORMANCE.html, `scripts/gen-hledger-perf-journal.py`) at 100,000 "
    "transactions: 1,000 accounts, 27 commodities, one `price` directive per "
    "transaction and an `@`/`@@` price on two in three. No shape above holds "
    "many commodities, many prices and many priced postings at once; on this "
    "one, converting `price` on the red tree took a quarter of `rledger "
    "check` (#3178).",
    "booking-fifo": "The nightly booking benchmark's lot-heavy ledger "
    "(`.github/bench/gen_booking.py`, seed 1): four commodities bought in "
    "new lots and sold partially, about a hundred lots open per commodity, "
    "under FIFO, each sale a bare `{}`. The reference for the two below, "
    "which hold the same trades.",
    "booking-strict": "The same trades under STRICT: each sale names its lots, "
    "one posting per lot taken (`{cost, date}`), so a sale spanning lots "
    "reduces one account several times. Booking copied that account per such "
    "sale, which made STRICT 2.5x slower than FIFO here.",
    "booking-average": "The same trades under AVERAGE: each sale draws from "
    "the commodity's pool, whose remainder carries a 28-place average cost, "
    "so every later average takes the exact path. That path, and a preview "
    "that copied the account, made AVERAGE 2x slower than FIFO here.",
    "native": "Beancount-native mix: lots bought and sold at dated costs, "
    "metadata of every type, monthly balance assertions and price directives "
    "together, as a real investment ledger has them. The cross-tool benchmark "
    "(`.github/bench/`) runs it on rledger and beancount only, next to "
    "hledger's synthetic journals, which have none of these features.",
    "errors": "A clean ledger with ~10% of lines replaced by junk: invalid "
    "tokens, bad dates, unterminated strings, a mid-file BOM, stray CRs. "
    "Profiles the error-recovery and diagnostic paths. Deliberately does NOT "
    "load cleanly.",
    "junkline": "One very long line of junk after a valid header; the argument "
    "is the line length in bytes, not a transaction count. Diagnostic "
    "rendering of a long line went quadratic once. Deliberately does NOT "
    "load cleanly.",
}

# Shapes that exist to exercise the error paths: they must FAIL to load (and
# `check-profile-workloads.sh` asserts that they do). Everything else must
# load cleanly.
ERROR_SHAPES = frozenset({"errors", "junkline"})

# Default size per shape where the transaction count is the wrong unit or the
# wrong scale. `errors` is smaller than the clean shapes because recovery
# costs several times more per line than a clean parse, and a regression to
# superlinear behavior there must come out as a big number, not a job that
# never finishes: v0.24.0 spent 439 billion instructions on 10k transactions of
# this shape. `junkline` is a byte count. `hledger` is the size of the
# external comparison it reproduces, where per-transaction overhead in the
# price and cost paths shows at scale.
DEFAULT_SIZE = {"errors": 2000, "junkline": 8000, "hledger": 100_000}


def _header(title: str, accounts: list[str], commodities: Sequence[str] = ()) -> None:
    print(f'option "title" "{title}"')
    print('option "operating_currency" "USD"')
    for c in commodities:
        print(f"1970-01-01 commodity {c}")
    for a in accounts:
        print(f"2020-01-01 open {a}")
    print()


def gen_simple(n: int) -> None:
    rng = random.Random(42)
    accounts = [
        "Assets:Bank:Checking",
        "Assets:Bank:Savings",
        "Expenses:Food",
        "Expenses:Rent",
        "Income:Salary",
        "Liabilities:CreditCard",
    ]
    _header("Profiling Workload — simple", [f"{a} USD" for a in accounts])
    d = datetime.date(2020, 1, 2)
    for i in range(n):
        d += datetime.timedelta(days=1)
        src, dst = rng.choice(accounts), rng.choice(accounts)
        amt = round(rng.uniform(1, 500), 2)
        print(f'{d.isoformat()} * "Payee {i}" "memo {i}"')
        print(f"  {src}  -{amt} USD")
        print(f"  {dst}   {amt} USD")


def gen_investment(n: int) -> None:
    """Buys that create lots and sells that reduce them.

    Sells are emitted only against a lot the generator knows is still open,
    and name that lot by BOTH its cost and its acquisition date, so every
    reduction matches exactly one lot under STRICT booking. A workload that
    fails to book would profile the error path instead of the inventory
    engine.

    The date is not decoration. Costs are drawn from a few tens of thousands
    of possible strings and there are thousands of buys per ticker, so two
    lots of the same ticker sharing a cost is a birthday-problem certainty,
    not an edge case — at n=10000 it happened 46 times. Naming the cost alone
    left those sells matching two lots, which STRICT is right to reject
    (#2097).
    """
    rng = random.Random(43)
    tickers = ["HOOL", "CORP", "ACME", "GLOB"]
    accounts = [
        "Assets:Broker:Cash USD",
        "Income:Gains USD",
        *[f"Assets:Broker:{t} {t}" for t in tickers],
    ]
    _header("Profiling Workload — investment", accounts, tickers)
    # Open lots per ticker: (units, cost, acquisition date) still held. The
    # date is what makes the sell's lot reference unambiguous when two buys
    # land on the same cost.
    held: dict[str, list[tuple[int, str, str]]] = {t: [] for t in tickers}
    d = datetime.date(2020, 1, 2)
    for i in range(n):
        d += datetime.timedelta(days=1)
        t = rng.choice(tickers)
        # Sell only when a lot exists; otherwise buy. Roughly 1 sell in 3.
        if held[t] and rng.random() < 0.33:
            units, cost, acquired = held[t].pop()
            price = f"{float(cost) * rng.uniform(0.8, 1.3):.2f}"
            print(f'{d.isoformat()} * "Sell {t}" "lot {i}"')
            print(
                f"  Assets:Broker:{t}  -{units} {t} "
                f"{{{cost} USD, {acquired}}} @ {price} USD"
            )
            print(f"  Assets:Broker:Cash  {units * float(price):.2f} USD")
            print("  Income:Gains")
        else:
            units = rng.randint(1, 50)
            cost = f"{rng.uniform(5, 400):.2f}"
            held[t].append((units, cost, d.isoformat()))
            print(f'{d.isoformat()} * "Buy {t}" "lot {i}"')
            print(f"  Assets:Broker:{t}   {units} {t} {{{cost} USD}}")
            print(f"  Assets:Broker:Cash  -{units * float(cost):.2f} USD")


def gen_fifo(n: int) -> None:
    """Bare `{}` reductions against a FIFO account.

    `investment` writes every sell with an explicit cost, which resolves
    through the cost index and never exercises ordered selection. Real FIFO
    ledgers write `{}` and let the booking method choose the lot, which walks
    lots in date order instead — a different code path with different scaling,
    and the one that turned out to be quadratic in #2083.

    One account and one commodity on purpose: the cost is proportional to lots
    held in the account being reduced, so spreading lots over several accounts
    would divide the very quantity this shape exists to grow.
    """
    rng = random.Random(45)
    _header(
        "Profiling Workload — fifo",
        ['Assets:Broker:HOOL HOOL "FIFO"', "Assets:Broker:Cash USD", "Income:Gains USD"],
        ["HOOL"],
    )
    d = datetime.date(2020, 1, 2)
    held = 0
    for _ in range(n):
        d += datetime.timedelta(days=1)
        # Roughly one sell in three, and only when there is something to sell,
        # so the workload never profiles the error path.
        if held > 0 and rng.random() < 0.33:
            units = rng.randint(1, min(held, 10))
            held -= units
            price = f"{rng.uniform(5, 400):.2f}"
            print(f'{d.isoformat()} * "Sell HOOL"')
            print(f"  Assets:Broker:HOOL  -{units} HOOL {{}} @ {price} USD")
            print(f"  Assets:Broker:Cash  {units * float(price):.2f} USD")
            print("  Income:Gains")
        else:
            units = rng.randint(1, 50)
            held += units
            cost = f"{rng.uniform(5, 400):.2f}"
            print(f'{d.isoformat()} * "Buy HOOL"')
            print(f"  Assets:Broker:HOOL   {units} HOOL {{{cost} USD}}")
            print(f"  Assets:Broker:Cash  -{units * float(cost):.2f} USD")


def gen_tagged(n: int) -> None:
    """Tags, links and metadata on both transactions and postings.

    `#` and `^` are what gate three whole-tree error passes in
    `parse_via_cst_inner`; `simple` contains neither character, so those
    passes are dead code in every profile taken so far.
    """
    rng = random.Random(44)
    accounts = ["Assets:Bank:Checking", "Expenses:Travel", "Expenses:Food", "Income:Salary"]
    tags = ["trip-japan", "reimbursable", "q1", "personal", "business"]
    _header("Profiling Workload — tagged", [f"{a} USD" for a in accounts])
    d = datetime.date(2020, 1, 2)
    for i in range(n):
        d += datetime.timedelta(days=1)
        src, dst = rng.choice(accounts), rng.choice(accounts)
        amt = round(rng.uniform(1, 500), 2)
        tag = rng.choice(tags)
        print(
            f'{d.isoformat()} * "Payee {i}" "memo {i}" #{tag} ^invoice-{i % 997}'
        )
        print(f'  reference: "REF-{i}"')
        print(f"  priority: {i % 7}")
        print(f"  {src}  -{amt} USD")
        print(f'    note: "leg a"')
        print(f"  {dst}   {amt} USD")


def gen_metadata(n: int) -> None:
    """Metadata on every transaction and posting, the way importers write it.

    `tagged` carries two transaction keys and one posting key, all strings or
    integers. Imported ledgers carry more, of every value type (string, bool,
    number, date, account, currency, amount), on postings as well — and that
    shape is where the formatter and the parser's metadata handling spent the
    instructions `tagged` never showed.
    """
    rng = random.Random(46)
    accounts = [
        "Assets:Bank:Checking",
        "Assets:Bank:Savings",
        "Expenses:Food",
        "Expenses:Rent",
        "Income:Salary",
        "Liabilities:CreditCard",
    ]
    _header("Profiling Workload — metadata", [f"{a} USD" for a in accounts])
    d = datetime.date(2020, 1, 2)
    for i in range(n):
        d += datetime.timedelta(days=1)
        src, dst = rng.choice(accounts), rng.choice(accounts)
        amt = round(rng.uniform(1, 500), 2)
        print(f'{d.isoformat()} * "Payee {i}" "memo {i}"')
        print(f'  id: "txn-{i + 1}"')
        print('  source: "bank-import"')
        print(f"  imported: {'TRUE' if i % 3 else 'FALSE'}")
        print(f"  import-date: {d.isoformat()}")
        print(f"  batch: {i // 50}")
        print(f"  counterparty: {dst}")
        print(f"  {src}  -{amt} USD")
        print('    category: "auto"')
        print(f"    original: {amt} USD")
        print(f"  {dst}   {amt} USD")
        print('    category: "auto"')
        print("    currency-hint: USD")


def gen_errors(n: int) -> None:
    """A clean ledger with about one line in ten replaced by junk.

    Every junk line is a different kind of mistake, so the workload walks
    every recovery path rather than one of them many times: an invalid token,
    an impossible date, a malformed number, a byte-order mark in the middle
    of the file, an unterminated string, stray `}{` after tags, a line
    starting with a bare account, a stray carriage return. Seeded, so the set
    and order of mistakes is the same every night.

    Built on `simple`'s transactions rather than on its own, so the clean
    lines cost what a clean parse costs and the difference is the errors.
    """
    import contextlib
    import io

    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        gen_simple(n)
    rng = random.Random(47)
    junk = [
        "@@@ ### !!!",
        "2024-13-45 open Assets:Impossible",
        "  Assets:Bank:Checking  12.3.4 USD",
        "\ufeff2020-01-01 open Assets:Bom",
        "foo bar baz qux",
        '  Expenses:Food   10 USD  extra garbage "unterminated',
        '2021-01-01 * "x" "y" #tag ^link }{ ',
        "#! mid #! line #! garbage",
        "Assets:NoDate 10 USD",
        '  key: "val" stray',
        "2021-02-02 balance Assets:Bank:Checking 1 USD ;\r",
        "*** org heading",
        "  ! weird",
    ]
    out = []
    for line in buf.getvalue().split("\n"):
        r = rng.random()
        if r < 0.10:
            out.append(rng.choice(junk))
        if r > 0.97:
            line += "\r"
        out.append(line)
    sys.stdout.write("\n".join(out))


def gen_junkline(n: int) -> None:
    """A valid header, then a single line of `n` bytes of junk.

    Space-separated words: each is a token the lexer accepts and the parser
    rejects, so the line is one long error whose diagnostic has to point
    into it. Rendering that diagnostic was once quadratic in the line length.
    """
    print("2020-01-01 open Assets:A")
    word = "foo "
    print(word * max(1, n // len(word)))


def gen_multicurrency(n: int) -> None:
    rng = random.Random(45)
    currencies = ["EUR", "GBP", "JPY", "CHF"]
    accounts = [
        "Assets:Bank:USD USD",
        "Income:Salary USD",
        *[f"Assets:Bank:{c} {c}" for c in currencies],
    ]
    _header("Profiling Workload — multicurrency", accounts, currencies)
    d = datetime.date(2020, 1, 2)
    for i in range(n):
        d += datetime.timedelta(days=1)
        c = rng.choice(currencies)
        rate = round(rng.uniform(0.7, 150.0), 4)
        amt = round(rng.uniform(10, 900), 2)
        # A price directive every few transactions, so the price map grows.
        if i % 5 == 0:
            print(f"{d.isoformat()} price {c} {rate} USD")
        print(f'{d.isoformat()} * "FX {i}" "memo {i}"')
        print(f"  Assets:Bank:{c}   {amt} {c} @ {rate} USD")
        print(f"  Assets:Bank:USD  -{amt * rate:.2f} USD")


def gen_hledger(n: int) -> None:
    # The #2742 generator, not a copy of it: one definition of the shape.
    import importlib.util
    import pathlib

    path = pathlib.Path(__file__).resolve().parent / "gen-hledger-perf-journal.py"
    spec = importlib.util.spec_from_file_location("genhledger", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.main([str(n)])


def _gen_booking(method: str):
    """The booking benchmark's ledger under `method`, at the nightly's seed.

    `.github/bench/gen_booking.py` is the definition, as `gen_hledger` uses
    #2742's generator: the instruction counts are of the ledger the wall-clock
    benchmark times, not of a copy that could drift from it.
    """

    def gen(n: int) -> None:
        import importlib.util
        import pathlib

        path = pathlib.Path(__file__).resolve().parent.parent / ".github" / "bench" / "gen_booking.py"
        spec = importlib.util.spec_from_file_location("genbooking", path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        mod.generate(n, method, 1, sys.stdout)

    return gen


def gen_native(n: int) -> None:
    """Every beancount-native feature at once: lots, metadata, assertions, prices.

    The other shapes each isolate one feature, which is what a profile wants.
    The cross-tool wall-clock benchmark wants the opposite: one ledger shaped
    like a real investment ledger, to set beside hledger's synthetic journals
    (two-posting transfers with `@`/`@@` costs, nothing else) that every tool
    can read. Per day, about one transaction in three is a lot buy or a sell
    that names its lot by cost AND date (unambiguous under STRICT, as in
    `investment`), the rest are imported-style transfers with transaction and
    posting metadata of several value types (as in `metadata`). Every 30 days
    each ticker gets a price and both cash accounts get a balance assertion,
    computed here from the exact amounts written, so every assertion holds.
    """
    from decimal import Decimal

    rng = random.Random(48)
    tickers = ["HOOL", "CORP", "ACME", "GLOB"]
    bank = ["Assets:Bank:Checking", "Assets:Bank:Savings", "Liabilities:CreditCard"]
    spend = ["Expenses:Food", "Expenses:Rent", "Expenses:Travel"]
    accounts = [
        *[f"{a} USD" for a in bank + spend],
        "Income:Salary USD",
        "Assets:Broker:Cash USD",
        "Income:Gains USD",
        *[f"Assets:Broker:{t} {t}" for t in tickers],
    ]
    _header("Profiling Workload — native", accounts, tickers)
    asserted = ["Assets:Bank:Checking", "Assets:Broker:Cash"]
    balance = {a: Decimal(0) for a in asserted}
    held: dict[str, list[tuple[int, str, str]]] = {t: [] for t in tickers}
    d = datetime.date(2020, 1, 2)
    for i in range(n):
        d += datetime.timedelta(days=1)
        if i % 30 == 0:
            for t in tickers:
                print(f"{d.isoformat()} price {t} {rng.uniform(5, 400):.2f} USD")
            # Asserted at the start of `d`, before today's transaction.
            for a in asserted:
                print(f"{d.isoformat()} balance {a} {balance[a]} USD")
        if rng.random() < 0.33:
            t = rng.choice(tickers)
            if held[t] and rng.random() < 0.4:
                units, cost, acquired = held[t].pop(rng.randrange(len(held[t])))
                price = f"{float(cost) * rng.uniform(0.8, 1.3):.2f}"
                cash = f"{units * float(price):.2f}"
                balance["Assets:Broker:Cash"] += Decimal(cash)
                print(f'{d.isoformat()} * "Broker" "Sell {t}" #trade ^lot-{acquired}')
                print(f'  order-id: "S-{i}"')
                print(f"  Assets:Broker:{t}  -{units} {t} {{{cost} USD, {acquired}}} @ {price} USD")
                print(f"  Assets:Broker:Cash  {cash} USD")
                print("  Income:Gains")
            else:
                units = rng.randint(1, 50)
                cost = f"{rng.uniform(5, 400):.2f}"
                cash = f"{units * float(cost):.2f}"
                held[t].append((units, cost, d.isoformat()))
                balance["Assets:Broker:Cash"] -= Decimal(cash)
                print(f'{d.isoformat()} * "Broker" "Buy {t}" #trade ^lot-{d.isoformat()}')
                print(f'  order-id: "B-{i}"')
                print(f"  Assets:Broker:{t}   {units} {t} {{{cost} USD}}")
                print(f"    settled: {d.isoformat()}")
                print(f"  Assets:Broker:Cash  -{cash} USD")
        else:
            if i % 15 == 0:
                src, dst = "Income:Salary", "Assets:Bank:Checking"
                amt = f"{rng.uniform(2000, 4000):.2f}"
            elif i % 7 == 0:
                src, dst = "Assets:Bank:Checking", "Assets:Broker:Cash"
                amt = f"{rng.uniform(100, 1500):.2f}"
            else:
                src, dst = rng.choice(bank), rng.choice(spend)
                amt = f"{rng.uniform(1, 300):.2f}"
            for a, sign in ((src, -1), (dst, 1)):
                if a in balance:
                    balance[a] += sign * Decimal(amt)
            print(f'{d.isoformat()} * "Payee {i % 211}" "memo {i}"')
            print(f'  id: "txn-{i + 1}"')
            print(f"  imported: {'TRUE' if i % 3 else 'FALSE'}")
            print(f"  import-date: {d.isoformat()}")
            print(f"  counterparty: {dst}")
            print(f"  {src}  -{amt} USD")
            print('    category: "auto"')
            print(f"  {dst}   {amt} USD")
            print(f"    original: {amt} USD")


GENERATORS = {
    "simple": gen_simple,
    "investment": gen_investment,
    "tagged": gen_tagged,
    "multicurrency": gen_multicurrency,
    "fifo": gen_fifo,
    "metadata": gen_metadata,
    "native": gen_native,
    "booking-fifo": _gen_booking("FIFO"),
    "booking-strict": _gen_booking("STRICT"),
    "booking-average": _gen_booking("AVERAGE"),
    "errors": gen_errors,
    "junkline": gen_junkline,
    "hledger": gen_hledger,
}


def main() -> int:
    args = sys.argv[1:]
    if not args or args[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if args[0] == "--list":
        for name, why in SHAPES.items():
            print(f"{name:15} {why}")
        return 0
    shape = args[0]
    if shape not in GENERATORS:
        print(
            f"unknown shape {shape!r}; known: {', '.join(GENERATORS)}",
            file=sys.stderr,
        )
        return 2
    n = int(args[1]) if len(args) > 1 else DEFAULT_SIZE.get(shape, DEFAULT_TXNS)
    GENERATORS[shape](n)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
