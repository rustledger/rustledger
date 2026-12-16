#!/usr/bin/env python3
"""Seeded generator of VALID Beancount ledgers that stress the hard paths.

    python3 -I scripts/gen-random-ledger.py --seed 7 --size 400 --out /tmp/l7
    python3 -I scripts/gen-random-ledger.py --seed 7 --mix python --out /tmp/l7
    python3 -I scripts/gen-random-ledger.py --seed 7 --mix "buy=5,sell=5" ...
    python3 -I scripts/gen-random-ledger.py --seed 7 --error unbalanced ...

Writes a multi-file ledger into `--out`:

    main.beancount          options, plugins, commodities, the includes
    accounts.beancount      every `open` (per-account booking methods)
    journal/<year>.beancount  the dated entries of one year, in date order
    manifest.json           seed, size, mix, what was generated, window dates

`main.beancount` is the file to load. The output is a pure function of
(seed, size, mix, error): one `random.Random(seed)`, no clock, no
environment, no iteration over a hash-ordered container, so it is
byte-for-byte reproducible (`--self-test` checks that).

Why it exists. The fixed corpora (tracked ledgers, the compat corpus, the
fuzz corpus) never produce the particular shapes recent bugs lived in
(#3236 same-day sales on a window boundary and contra legs, #3237 running
totals near the 28-digit ceiling, #3216 earnings roll-ups). This writes
rich, valid ledgers of those shapes on demand, for the differential checks
in `scripts/random-ledger-diff.py`.

What a ledger can hold (each a "shape", weighted by the mix):

  * lots at cost: per-unit `{c}`, total `{{T}}` and compound `{c # f}`
    costs, with a lot date or label sometimes, a price `@` sometimes;
  * reductions under every booking method, global
    (`option "booking_method"`) and per account (`open ... "FIFO"`):
    STRICT, FIFO, LIFO, HIFO, AVERAGE and NONE; partial, multi-lot and
    exact-exhaust sales; STRICT naming its lots by cost, date, label or a
    total match; lot transfers between accounts; repeated lot identities
    on one day (merged lots, #2118); opening lots against equity;
  * elided amounts (interpolation) and `@` / `@@` prices;
  * several currencies (USD, EUR, GBP), conversions between them, and a
    broker holding lots at an EUR cost;
  * `pad` + `balance`, `balance` exact and with `~` tolerances, and
    residuals inside the inferred tolerance;
  * `include`s across files (explicit and glob);
  * tags, links, metadata of every value kind, `pushtag` / `pushmeta`;
  * same-date ties (the share of same-day events grows with `--size`, so
    a large ledger crosses the parallel parse / booking thresholds);
  * amounts with many decimal places, up to 28 significant digits, with
    every running total kept within 28 (the generator checks);
  * native plugins: implicit_prices, check_closing, auto_accounts,
    sellgains, check_commodity, leafonly, check_drained, noduplicates;
  * notes, events, a closed account;
  * (the `tolerance` preset only) the tolerance options
    `inferred_tolerance_default` (none, `*:q`, per currency, both),
    `tolerance_multiplier` (0.05 to 1.5) and `infer_tolerance_from_cost`
    (TRUE / FALSE / unset), applied to every shape above; and amounts left
    for booking to find: a number without its currency (`Assets:X  -12.3456`),
    a price or a cost without units (`Assets:X  @ 1.25 USD`,
    `Assets:X  {41.25 USD}`), a units currency without its number
    (`Assets:X  EUR @ 1.25 USD`), a price number without its currency
    (`@ 1.25`, `EUR @ 1.25`, `50.00 EUR @ 1.25`), and whole numbers whose
    quotient does not terminate (`EUR @ 17374 USD` against `-3552760 USD`,
    `7 EUR @ USD`). The shapes of #3413, #3414 and #3421.

Validity. Every ledger it writes must pass `rledger check` (exit 0) and
bean-check 3.2.3, unless `--error` asked for one error shape, which then
injects exactly one entry both tools must reject. The generator simulates
the ledger (balances, lots in beancount's inventory order, each method's
lot order) to write only entries that hold, and it books ties the way
beancount does (a stable sort; LIFO keeps insertion order among same-date
lots). Where the outcome of a booking depends on a tie it does not write a
number that depends on it: the gain is left to interpolation.

Mixes (`--mix`): `all` (default) uses every shape; `python` leaves out
the totals beancount rounds differently by design (totals that do not divide
evenly, B-1/B-2/B-3) so every ledger of it is comparable with beancount;
`python-average` is `python` with AVERAGE booking weighted heavily;
`booking` weights lot shapes heavily; `tolerance` is `python` with tolerance
options drawn and the elided-amount shapes on (below). A mix can also be
`name=weight,...` over `SHAPES` and `KNOBS`, optionally after a preset
(`python,sell=9`, `python,options=1`).

The `tolerance` preset. Which number booking fills in, and whether the
transaction then balances, depend there on beancount's tolerance rules, so
the generator books every transaction of such a ledger against a model of
beancount 3.2.3 (`bc_book`; see "beancount's booking model" below) and keeps
its running balances from that. It writes no transaction beancount would
reject; where that is rustledger deliberately differing it counts the skip
in the manifest: B-20 (`avoid_b20`: beancount rounds a filled-in number to a
grid its own check then rejects, rledger books the exact number), B-4
(`avoid_b4`: beancount's 28-digit weight of a solved quotient misses a total
with no tolerance) and B-9 (`avoid_b9`). It writes no elided-units sale
(B-6, #2657), and no `balance` of a quotient left at 28 digits (rledger keeps
a 29th). Two deviations it does write, for `random-ledger-diff.py` to handle:
a lot bought with its units elided, whose date beancount leaves unset (B-10;
`manifest.json`'s `elided_unit_lots`, lowered), and the 28th digit of such a
quotient (B-4, masked digit by digit). The other mixes never draw the
preset's options or accounts, so they write the bytes they always wrote.

AVERAGE booking and beancount (B-15). Beancount refuses every reduction of
an AVERAGE account (`AVERAGE method is not supported`), so it cannot judge
an AVERAGE ledger as written. It can judge an equivalent one: before each
AVERAGE sale, sell the whole pool at its lots' own costs and buy it back as
one lot at the pool's total cost (`{{T}}`, so beancount itself divides out
the average). The pool then holds one lot, the sale names it, and booking
needs no method. The generator writes what that needs as a comment just
above each such sale, `; rl-average-pool <account> <commodity> <units>
<total> <currency>`, which both tools ignore; `random-ledger-diff.py python`
expands the comments into those transactions, books the accounts STRICT
instead of AVERAGE, and compares beancount on that ledger with rledger on
this one. For the buy-back to balance exactly in beancount, the pool's
average must terminate: in an "exact-average" ledger (every `python` mix,
nine in ten of the others; `manifest.json`'s `average_pools`) each buy
into a non-empty AVERAGE pool picks its quantity so the pool's units are a
2^a 5^b integer over a power of ten, and an average that would still need
more than 20 digits is not written. The other ledgers keep arbitrary
(repeating) averages for the fast-path check, and are the ones B-15 masks.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from dataclasses import dataclass
from datetime import date, timedelta
from decimal import Context, Decimal, localcontext
from pathlib import Path

START = date(2020, 1, 1)
OPEN_DATE = START - timedelta(days=1)
#: Days a ledger spans, whatever its size: a large one has many events a day.
SPAN_DAYS = 1100
MAX_DIGITS = 28
EXACT = Context(prec=200)
#: Digits an AVERAGE pool's average may take in an exact-average ledger: few
#: enough that the pool's total (units times it) stays within 28.
MAX_AVERAGE_DIGITS = 20
#: 2^a 5^b: a pool whose units are one of these over a power of ten has an
#: average that terminates, whatever its total cost.
SMOOTH = sorted(2**a * 5**b for a in range(30) for b in range(13) if 2**a * 5**b <= 10**8)
#: The comment above an AVERAGE sale that `random-ledger-diff.py` expands
#: into the pool's buy-back for beancount (see the module docstring).
POOL_NOTE = "; rl-average-pool"

SHAPES: dict[str, float] = {
    "salary": 3, "expense": 5, "split": 2, "fx": 2, "fx_total": 1,
    "euro_expense": 1, "buy": 5, "sell": 4, "transfer": 0.6,
    "opening_lot": 0.4, "dup_lot": 0.5, "crypto": 1, "highprec": 1,
    "pad": 0.6, "balance": 1.5, "price": 1, "dividend": 0.6,
    "tolerance": 0.6, "multicurrency": 0.5, "note": 0.4, "push": 0.3,
    "inexact": 0.3, "average": 1.5, "none": 1,
    # Elided-amount shapes (the `tolerance` preset; off everywhere else, so
    # every other mix writes the bytes it always wrote).
    "tol_number": 0, "tol_price": 0, "tol_cost": 0, "tol_units_ccy": 0,
    "tol_bare_price": 0, "tol_divide": 0,
}
TOL_SHAPES = tuple(s for s in SHAPES if s.startswith("tol_"))
#: Ledger-level knobs a mix can set beside the shape weights. `options` is
#: the chance a ledger draws tolerance options (see `draw_options`).
KNOBS: dict[str, float] = {"options": 0}
PRESETS = {
    "all": {},
    "python": {"inexact": 0},
    "python-average": {"inexact": 0, "average": 8},
    "booking": {"buy": 10, "sell": 9, "transfer": 2, "dup_lot": 2,
                "opening_lot": 1, "average": 3, "none": 2},
    "tolerance": {"inexact": 0, "options": 1, "tol_number": 1.5, "tol_price": 1.5,
                  "tol_cost": 1, "tol_units_ccy": 1, "tol_bare_price": 1,
                  "tol_divide": 1.2, "fx": 3, "split": 3, "tolerance": 1.5},
}
ERRORS = ("unbalanced", "balance", "unopened", "overdraw", "ambiguous", "closed")

METHOD_ACCOUNTS = {
    "Assets:Broker:Fifo": "FIFO", "Assets:Broker:Lifo": "LIFO",
    "Assets:Broker:Hifo": "HIFO", "Assets:Broker:Strict": "STRICT",
    "Assets:Broker:Average": "AVERAGE", "Assets:Broker:None": "NONE",
}
DEFAULT_BROKER = "Assets:Broker:Default"
EURO_BROKER = "Assets:Broker:Euro"
CRYPTO = "Assets:Crypto:Wallet"
TICKERS = ("ACME", "BOLT", "CRUX", "DYNE")
EURO_TICKERS = ("EUSTK",)
CASH = {"USD": "Assets:Bank:Checking", "EUR": "Assets:Bank:Euro",
        "GBP": "Assets:Bank:Pound"}
EXPENSES = ("Expenses:Food", "Expenses:Rent", "Expenses:Misc", "Expenses:Books")
AUTO_EXPENSES = ("Expenses:Auto:Parking", "Expenses:Auto:Fuel")
PAYEES = ("Grocer", "Landlord", "Café Rouge", "Bookshop", "Utility Co",
          'The "Quoted" Inn', "Employer")
OLD = "Assets:Old:Account"
PLUGINS = ("implicit_prices", "check_closing", "auto_accounts", "sellgains",
           "check_commodity", "leafonly", "check_drained", "noduplicates")


def fmt(d: Decimal) -> str:
    """A number as a ledger writes it: no exponent, no `-0`."""
    if d == 0:
        d = abs(d)
    s = format(d, "f")
    return s


def digits(d: Decimal) -> int:
    """Significant digits rust_decimal needs to hold `d` at its scale."""
    t = d.as_tuple()
    return max(len(t.digits), -t.exponent if isinstance(t.exponent, int) else 0)


def q(d: Decimal, places: int) -> Decimal:
    return d.quantize(Decimal(1).scaleb(-places))


@dataclass
class Lot:
    units: Decimal
    cost: Decimal  # per unit, exact
    ccy: str
    date: date
    label: str | None
    exact: bool = True  # False: a cost that does not divide evenly (B-2)


class Skip(Exception):
    """An event that cannot be written in the current state; nothing changed."""


def parse_mix(spec: str) -> dict[str, float]:
    """Shape weights and knobs (`KNOBS`) of a mix, in one dict."""
    weights = dict(SHAPES) | dict(KNOBS)
    for part in [p.strip() for p in (spec or "all").split(",") if p.strip()]:
        if part in PRESETS:
            weights.update(PRESETS[part])
            continue
        name, _, value = part.partition("=")
        if name not in weights or not value:
            raise SystemExit(f"unknown mix element {part!r}: presets {sorted(PRESETS)}, "
                             f"shapes {sorted(SHAPES)}, knobs {sorted(KNOBS)}")
        weights[name] = float(value)
    return weights


# ------------------------------------------------- beancount's booking model
#
# A ledger of the `tolerance` preset (any `tol_*` shape, or the `options`
# knob) is written against a model of beancount 3.2.3's booking and balance
# check, because its tolerance options and elided amounts make the numbers
# booking fills in depend on rules the default ledgers never reach:
#
#  * `interpolate.infer_tolerances`: per currency, the coarsest written
#    exponent times `tolerance_multiplier`, floored by the per-currency
#    `inferred_tolerance_default`, plus (`infer_tolerance_from_cost`) each
#    cost / price number times its units' tolerance; `*` answers a currency
#    the map lacks. Run on the transaction as written to pick the grid a
#    filled-in number is rounded to (`quantize_with_tolerance`: the exponent
#    of twice the tolerance, when that has under 5 digits), and on the booked
#    one, leaving out what booking filled in (`__automatic__`), to judge the
#    residual;
#  * `booking_full.interpolate_group`: the one missing number of a currency
#    group from the others' weights, units through a price (`weight / P`) or
#    a cost (`(weight - total) / per`), in the 28-digit `decimal` context.
#
# The model decides two things: what each filled-in number is (so running
# balances, and the `balance` entries written from them, stay right), and
# whether beancount accepts the transaction. A transaction beancount would
# reject is not written (`Skip`): with the generator's own exact arithmetic
# that only happens where rustledger deliberately differs (B-20: beancount
# rounds a filled-in number to a grid its own check then rejects; B-4: its
# 28-digit weight of a solved number misses an integer total that has no
# tolerance; B-9: a negative solved price), and every such skip is counted
# in the manifest (`avoid_b20`, `avoid_b4`, `avoid_b9`).

#: beancount's arithmetic: the `decimal` module's default context.
BC = Context(prec=28)
#: `interpolate.MAXIMUM_TOLERANCE` and `MAX_TOLERANCE_DIGITS`.
BC_MAX_TOLERANCE = Decimal("0.5")
BC_MAX_TOLERANCE_DIGITS = 5
#: Values the `options` knob draws.
MULTIPLIERS = ("0.05", "0.1", "0.2", "0.3", "0.4", "0.45", "0.5", "0.6", "0.75", "1", "1.5")
TOL_DEFAULTS = ("0.0005", "0.001", "0.005", "0.01", "0.05")
TOL_DEFAULT_CURRENCIES = ("USD", "EUR", "GBP", "DYNE", "HPX")
#: The accounts of the elided-amount shapes. Each holds one currency, which
#: is what lets beancount give a posting there its units currency.
TOL_EURO = "Assets:Tol:Euro"      # EUR, `open ... EUR` (#3413's E5002)
TOL_POUND = "Assets:Tol:Pound"    # GBP, unconstrained
TOL_STOCK = "Assets:Tol:Stock"    # DYNE, at cost and not, only ever bought
TOL_TICKER = "DYNE"
#: Integer amounts and quotients that do not terminate (#3421): each holds
#: EUR whose balance takes 28 digits after one such buy, so there are several.
TOL_DIVS = tuple(f"Assets:Tol:Div:{x}" for x in "ABCDEF")


class _Missing:
    """beancount's `MISSING`: a number or currency booking must fill in."""

    def __repr__(self) -> str:
        return "MISSING"


MISSING = _Missing()
NUM = r"-?\d[\d,]*(?:\.\d*)?|-?\.\d+"
CCY = r"[A-Z][A-Z0-9'._-]*"


@dataclass
class Leg:
    """One posting as beancount's parser reads it (`MISSING` where elided)."""
    account: str
    number: object = MISSING           # Decimal | MISSING
    currency: object = MISSING         # str | MISSING
    auto: bool = False                 # a bare account: no units at all
    cost: tuple | None = None          # CostSpec (per, total, currency); per MISSING: a lot named by `{}`, date or label
    price: tuple | None = None         # (number, currency), per unit
    automatic: bool = False            # booking filled a number in (`__automatic__`)
    exact: Decimal | None = None       # an auto-posting's number before rounding


def parse_leg(text: str) -> Leg:
    """A posting line the generator writes, as beancount parses it."""
    import re
    first = text.split("\n")[0]
    acct, _, rest = first.partition("  ")
    rest = rest.strip()
    leg = Leg(acct.strip())
    if not rest:
        leg.auto = True
        return leg
    m = re.search(r"(?:^|\s)(@@?)(?:\s+(.*))?$", rest)
    if m:
        rest = rest[: m.start()].strip()
        num, ccy = MISSING, MISSING
        for tok in (m.group(2) or "").split():
            if re.fullmatch(NUM, tok):
                num = Decimal(tok)
            else:
                ccy = tok
        leg.price = (num, ccy, m.group(1) == "@@")
    m = re.search(r"\{\{(.*)\}\}|\{(.*)\}", rest)
    if m:
        total_form = m.group(1) is not None
        inner = m.group(1) if total_form else m.group(2)
        rest = rest[: m.start()].strip()
        per, total, ccy = MISSING, None, MISSING
        for comp in (c.strip() for c in inner.split(",")):
            if not comp or comp.startswith('"') or re.fullmatch(r"\d{4}-\d\d-\d\d", comp):
                continue
            nums = re.findall(NUM, comp.replace("#", " "))
            ccys = [t for t in comp.replace("#", " ").split() if re.fullmatch(CCY, t)]
            if ccys:
                ccy = ccys[0]
            if total_form:
                per, total = Decimal(0), Decimal(nums[0])
            elif "#" in comp:
                before, _, after = comp.partition("#")
                per = Decimal(before.strip()) if before.strip() else MISSING
                total = Decimal(after.split()[0])
            elif nums:
                per = Decimal(nums[0])
        leg.cost = (per, total, ccy)
    for tok in rest.split():
        if re.fullmatch(NUM, tok):
            leg.number = Decimal(tok)
        else:
            leg.currency = tok
    if leg.price is not None:
        num, ccy, total = leg.price
        if total and isinstance(num, Decimal) and isinstance(leg.number, Decimal):
            # The parser divides an `@@` total out into a per-unit price.
            num = Decimal(0) if not leg.number else BC.divide(num, abs(leg.number))
        leg.price = (num, ccy)
    return leg


def bc_tolerances(legs: list[Leg], opts) -> tuple[dict, Decimal]:
    """`interpolate.infer_tolerances` (mode max): (map, the `*` default)."""
    default_map, mult, use_cost = opts
    seen = set()
    for leg in legs:
        if not leg.auto:
            seen.add(leg.currency)
        if leg.cost:
            seen.add(leg.cost[2])
        if leg.price:
            seen.add(leg.price[1])
    tol = {c: t for c, t in default_map.items() if c == "*" or c in seen}
    cost_tol: dict = {}
    for leg in legs:
        if leg.automatic or leg.auto or not isinstance(leg.number, Decimal):
            continue
        expo = leg.number.as_tuple().exponent
        if expo >= 0:
            continue
        t = BC.multiply(Decimal(1).scaleb(expo), mult)
        tol[leg.currency] = max(t, tol[leg.currency]) if leg.currency in tol else t
        if not use_cost:
            continue
        if leg.cost is not None:
            per, total, ccy = leg.cost
            ct = BC_MAX_TOLERANCE
            for n in (total, per):
                if isinstance(n, Decimal):
                    ct = min(BC.multiply(t, n), ct)
            cost_tol[ccy] = BC.add(cost_tol.get(ccy, Decimal(0)), ct)
        if leg.price is not None and isinstance(leg.price[0], Decimal):
            pt = min(BC.multiply(t, leg.price[0]), BC_MAX_TOLERANCE)
            cost_tol[leg.price[1]] = BC.add(cost_tol.get(leg.price[1], Decimal(0)), pt)
    for ccy, t in cost_tol.items():
        tol[ccy] = max(t, tol[ccy]) if ccy in tol else t
    default = tol.pop("*", Decimal(0))
    return tol, default


def bc_quantize(tolerances: tuple[dict, Decimal], ccy, number: Decimal) -> Decimal:
    """`interpolate.quantize_with_tolerance`."""
    tol, default = tolerances
    t = tol.get(ccy, default)
    if t:
        quantum = BC.multiply(t, Decimal(2)).normalize(BC)
        if len(quantum.as_tuple().digits) < BC_MAX_TOLERANCE_DIGITS:
            number = number.quantize(quantum, context=BC)
    return number


def bc_weight(leg: Leg) -> tuple[str, Decimal]:
    """`convert.get_weight` of a booked (complete) leg."""
    if leg.cost is not None:
        per, total, ccy = leg.cost
        if total is not None:
            units = abs(leg.number)
            cost_total = BC.add(total, BC.multiply(per, units)) if isinstance(per, Decimal) else total
            per = BC.divide(cost_total, units)
        return ccy, BC.multiply(per, leg.number)
    if leg.price is not None:
        return leg.price[1], BC.multiply(leg.price[0], leg.number)
    return leg.currency, leg.number


def weight_currency(leg: Leg):
    if leg.cost is not None:
        return leg.cost[2]
    if leg.price is not None:
        return leg.price[1]
    return leg.currency


class Gen:
    def __init__(self, seed: int, size: int, mix: str, error: str | None):
        self.rng = random.Random(seed)
        self.seed, self.size, self.mix_spec, self.error = seed, size, mix, error
        self.weights = parse_mix(mix)
        self.python_safe = self.weights["inexact"] == 0
        r = self.rng
        methods = ["STRICT", "FIFO", "LIFO", "HIFO"]
        if self.weights["average"] > 0 and r.random() < 0.15:
            methods = ["AVERAGE"]
        elif self.weights["none"] > 0 and r.random() < 0.1:
            methods = ["NONE"]
        self.global_method = r.choice(methods)
        self.plugins = [p for p in PLUGINS if r.random() < 0.35]
        if error == "unopened" and "auto_accounts" in self.plugins:
            self.plugins.remove("auto_accounts")
        self.render_commas = r.random() < 0.2
        self.glob_include = r.random() < 0.3
        # Exact averages, so beancount can check every AVERAGE sale (see the
        # module docstring): always where the mix is meant for beancount.
        self.exact_average = self.weights["inexact"] == 0 or r.random() < 0.9
        self.bal: dict[tuple[str, str], Decimal] = {}
        self.unknown: set[tuple[str, str]] = set()
        self.sod: dict[tuple[str, str], Decimal] = {}
        self.sod_unknown: set[tuple[str, str]] = set()
        self.lots: dict[tuple[str, str], list[Lot]] = {}
        self.price = {t: Decimal(r.randint(2000, 30000)) / 100 for t in TICKERS + EURO_TICKERS}
        self.price["TOK"] = Decimal(r.randint(100, 9000)) + Decimal(r.randint(0, 10**8)) / 10**8
        self.fx = {"EUR": Decimal("1.0850"), "GBP": Decimal("1.2700")}
        self.day = START
        self.out: dict[int, list[str]] = {}
        self.pending_pads: dict[str, tuple[date, Decimal, str]] = {}
        self.pad_dates: set[date] = set()
        self.closed: set[str] = set()
        self.closing_block: dict[tuple[str, str], date] = {}
        self.serial = 0
        self.labels = 0
        self.stats: dict[str, int] = {}
        self.window_dates: list[str] = []
        self.p_same = max(0.15, 1 - SPAN_DAYS / max(size, 1))
        self.in_push = False
        self.asserted: set[tuple[date, str, str]] = set()
        self.priced: set[str] = set()
        # The `tolerance` preset (see "beancount's booking model" above).
        # Every draw it makes comes after all of the above, and only when
        # it is on, so no other mix's output moves.
        self.tol_accounts = any(self.weights[s] > 0 for s in TOL_SHAPES)
        self.modeled = self.tol_accounts or self.weights["options"] > 0
        self.injecting = False
        self.option_lines: list[str] = []
        self.tol_default: dict[str, Decimal] = {}
        self.multiplier = Decimal("0.5")
        self.use_cost = False
        # Each `TOL_DIVS` account's EUR held without cost, and the ones that
        # hold EUR lots too: a lot is bought only while the plain EUR is not
        # short (else beancount books the buy as a reduction of it), and EUR
        # is sold without cost only from an account holding no lot (B-13).
        self.tol_plain: dict[str, Decimal] = {}
        self.tol_at_cost: set[str] = set()
        # Balances holding a quotient beancount rounded to 28 digits, where
        # rledger keeps a 29th (B-4, compatibility.md section 18): no
        # `balance` is written of them, as the two tools' last digits part.
        self.inexact: set[tuple[str, str]] = set()
        if self.weights["options"] > 0 and r.random() < self.weights["options"]:
            self.draw_options()

    def draw_options(self) -> None:
        """`inferred_tolerance_default` (none, `*`, per currency, or both),
        `tolerance_multiplier` and `infer_tolerance_from_cost`, each
        sometimes left at beancount's default."""
        r = self.rng
        kind = r.choice(("none", "star", "currency", "mixed"))
        if kind in ("star", "mixed"):
            self.tol_default["*"] = Decimal(r.choice(TOL_DEFAULTS))
        if kind in ("currency", "mixed"):
            for c in sorted(r.sample(TOL_DEFAULT_CURRENCIES, r.randint(1, 2))):
                self.tol_default[c] = Decimal(r.choice(TOL_DEFAULTS))
        for c, t in self.tol_default.items():
            self.option_lines.append(f'option "inferred_tolerance_default" "{c}:{fmt(t)}"')
        if r.random() < 0.75:
            self.multiplier = Decimal(r.choice(MULTIPLIERS))
            self.option_lines.append(f'option "tolerance_multiplier" "{fmt(self.multiplier)}"')
        flag = r.choice((None, "TRUE", "FALSE"))
        if flag:
            self.use_cost = flag == "TRUE"
            self.option_lines.append(f'option "infer_tolerance_from_cost" "{flag}"')

    # ------------------------------------------- beancount's booking model
    @property
    def bc_opts(self):
        return self.tol_default, self.multiplier, self.use_cost

    def held(self, account: str) -> list[str]:
        """The currencies `account` holds now (what beancount resolves a
        posting's missing units currency from)."""
        if any(a == account for a, _ in self.unknown):
            raise Skip
        return [c for (a, c), v in self.bal.items() if a == account and v != 0]

    def bc_book(self, postings: list[str]) -> list[Leg] | None:
        """The transaction as beancount books it: every leg complete, with
        `automatic` on the ones booking filled in. Skip when beancount would
        refuse or reject it. None for a transaction that reduces a lot named
        by `{}`, a date or a label: the generator writes those balanced
        exactly, and leaves only an auto-posting to fill, whose rounding stays
        within the tolerance the check uses (which the booked lots' costs can
        only widen)."""
        legs = [parse_leg(p) for p in postings]
        if any(l.cost is not None and l.cost[1] is None and l.cost[0] is MISSING for l in legs):
            return None
        written = bc_tolerances(legs, self.bc_opts)
        # Categorize: a missing units currency is the one the account holds;
        # a missing price currency the one group the other postings make.
        for leg in legs:
            if not leg.auto and leg.currency is MISSING:
                held = self.held(leg.account)
                if len(held) != 1:
                    raise Skip
                leg.currency = held[0]
        for leg in legs:
            if leg.price is not None and leg.price[1] is MISSING:
                groups = {weight_currency(o) for o in legs if o is not leg and not o.auto}
                if len(groups) != 1:
                    raise Skip
                leg.price = (leg.price[0], groups.pop())
        groups: dict = {}
        for leg in legs:
            if not leg.auto:
                groups.setdefault(weight_currency(leg), []).append(leg)
        autos = [l for l in legs if l.auto]
        if len(autos) > 1:
            raise Skip
        booked: list[Leg] = []
        inexact: list[tuple[str, str]] = []
        for ccy, group in groups.items():
            missing = [l for l in group if not isinstance(l.number, Decimal)
                       or (l.price is not None and not isinstance(l.price[0], Decimal))]
            if len(missing) > 1 or (missing and autos):
                raise Skip  # "Too many missing numbers"
            others = [l for l in group if l not in missing]
            residual = None
            for o in others:
                _, w = bc_weight(o)
                residual = w if residual is None else BC.add(residual, w)
            weight = BC.minus(residual) if residual is not None else Decimal(0)
            booked += others
            if not missing:
                if autos and weight != 0:
                    num = bc_quantize(written, ccy, weight)
                    booked.append(Leg(autos[0].account, num, ccy, automatic=True, exact=weight))
                continue
            target = missing[0]
            if weight == 0:
                raise Skip
            if not isinstance(target.number, Decimal):
                if target.cost is not None:
                    per, total, _ = target.cost
                    if per == 0:
                        raise Skip  # "Cannot infer per-unit cost only from total" (B-7)
                    num, den = BC.subtract(weight, total or Decimal(0)), per
                elif target.price is not None:
                    num, den = weight, target.price[0]
                else:
                    num, den = weight, Decimal(1)
                units = BC.divide(num, den)
                target.exact = units
                target.number = bc_quantize(written, target.currency, units)
                with localcontext(EXACT):
                    if target.number == units and units != num / den:
                        # Left at 28 digits, not rounded to a grid.
                        inexact.append((target.account, target.currency))
            else:
                price = BC.divide(weight, target.number)
                if price < 0:
                    self.count("avoid_b9")
                    raise Skip  # B-9: beancount books the magnitude, then fails
                target.price = (price, target.price[1])
            target.automatic = True
            booked.append(target)
        # A booked lot carries a per-unit Cost (`convert_costspec_to_cost`).
        for leg in booked:
            if leg.cost is not None and leg.cost[1] is not None:
                ccy, w = bc_weight(leg)
                leg.cost = (BC.divide(w, leg.number), None, ccy)
        # `validation.validate_check_transaction_balances`.
        residuals: dict = {}
        for leg in booked:
            ccy, w = bc_weight(leg)
            residuals[ccy] = BC.add(residuals[ccy], w) if ccy in residuals else w
        tol, default = bc_tolerances(booked, self.bc_opts)
        for ccy, res in residuals.items():
            if abs(res) > tol.get(ccy, default):
                rounded = any(l.automatic and l.exact is not None and l.exact != l.number
                              for l in booked)
                self.count("avoid_b20" if rounded else "avoid_b4")
                raise Skip
        self.inexact.update(inexact)
        return booked

    def bc_effects(self, postings: list[str], effects):
        """`effects` as beancount books `postings` (each filled-in number as
        it is rounded), or Skip. With `effects` None, the booked legs'."""
        booked = self.bc_book(postings)
        if booked is None:
            legs = [parse_leg(p) for p in postings]
            written = bc_tolerances(legs, self.bc_opts)
            autos = {l.account for l in legs if l.auto}
            return [(a, c, bc_quantize(written, c, x) if a in autos and x is not None else x)
                    for a, c, x in effects]
        if effects is None:
            return [(l.account, l.currency, l.number) for l in booked]
        # The generator's exact effects, moved by each auto-posting's rounding.
        out = list(effects)
        for leg in booked:
            if leg.exact is None or leg.exact == leg.number:
                continue
            for i, (a, c, x) in enumerate(out):
                if a == leg.account and c == leg.currency and x is not None:
                    with localcontext(EXACT):
                        out[i] = (a, c, x + leg.number - leg.exact)
                    break
        return out

    # ------------------------------------------------------------ plumbing
    def method_of(self, account: str) -> str:
        if account == CRYPTO:
            return "FIFO"
        return METHOD_ACCOUNTS.get(account, self.global_method)

    def emit(self, block: str) -> None:
        self.out.setdefault(self.day.year, []).append(block)

    def money(self, lo: int, hi: int, places: int = 2) -> Decimal:
        return Decimal(self.rng.randint(lo * 10**places, hi * 10**places)).scaleb(-places)

    def apply(self, effects) -> None:
        """Book (account, currency, amount|None) effects, refusing (Skip) any
        that would take a running total past 28 significant digits."""
        new = {}
        for acct, ccy, amount in effects:
            key = (acct, ccy)
            if amount is None:
                continue
            with localcontext(EXACT):
                val = new.get(key, self.bal.get(key, Decimal(0))) + amount
            if digits(val) > MAX_DIGITS or digits(amount) > MAX_DIGITS:
                raise Skip
            new[key] = val
        self.bal.update(new)
        for acct, ccy, amount in effects:
            if amount is None:
                self.unknown.add((acct, ccy))

    @staticmethod
    def interpolated(postings: list[str], effects):
        """`effects` with each elided posting's amount as booking fills it.

        Booking rounds a filled-in number to the transaction's tolerance for
        its currency: the coarsest exponent among the postings whose UNITS
        are in that currency (costs and prices do not count). With no such
        posting it is left exact."""
        elided, coarsest = set(), {}
        for p in postings:
            parts = p.split("\n")[0].split()
            if len(parts) == 1:
                elided.add(parts[0])
            elif len(parts) >= 3:
                n = Decimal(parts[1])
                exp = n.as_tuple().exponent
                coarsest[parts[2]] = max(coarsest.get(parts[2], exp), exp)
        out = []
        for acct, ccy, amount in effects:
            if acct in elided and amount is not None and ccy in coarsest:
                with localcontext(EXACT):
                    amount = amount.quantize(Decimal(1).scaleb(coarsest[ccy]))
            out.append((acct, ccy, amount))
        return out

    def decorate(self) -> tuple[str, list[str]]:
        """Tags and links for a header, metadata lines for a transaction."""
        r = self.rng
        head, meta = "", []
        if r.random() < 0.15:
            head += " #" + r.choice(("trip", "tax-2021", "work", "q1"))
        if r.random() < 0.08:
            head += f" ^inv-{r.randint(1, 40)}"
        if r.random() < 0.15:
            key, val = r.choice((
                ("note", '"a note"'), ("count", str(r.randint(-5, 500))),
                ("ratio", "12.50"), ("when", str(START + timedelta(days=r.randint(0, 900)))),
                ("ok", r.choice(("TRUE", "FALSE"))), ("acct", "Assets:Bank:Checking"),
                ("cur", "EUR"), ("amt", "10.00 USD"), ("tag", "#meta-tag"),
            ))
            meta.append(f"  {key}: {val}")
        return head, meta

    def txn(self, narration: str, postings: list[str], effects, payee=None,
            flag=None, extra_meta=(), decorate=True, note: str | None = None) -> None:
        if self.modeled and not self.injecting:
            self.apply(self.bc_effects(postings, effects))
        else:
            self.apply(self.interpolated(postings, effects))
        self.serial += 1
        r = self.rng
        flag = flag or ("!" if r.random() < 0.05 else "*")
        head = f"{self.day} {flag}"
        if payee is not None:
            head += ' "' + payee.replace('"', '\\"') + '"'
        head += f' "{narration} #{self.serial}"'
        tags, meta = self.decorate() if decorate else ("", [])
        lines = ([note] if note else []) + [head + tags, *meta, *extra_meta]
        for p in postings:
            lines.append("  " + p)
            if decorate and r.random() < 0.04:
                lines.append(f'    pm: "{r.randint(1, 99)}"')
        self.emit("\n".join(lines) + "\n")

    def advance(self) -> None:
        if self.in_push or (self.rng.random() < self.p_same and self.serial):
            return
        self.day += timedelta(days=self.rng.randint(1, 3))
        for acct in sorted(self.pending_pads):
            due, target, ccy = self.pending_pads[acct]
            if due > self.day:
                continue
            del self.pending_pads[acct]
            key = (acct, ccy)
            # A pad fills only a gap wider than the balance's tolerance
            # (beancount: twice tolerance_multiplier, one unit of the
            # target's last place at the default 0.5); a narrower gap leaves
            # the pad unused, which both tools reject (seed 374 of the
            # booking mix: a 0.01 USD gap). The target is free until the
            # balance is written, so move it a whole unit further from the
            # balance.
            with localcontext(EXACT):
                diff = target - self.bal.get(key, Decimal(0))
                unit = Decimal(1).scaleb(target.as_tuple().exponent)
                if abs(diff) <= unit * 2 * self.multiplier:
                    step = 1 if diff > 0 or (diff == 0 and acct.startswith("Assets")) else -1
                    target += step
                    self.count("pad_balance_moved")
            self.bal[key] = target
            self.unknown.add(("Equity:Opening-Balances", ccy))
            self.asserted.add((self.day, acct, ccy))
            self.emit(f"{self.day} balance {acct}  {fmt(target)} {ccy}\n")
            self.count("pad_balance")
        self.sod = dict(self.bal)
        self.sod_unknown = set(self.unknown)

    def count(self, name: str) -> None:
        self.stats[name] = self.stats.get(name, 0) + 1

    # ------------------------------------------------------- cash shapes
    def expense_account(self) -> str:
        r = self.rng
        if r.random() < 0.15:
            return r.choice(AUTO_EXPENSES)
        return r.choice(EXPENSES)

    def two_legs(self, narration, a, b, amount, ccy, payee=None, elide=0.3):
        """`a` gets `amount`, `b` the opposite; one leg elided sometimes."""
        r = self.rng
        pa, pb = f"{a}  {fmt(amount)} {ccy}", f"{b}  {fmt(-amount)} {ccy}"
        if r.random() < elide:
            if r.random() < 0.5:
                pa = a
            else:
                pb = b
        posts = [pa, pb] if r.random() < 0.7 else [pb, pa]
        self.txn(narration, posts, [(a, ccy, amount), (b, ccy, -amount)], payee)

    def shape_salary(self):
        self.two_legs("Salary", CASH["USD"], "Income:Salary", self.money(1500, 6000),
                      "USD", "Employer")

    def shape_dividend(self):
        ccy = self.rng.choice(("USD", "USD", "EUR"))
        self.two_legs("Dividend", CASH[ccy], "Income:Dividends", self.money(1, 300), ccy)

    def shape_expense(self):
        r = self.rng
        src = r.choice((CASH["USD"], CASH["USD"], "Liabilities:CreditCard"))
        self.two_legs("Purchase", self.expense_account(), src, self.money(1, 400), "USD",
                      r.choice(PAYEES) if r.random() < 0.6 else None)

    def shape_euro_expense(self):
        ccy = self.rng.choice(("EUR", "GBP"))
        self.two_legs("Abroad", "Expenses:Travel", CASH[ccy], self.money(5, 300), ccy)

    def shape_split(self):
        r = self.rng
        n = r.randint(2, 4)
        parts = [(self.expense_account(), self.money(1, 120)) for _ in range(n)]
        total = sum(a for _, a in parts)
        src = r.choice((CASH["USD"], "Liabilities:CreditCard"))
        posts = [f"{acct}  {fmt(a)} USD" for acct, a in parts] + [f"{src}  {fmt(-total)} USD"]
        if r.random() < 0.6:
            i = r.randrange(len(posts))
            posts[i] = posts[i].split("  ")[0]
        effects = [(acct, "USD", a) for acct, a in parts] + [(src, "USD", -total)]
        self.txn("Split", posts, effects, r.choice(PAYEES))

    def shape_tolerance(self):
        """A residual inside the inferred tolerance (0.005 from a 2-place leg)."""
        r = self.rng
        a = self.money(1, 200)
        off = Decimal(r.choice((1, 2, 3, -1, -2, -3))) / 1000
        if self.modeled:
            # Under a drawn tolerance_multiplier the room is 0.01 x it; a
            # finer residual keeps the shape alive below 0.5 (the model
            # skips one past the room).
            off = off.scaleb(-r.choice((0, 0, 1, 2)))
        exp = self.expense_account()
        self.txn("Rounded", [f"{exp}  {fmt(a + off)} USD", f"{CASH['USD']}  {fmt(-a)} USD"],
                 [(exp, "USD", a + off), (CASH["USD"], "USD", -a)])

    def shape_fx(self):
        r = self.rng
        ccy = r.choice(("EUR", "GBP"))
        self.fx[ccy] = max(Decimal("0.5"), self.fx[ccy] + Decimal(r.randint(-60, 60)) / 10000)
        rate = self.fx[ccy]
        amt = self.money(10, 2000)
        usd = amt * rate
        sign = 1 if r.random() < 0.7 else -1
        foreign = f"{CASH[ccy]}  {fmt(sign * amt)} {ccy} @ {fmt(rate)} USD"
        home = f"{CASH['USD']}  {fmt(-sign * usd)} USD"
        if r.random() < 0.3:
            home = CASH["USD"]
        self.txn(f"Buy {ccy}", [foreign, home],
                 [(CASH[ccy], ccy, sign * amt), (CASH["USD"], "USD", -sign * usd)])

    def shape_fx_total(self):
        """`@@` over a quantity whose per-unit price terminates."""
        r = self.rng
        ccy = r.choice(("EUR", "GBP"))
        amt = Decimal(r.choice((100, 125, 200, 250, 400, 500, 800, 1000, 1250, 1600, 2000)))
        amt = amt.quantize(Decimal("0.01"))
        total = q(amt * self.fx[ccy], 2)
        self.txn(f"Buy {ccy} total", [f"{CASH[ccy]}  {fmt(amt)} {ccy} @@ {fmt(total)} USD",
                                      f"{CASH['USD']}  {fmt(-total)} USD"],
                 [(CASH[ccy], ccy, amt), (CASH["USD"], "USD", -total)])

    def shape_multicurrency(self):
        r = self.rng
        a, b = self.money(5, 200), self.money(5, 200)
        posts = [f"{CASH['USD']}  {fmt(-a)} USD", f"{CASH['EUR']}  {fmt(-b)} EUR"]
        if r.random() < 0.5:
            posts.append("Expenses:Travel")
        else:
            posts += [f"Expenses:Travel  {fmt(b)} EUR", f"Expenses:Travel  {fmt(a)} USD"]
        r.shuffle(posts)
        self.txn("Two currencies", posts,
                 [(CASH["USD"], "USD", -a), (CASH["EUR"], "EUR", -b),
                  ("Expenses:Travel", "USD", a), ("Expenses:Travel", "EUR", b)])

    def shape_highprec(self):
        """HPX amounts with 18 to 25 decimal places, totals kept <= 28 digits."""
        r = self.rng
        places = r.randint(18, 25)
        amt = Decimal(r.randint(1, 9 * 10**places)).scaleb(-places)
        src, dst = r.sample(("Assets:Wallet", "Assets:Wallet2", "Equity:HP"), 2)
        if r.random() < 0.5:
            self.two_legs("Tokens", dst, src, amt, "HPX", elide=0.4)
            return
        # Three legs, the third a short-decimal amount.
        third = Decimal(r.randint(1, 9 * 10**4)).scaleb(-4)
        other = [x for x in ("Assets:Wallet", "Assets:Wallet2", "Equity:HP") if x not in (src, dst)][0]
        with localcontext(EXACT):
            back = -(amt + third)
        posts = [f"{dst}  {fmt(amt)} HPX", f"{other}  {fmt(third)} HPX", f"{src}  {fmt(back)} HPX"]
        if r.random() < 0.4:
            posts[2] = src
        self.txn("Tokens three ways", posts,
                 [(dst, "HPX", amt), (other, "HPX", third), (src, "HPX", back)])

    def shape_price(self):
        if self.day in self.pad_dates:
            raise Skip
        r = self.rng
        if r.random() < 0.3:
            t, cur = r.choice(("EUR", "GBP")), "USD"
            value = self.fx[t]
        else:
            t = r.choice(TICKERS + EURO_TICKERS)
            value = self.walk(t)
            cur = "EUR" if t in EURO_TICKERS else "USD"
        line = f"{self.day} price {t}  {fmt(value)} {cur}\n"
        if line in self.priced:  # an identical entry: a noduplicates error
            raise Skip
        self.priced.add(line)
        self.emit(line)

    def shape_note(self):
        if self.day in self.pad_dates:
            raise Skip
        r = self.rng
        if r.random() < 0.5:
            self.serial += 1
            self.emit(f'{self.day} note {CASH["USD"]} "Called the bank #{self.serial}"\n')
        else:
            self.serial += 1
            place = r.choice(("Paris", "Oslo", "Lima"))
            self.emit(f'{self.day} event "location" "{place} #{self.serial}"\n')

    def shape_push(self):
        r = self.rng
        tag = r.choice(("holiday", "project-x"))
        meta = r.random() < 0.5
        self.emit(f"pushtag #{tag}\n" + ("pushmeta source: \"push\"\n" if meta else ""))
        self.in_push = True
        try:
            for _ in range(r.randint(1, 3)):
                try:
                    r.choice((self.shape_expense, self.shape_salary, self.shape_split))()
                except Skip:
                    # A shape that cannot apply in the current state (no
                    # account or lot to use) is skipped on purpose; the
                    # pushed block simply gets fewer entries.
                    pass
        finally:
            self.in_push = False
        self.emit(("popmeta source:\n" if meta else "") + f"poptag #{tag}\n")

    def shape_pad(self):
        r = self.rng
        choices = [(a, c) for a, c in (("Assets:Bank:Savings", "USD"), (CASH["GBP"], "GBP"),
                                         ("Liabilities:CreditCard", "USD"))
                   if a not in self.pending_pads and (a, c) not in self.unknown]
        if not choices:
            raise Skip
        acct, ccy = r.choice(choices)
        target = self.money(-500, 5000) if acct.startswith("Assets") else self.money(-3000, 0)
        self.emit(f"{self.day} pad {acct} Equity:Opening-Balances\n")
        self.pad_dates.add(self.day)
        self.pending_pads[acct] = (self.day + timedelta(days=r.randint(1, 20)), target, ccy)

    def shape_balance(self):
        r = self.rng
        keys = sorted(k for k, v in self.sod.items()
                      if k not in self.sod_unknown and k[0] not in self.pending_pads
                      and (self.day, *k) not in self.asserted and k not in self.inexact
                      and k[0] not in self.closed and not k[0].startswith(("Equity", "Income")))
        if not keys:
            raise Skip
        acct, ccy = r.choice(keys)
        actual = self.sod[(acct, ccy)]
        self.asserted.add((self.day, acct, ccy))
        places = max(0, -actual.as_tuple().exponent)
        if places <= 2 and r.random() < 0.4:
            tol = Decimal(r.choice(("0.01", "0.02", "0.05")))
            delta = Decimal(r.randint(-int(tol * 100) + 1, int(tol * 100) - 1)) / 200
            self.emit(f"{self.day} balance {acct}  {fmt(actual + delta)} ~ {fmt(tol)} {ccy}\n")
            self.count("balance_tolerance")
        else:
            self.emit(f"{self.day} balance {acct}  {fmt(actual)} {ccy}\n")

    # -------------------------------------------------------- lot shapes
    def walk(self, t: str) -> Decimal:
        r = self.rng
        places = r.choice((2, 2, 2, 3, 4))
        step = Decimal(r.randint(-400, 400)).scaleb(-places)
        self.price[t] = max(Decimal("1.00"), self.price[t] + step)
        return self.price[t]

    def holding(self, acct: str, t: str) -> list[Lot]:
        return self.lots.setdefault((acct, t), [])

    def order(self, method: str, lots: list[Lot]) -> list[int]:
        """Indices in the order `method` consumes them: beancount's stable
        sorts over the inventory's insertion order."""
        idx = list(range(len(lots)))
        if method == "LIFO":
            return sorted(idx, key=lambda i: lots[i].date, reverse=True)
        if method == "HIFO":
            return sorted(idx, key=lambda i: lots[i].cost, reverse=True)
        return sorted(idx, key=lambda i: lots[i].date)  # FIFO, and the default walk

    def tied(self, method: str, lots: list[Lot]) -> bool:
        if method in ("LIFO", "FIFO"):
            keys = [l.date for l in lots]
        elif method == "HIFO":
            keys = [l.cost for l in lots]
        else:
            return True
        return len(set(keys)) != len(keys)

    def add_lot(self, acct: str, t: str, lot: Lot) -> None:
        held = self.holding(acct, t)
        for other in held:
            if (other.cost, other.ccy, other.date, other.label) == (lot.cost, lot.ccy, lot.date, lot.label) \
                    and other.exact and lot.exact:
                other.units += lot.units
                return
        held.append(lot)

    def spec(self, lot: Lot, held: list[Lot], strict: bool) -> str | None:
        """A cost spec naming exactly `lot` among `held`, or None."""
        r = self.rng
        if not lot.exact:
            return None
        forms = []
        def unique(pred):
            return sum(1 for o in held if pred(o)) == 1
        if unique(lambda o: o.cost == lot.cost and o.ccy == lot.ccy):
            forms.append(f"{{{fmt(lot.cost)} {lot.ccy}}}")
        if unique(lambda o: o.date == lot.date):
            forms.append(f"{{{lot.date}}}")
        if lot.label and unique(lambda o: o.label == lot.label):
            forms.append(f'{{"{lot.label}"}}')
        # A spec without a label matches a lot with any label.
        if unique(lambda o: (o.cost, o.ccy, o.date) == (lot.cost, lot.ccy, lot.date)
                  and (lot.label is None or o.label == lot.label)):
            full = f"{fmt(lot.cost)} {lot.ccy}, {lot.date}"
            if lot.label:
                full += f', "{lot.label}"'
            forms.append("{" + full + "}")
        if not strict:
            # NONE books no reduction: a negative posting reduces only the
            # position with its exact key (cost, date, no label).
            return None if lot.label else f"{{{fmt(lot.cost)} {lot.ccy}, {lot.date}}}"
        return r.choice(forms) if forms else None

    def brokers(self) -> list[str]:
        out = ["Assets:Broker:Fifo", "Assets:Broker:Lifo", "Assets:Broker:Hifo",
               "Assets:Broker:Strict", DEFAULT_BROKER, EURO_BROKER]
        if self.global_method == "AVERAGE" and self.weights["average"] == 0:
            out.remove(DEFAULT_BROKER)
        return out

    def buy(self, acct: str, t: str | None = None, form: str | None = None,
            qty: Decimal | None = None, cost: Decimal | None = None, same_lot=False,
            narration="Buy") -> None:
        r = self.rng
        ccy = "EUR" if acct == EURO_BROKER else "USD"
        if t is None:
            t = r.choice(EURO_TICKERS if ccy == "EUR" else TICKERS)
        if self.closing_block.get((acct, t)) == self.day:
            raise Skip
        method = self.method_of(acct)
        if qty is None:
            qty = Decimal(r.randint(1, 60))
            if r.random() < 0.15:
                qty += Decimal(r.randint(1, 999)) / 1000
        if cost is None:
            cost = self.walk(t)
        if method == "AVERAGE" and self.exact_average:
            qty = self.average_qty(self.holding(acct, t), qty, cost)
        form = form or r.choice(("unit", "unit", "unit", "total", "compound"))
        if method in ("AVERAGE",) and form == "compound":
            form = "unit"
        lot_date, label = self.day, None
        extra = ""
        if not same_lot and method not in ("NONE", "AVERAGE"):
            if r.random() < 0.2:
                self.labels += 1
                label = f"lot{self.labels}"
            if r.random() < 0.08:
                lot_date = self.day - timedelta(days=r.randint(1, 30))
                extra += f", {lot_date}"
            if label:
                extra += f', "{label}"'
        if form == "unit":
            text = f"{{{fmt(cost)} {ccy}{extra}}}"
        elif form == "total":
            text = f"{{{{{fmt(qty * cost)} {ccy}{extra}}}}}"
        else:
            # {per # total}: the total part divides by qty exactly.
            fee_each = Decimal(r.randint(1, 50)) / 100
            per = cost - fee_each
            if per <= 0:
                per, fee_each = cost, Decimal(0)
            text = f"{{{fmt(per)} # {fmt(qty * fee_each)} {ccy}{extra}}}"
            cost = per + fee_each
        price = ""
        if r.random() < 0.25 and "sellgains" not in self.plugins:
            price = f" @ {fmt(self.price[t])} {ccy}"
        basis = qty * cost
        cash = CASH[ccy]
        posts = [f"{acct}  {fmt(qty)} {t} {text}{price}"]
        effects = [(acct, t, qty)]
        fee = Decimal(0)
        if r.random() < 0.2:
            fee = self.money(1, 9)
            posts.append(f"Expenses:Fees  {fmt(fee)} {ccy}")
            effects.append(("Expenses:Fees", ccy, fee))
        posts.append(cash if r.random() < 0.4 else f"{cash}  {fmt(-(basis + fee))} {ccy}")
        effects.append((cash, ccy, -(basis + fee)))
        self.txn(f"{narration} {t}", posts, effects)
        self.add_lot(acct, t, Lot(qty, cost, ccy, lot_date, label))

    def shape_buy(self):
        self.buy(self.rng.choice(self.brokers()))

    @staticmethod
    def pool(held: list[Lot]) -> tuple[Decimal, Decimal]:
        """(units, total cost) of an AVERAGE pool, exact."""
        with localcontext(EXACT):
            return (sum((l.units for l in held), Decimal(0)),
                    sum((l.units * l.cost for l in held), Decimal(0)))

    def average_qty(self, held: list[Lot], qty: Decimal, cost: Decimal) -> Decimal:
        """A quantity to buy at `cost` into the AVERAGE pool `held` that
        keeps the pool's average exact: the new pool's units are a 2^a 5^b
        integer over 10^s, so its total divides by them, in at most
        `MAX_AVERAGE_DIGITS` digits. Prefers whole units. Skip if none is
        within 60 units."""
        units, total = self.pool(held)
        if units == 0:
            return qty
        r = self.rng
        for s in range(4):
            scale = 10**s
            lo, hi = units * scale, (units + 60) * scale
            cands = [k for k in SMOOTH if lo < k <= hi]
            if not cands or (s < 3 and r.random() < 0.25):
                continue
            r.shuffle(cands)
            for k in cands:
                with localcontext(EXACT):
                    new_units = Decimal(k) / scale
                    u = new_units - units
                    new_total = total + u * cost
                    avg = new_total / new_units
                    exact = avg * new_units == new_total
                if (exact and digits(avg) <= MAX_AVERAGE_DIGITS and digits(u) <= 6
                        and digits(new_total) <= MAX_DIGITS):
                    self.count("average_qty_steered")
                    return u
        raise Skip

    def shape_dup_lot(self):
        """Two buys of one lot identity on one day: one inventory position (#2118)."""
        r = self.rng
        acct = r.choice(["Assets:Broker:Fifo", "Assets:Broker:Lifo", "Assets:Broker:Hifo",
                         "Assets:Broker:None"])
        t = r.choice(TICKERS)
        cost = self.walk(t)
        self.buy(acct, t, form="unit", cost=cost, same_lot=True)
        self.in_push, was = True, self.in_push
        try:
            self.buy(acct, t, form="unit", cost=cost, same_lot=True, narration="Buy more")
        finally:
            self.in_push = was
        self.count("dup_lot_pair")

    def shape_opening_lot(self):
        """A lot brought in against equity: the contra leg holds the lot short."""
        r = self.rng
        acct = r.choice(["Assets:Broker:Fifo", "Assets:Broker:Hifo", "Assets:Broker:Strict"])
        t = r.choice(TICKERS)
        if self.closing_block.get((acct, t)) == self.day:
            raise Skip
        qty = Decimal(r.randint(1, 40))
        cost = self.walk(t)
        lot_date = self.day - timedelta(days=r.randint(0, 400))
        spec = f"{{{fmt(cost)} USD, {lot_date}}}"
        self.txn(f"Opening {t}", [f"{acct}  {fmt(qty)} {t} {spec}",
                                  f"Equity:Opening-Balances  {fmt(-qty)} {t} {spec}"],
                 [(acct, t, qty), ("Equity:Opening-Balances", t, -qty)])
        self.add_lot(acct, t, Lot(qty, cost, "USD", lot_date, None))
        self.unknown.add(("Equity:Opening-Balances", t))

    def pick_qty(self, kind: str, first: Decimal, total: Decimal) -> Decimal:
        r = self.rng
        if kind == "exhaust":
            return total
        if kind == "partial":
            hi, lo = first, Decimal(0)
        else:
            hi, lo = total, first
        if hi == hi.to_integral_value() and lo == lo.to_integral_value() and hi - lo >= 2:
            return Decimal(r.randint(int(lo) + 1, int(hi) - 1))
        val = q(lo + (hi - lo) * Decimal(r.randint(1, 999)) / 1000, 3)
        if not lo < val < hi:
            raise Skip
        return val

    def sell(self, acct: str, kind: str | None = None, error_overdraw=False) -> None:
        r = self.rng
        method = self.method_of(acct)
        ccy = "EUR" if acct == EURO_BROKER else ("USD")
        held_t = [t for t in (TICKERS + EURO_TICKERS + ("TOK",))
                  if sum((l.units for l in self.lots.get((acct, t), [])), Decimal(0)) > 0]
        if not held_t:
            raise Skip
        t = r.choice(held_t)
        held = self.lots[(acct, t)]
        note = None
        if method == "AVERAGE" and self.exact_average:
            # The pool as one lot at its average, dated today: what the sale
            # reduces in rledger, and what beancount holds after the buy-back
            # this note asks for (none needed when that is already so).
            units, total = self.pool(held)
            with localcontext(EXACT):
                avg = total / units
                exact = avg * units == total
            assert exact, f"inexact AVERAGE pool {acct} {t}: {total} / {units}"
            if digits(total) > MAX_DIGITS:
                # beancount weighs the buy-back at 28 digits.
                raise Skip
            if not (len(held) == 1 and held[0].date == self.day):
                note = f"{POOL_NOTE} {acct} {t} {fmt(units)} {fmt(total)} {ccy}"
            held = [Lot(units, avg, ccy, self.day, None)]
        walk = "FIFO" if method in ("STRICT", "NONE", "AVERAGE") else method
        order = self.order(walk, held)
        total = sum((l.units for l in held), Decimal(0))
        first = held[order[0]].units
        kinds = ["exhaust", "partial", "partial"] + (["multi", "multi"] if len(held) > 1 else [])
        kind = kind or r.choice(kinds)
        qty = self.pick_qty(kind, first, total)
        if error_overdraw:
            qty = total + Decimal(r.randint(1, 5))
        consumed, left = [], qty
        for i in order:
            if left <= 0:
                break
            take = min(left, held[i].units)
            consumed.append((i, take))
            left -= take
        price = self.walk(t) if t != "TOK" else self.price[t]
        cash_acct = "Assets:Bank:Crypto" if t == "TOK" else CASH[ccy]
        gains = "Income:CryptoGains" if t == "TOK" else "Income:Gains"
        with_price = r.random() < 0.7 or "sellgains" in self.plugins
        posts, effects = [], [(acct, t, -qty)]
        one = method in ("FIFO", "LIFO", "HIFO", "AVERAGE") or (
            method == "STRICT" and ((kind == "exhaust" and len(held) > 1 and r.random() < 0.3)
                                    or (len(held) == 1 and r.random() < 0.5)))
        if error_overdraw:
            one = True
        if one:
            ann = ""
            if with_price:
                ann = (f" @@ {fmt(qty * price)} {ccy}" if r.random() < 0.2
                       else f" @ {fmt(price)} {ccy}")
            posts.append(f"{acct}  {fmt(-qty)} {t} {{}}{ann}")
            # A closing sale of several lots books one posting per lot, and
            # check_closing then writes one balance per posting: identical
            # entries, which noduplicates reports in both tools.
            if (kind == "exhaust" and "check_closing" in self.plugins and r.random() < 0.6
                    and (len(held) == 1 or "noduplicates" not in self.plugins)):
                posts[-1] += "\n    closing: TRUE"
                self.closing_block[(acct, t)] = self.day
                self.asserted.add((self.day + timedelta(days=1), acct, t))
                self.count("closing")
        else:
            for i, take in consumed:
                spec = self.spec(held[i], held, strict=method == "STRICT")
                if spec is None:
                    raise Skip
                ann = f" @ {fmt(price)} {ccy}" if with_price else ""
                posts.append(f"{acct}  {fmt(-take)} {t} {spec}{ann}")
        proceeds = qty * price
        fee = Decimal(0)
        if r.random() < 0.2 and t != "TOK":
            fee = self.money(1, 9)
            posts.append(f"Expenses:Fees  {fmt(fee)} {ccy}")
            effects.append(("Expenses:Fees", ccy, fee))
        posts.append(f"{cash_acct}  {fmt(proceeds - fee)} {ccy}")
        effects.append((cash_acct, ccy, proceeds - fee))
        known = ((method != "AVERAGE" or self.exact_average)
                 and all(held[i].exact for i, _ in consumed)
                 and not (method in ("FIFO", "LIFO", "HIFO") and self.tied(method, held)))
        if known and not error_overdraw and r.random() < 0.4:
            with localcontext(EXACT):  # an average can take 24 digits
                basis = sum((held[i].cost * take for i, take in consumed), Decimal(0))
                gain = basis - proceeds
            if gain == 0:
                raise Skip
            posts.append(f"{gains}  {fmt(gain)} {ccy}")
            effects.append((gains, ccy, gain))
        else:
            posts.append(gains)
            effects.append((gains, ccy, None))
        self.txn(f"Sell {t} ({kind})", posts, effects, note=note)
        self.window_dates.append(str(self.day))
        if note:
            self.count("average_pool_note")
        for i, take in consumed:
            held[i].units -= take
        self.lots[(acct, t)] = held = [l for l in held if l.units > 0]
        if method == "AVERAGE" and not self.exact_average:
            for l in held:
                l.exact = False
        self.count(f"sell_{method.lower()}_{kind}")

    def shape_sell(self):
        self.sell(self.rng.choice(self.brokers()))

    def shape_average(self):
        acct = "Assets:Broker:Average"
        if self.rng.random() < 0.45:
            self.sell(acct)
        else:
            self.buy(acct, form=self.rng.choice(("unit", "unit", "total")))

    def shape_none(self):
        acct = "Assets:Broker:None"
        if self.rng.random() < 0.4:
            self.sell(acct)
        else:
            self.buy(acct)

    def shape_transfer(self):
        r = self.rng
        usd = [a for a in ("Assets:Broker:Fifo", "Assets:Broker:Lifo", "Assets:Broker:Hifo",
                           "Assets:Broker:Strict", "Assets:Broker:None", DEFAULT_BROKER)
               if self.method_of(a) != "AVERAGE"]
        src, dst = r.sample(usd, 2)
        cands = [(t, l) for t in TICKERS for l in self.lots.get((src, t), []) if l.exact]
        if not cands:
            raise Skip
        t, lot = r.choice(cands)
        held = self.lots[(src, t)]
        if self.closing_block.get((dst, t)) == self.day:
            raise Skip
        if lot.label and self.method_of(dst) == "NONE":
            raise Skip
        spec = self.spec(lot, held, strict=self.method_of(src) != "NONE")
        if spec is None or (self.method_of(src) != "STRICT" and "," not in spec):
            # A partial spec would let the method choose among matches.
            if self.method_of(src) != "NONE":
                spec = self.spec(lot, held, strict=True)
                if spec is None or "," not in spec:
                    raise Skip
            else:
                raise Skip
        take = lot.units if r.random() < 0.5 or lot.units <= 1 else self.pick_qty(
            "partial", lot.units, lot.units)
        full = f"{fmt(lot.cost)} {lot.ccy}, {lot.date}" + (f', "{lot.label}"' if lot.label else "")
        self.txn(f"Move {t}", [f"{src}  {fmt(-take)} {t} {spec}",
                               f"{dst}  {fmt(take)} {t} {{{full}}}"],
                 [(src, t, -take), (dst, t, take)])
        lot.units -= take
        held[:] = [l for l in held if l.units > 0]
        self.add_lot(dst, t, Lot(take, lot.cost, lot.ccy, lot.date, lot.label))

    def shape_crypto(self):
        r = self.rng
        held = self.lots.get((CRYPTO, "TOK"), [])
        if held and r.random() < 0.4:
            self.price["TOK"] = Decimal(r.randint(10**10, 10**12)).scaleb(-10)
            self.sell(CRYPTO)
            return
        if self.closing_block.get((CRYPTO, "TOK")) == self.day:
            raise Skip
        u = Decimal(r.randint(1, 10**9)).scaleb(-8)
        c = Decimal(r.randint(10**10, 10**12)).scaleb(-10)
        cash = "Assets:Bank:Crypto"
        posts = [f"{CRYPTO}  {fmt(u)} TOK {{{fmt(c)} USD}}",
                 cash if r.random() < 0.5 else f"{cash}  {fmt(-(u * c))} USD"]
        self.txn("Buy TOK", posts, [(CRYPTO, "TOK", u), (cash, "USD", -(u * c))])
        self.add_lot(CRYPTO, "TOK", Lot(u, c, "USD", self.day, None))

    def shape_inexact(self):
        """Totals that do not divide evenly: B-1 / B-2 shapes (not in `python`)."""
        r = self.rng
        n = Decimal(r.choice((3, 6, 7, 9, 11)))
        total = self.money(10, 900)
        if r.random() < 0.5:
            ccy = r.choice(("EUR", "GBP"))
            self.txn("Uneven total", [f"{CASH[ccy]}  {fmt(n)} {ccy} @@ {fmt(total)} USD",
                                      f"{CASH['USD']}  {fmt(-total)} USD"],
                     [(CASH[ccy], ccy, n), (CASH["USD"], "USD", -total)])
            return
        t = r.choice(TICKERS)
        acct = "Assets:Broker:Fifo"
        if self.closing_block.get((acct, t)) == self.day:
            raise Skip
        self.txn(f"Uneven lot {t}", [f"{acct}  {fmt(n)} {t} {{{{{fmt(total)} USD}}}}",
                                     f"{CASH['USD']}  {fmt(-total)} USD"],
                 [(acct, t, n), (CASH["USD"], "USD", -total)])
        with localcontext(Context(prec=28)):
            cost = total / n
        self.lots.setdefault((acct, t), []).append(Lot(n, cost, "USD", self.day, None, exact=False))

    # ------------------------------------------------ elided-amount shapes
    # The `tolerance` preset's shapes: each leaves a number, a currency or
    # both for booking to find, in the forms of #3413 / #3414 / #3421. Each
    # posts to a `TOL_*` account that holds one currency, and the model
    # (`bc_book`) books it as beancount does. None reduces a lot with its
    # units elided (B-6, #2657: beancount adds a new negative lot instead).
    def tol_cash(self, lo: int, hi: int) -> Decimal:
        """A cash amount with 0, 2 or 3 places (integers give no tolerance)."""
        return self.money(lo, hi, self.rng.choice((0, 2, 2, 2, 3)))

    def tol_rate(self, ccy: str) -> Decimal:
        """A USD price of `ccy` with 4 to 6 places."""
        r = self.rng
        return self.fx[ccy] + Decimal(r.randint(-999, 999)).scaleb(-r.choice((4, 5, 6)))

    def shape_tol_number(self):
        """A number without its currency (`Assets:Tol:Euro  -12.3456`),
        beside an auto-posting (B-20's shape), a written leg, or through a
        price."""
        r = self.rng
        acct, ccy = r.choice(((TOL_EURO, "EUR"), (TOL_POUND, "GBP")))
        n = self.money(1, 400, r.choice((0, 1, 2, 2, 3, 4))) * r.choice((1, -1))
        kind = r.choice(("auto", "auto", "written", "price"))
        if kind == "price":
            rate = self.tol_rate(ccy)
            cash = CASH["USD"] if r.random() < 0.5 else f"{CASH['USD']}  {fmt(-n * rate)} USD"
            posts = [f"{acct}  {fmt(n)} @ {fmt(rate)} USD", cash]
        elif kind == "written":
            other = -n if r.random() < 0.6 else (-n).quantize(Decimal(1).scaleb(-5))
            posts = [f"{acct}  {fmt(n)}", f"Expenses:Travel  {fmt(other)} {ccy}"]
        else:
            posts = [f"{acct}  {fmt(n)}", "Expenses:Travel"]
        if r.random() < 0.3:
            posts.reverse()
        self.txn(f"No currency {kind}", posts, None)

    def shape_tol_price(self):
        """A price and no units (`Assets:Tol:Euro  @ 1.0850 USD`): the units
        currency from the account, the number from the cash (#3413)."""
        r = self.rng
        acct, ccy = r.choice(((TOL_EURO, "EUR"), (TOL_POUND, "GBP"), (TOL_STOCK, TOL_TICKER)))
        if acct == TOL_STOCK:
            rate, sign = self.walk(TOL_TICKER), 1  # bought only: no reduction
        else:
            rate, sign = self.tol_rate(ccy), r.choice((1, 1, -1))
        cash = self.tol_cash(10, 900)
        posts = [f"{acct}  @ {fmt(rate)} USD", f"{CASH['USD']}  {fmt(-sign * cash)} USD"]
        if r.random() < 0.2:
            posts.append(f"Expenses:Fees  {fmt(self.money(1, 9))} USD")
        self.txn("Price only", posts, None)

    def shape_tol_cost(self):
        """A cost and no units (`Assets:Tol:Stock  {41.25 USD}`): a new lot,
        its units from the cash. Its lot date differs by design (B-10:
        beancount leaves it unset), which `random-ledger-diff.py` lowers."""
        r = self.rng
        cost = self.walk(TOL_TICKER)
        spec = f"{{{fmt(cost)} USD}}"
        if r.random() < 0.2:
            spec += f" @ {fmt(self.price[TOL_TICKER])} USD"
        posts = [f"{TOL_STOCK}  {spec}", f"{CASH['USD']}  {fmt(-self.tol_cash(50, 3000))} USD"]
        if r.random() < 0.2:
            posts.append(f"Expenses:Fees  {fmt(self.money(1, 9))} USD")
        self.txn("Cost only", posts, None)

    def shape_tol_units_ccy(self):
        """A units currency and no number, through a price or a cost
        (`Assets:Tol:Euro  EUR @ 1.0850 USD`, `... DYNE {41.25 USD}`)."""
        r = self.rng
        acct, ccy = r.choice(((TOL_EURO, "EUR"), (TOL_POUND, "GBP"), (TOL_STOCK, TOL_TICKER)))
        if acct == TOL_STOCK:
            text, sign = f"{TOL_TICKER} {{{fmt(self.walk(TOL_TICKER))} USD}}", 1
        else:
            text, sign = f"{ccy} @ {fmt(self.tol_rate(ccy))} USD", r.choice((1, -1))
        cash = self.tol_cash(10, 900)
        self.txn("Units currency only", [f"{acct}  {text}", f"{CASH['USD']}  {fmt(-sign * cash)} USD"],
                 None)

    def shape_tol_bare_price(self):
        """A price number without its currency (`@ 1.25`, `EUR @ 1.25`,
        `50.00 EUR @ 1.25`): the other postings' one currency."""
        r = self.rng
        acct, ccy = r.choice(((TOL_EURO, "EUR"), (TOL_POUND, "GBP")))
        rate = self.tol_rate(ccy)
        form = r.choice(("price", "currency", "units"))
        sign = r.choice((1, 1, -1))
        if form == "units":
            n = self.money(1, 500, r.choice((0, 2, 2))) * sign
            posts = [f"{acct}  {fmt(n)} {ccy} @ {fmt(rate)}", f"{CASH['USD']}  {fmt(-n * rate)} USD"]
        else:
            lead = f"{ccy} " if form == "currency" else ""
            posts = [f"{acct}  {lead}@ {fmt(rate)}",
                     f"{CASH['USD']}  {fmt(-sign * self.tol_cash(10, 900))} USD"]
        self.txn(f"Bare price {form}", posts, None)

    def shape_tol_divide(self):
        """Whole numbers whose quotient does not terminate (#3421:
        `EUR @ 17374 USD` against `-3552760 USD`), solving units (through a
        price, price only, or a cost) or a price (`7 EUR @ USD`). Beancount's
        28-digit weight then misses the cash or not (B-4); the model writes
        only the ones it accepts, where both must agree."""
        r = self.rng
        acct = r.choice(TOL_DIVS)
        rate = Decimal(r.randint(3, 30000))
        cash = Decimal(r.randint(100, 5 * 10**6))
        if r.random() < 0.3:
            cash = cash.quantize(Decimal("0.01"))
        form = r.choice(("units", "price_only", "cost", "price"))
        sign = 1 if form == "cost" else r.choice((1, 1, -1))
        if form == "cost" and self.tol_plain[acct] < 0:
            raise Skip
        if sign < 0 and acct in self.tol_at_cost:
            raise Skip
        before = self.bal.get((acct, "EUR"), Decimal(0))
        if form == "price":
            n = Decimal(r.randint(2, 999)) * sign
            text = f"{fmt(n)} EUR @ USD"
        elif form == "cost":
            text = f"EUR {{{fmt(rate)} USD}}"
        else:
            text = ("EUR " if form == "units" else "") + f"@ {fmt(rate)} USD"
        self.txn(f"Divide {form}", [f"{acct}  {text}", f"{CASH['USD']}  {fmt(-sign * cash)} USD"],
                 None)
        if form == "cost":
            self.tol_at_cost.add(acct)
        else:
            with localcontext(EXACT):
                self.tol_plain[acct] += self.bal[(acct, "EUR")] - before

    # ---------------------------------------------------------- the run
    def old_account(self, close: bool) -> None:
        """Fund `Assets:Old:Account`, or drain and close it."""
        key = (OLD, "USD")
        if not close:
            self.two_legs("Old account", OLD, CASH["USD"], self.money(100, 900), "USD", elide=0)
            return
        if self.day in self.pad_dates:
            raise Skip
        amt = self.bal.get(key, Decimal(0))
        if amt:
            # Under a tolerance option an elided leg can be rounded (to 0.1
            # under `USD:0.05`) and leave the closed account short: written
            # in full there (the same draws, so the same ledger otherwise).
            self.two_legs("Drain old account", CASH["USD"], OLD, amt, "USD",
                          elide=0 if self.modeled else 0.5)
        self.emit(f"{self.day} close {OLD}\n")
        self.closed.add(OLD)
        self.window_dates.append(str(self.day))

    def inject_error(self) -> None:
        kind = self.error
        # The injected entries are meant to fail: past the model.
        self.injecting = True
        self.advance()
        if kind == "unbalanced":
            a = self.money(5, 90)
            self.txn("Broken", [f"Expenses:Food  {fmt(a)} USD",
                                f"{CASH['USD']}  {fmt(-a + 1)} USD"], [])
        elif kind == "balance":
            self.day += timedelta(days=1)
            actual = self.bal.get((CASH["USD"], "USD"), Decimal(0))
            self.emit(f"{self.day} balance {CASH['USD']}  {fmt(actual + 1)} USD\n")
        elif kind == "unopened":
            self.txn("Unopened", ["Expenses:Unopened:Thing  5.00 USD", f"{CASH['USD']}  -5.00 USD"], [])
        elif kind == "closed":
            if OLD not in self.closed:
                self.old_account(close=True)
                self.day += timedelta(days=1)
            self.txn("After close", [f"{OLD}  5.00 USD", f"{CASH['USD']}  -5.00 USD"], [])
        elif kind == "overdraw":
            acct = "Assets:Broker:Fifo"
            self.buy(acct, t="ACME", form="unit")
            self.lots[(acct, "BOLT")] = []
            self.lots[(acct, "CRUX")] = []
            self.lots[(acct, "DYNE")] = []
            self.sell(acct, kind="exhaust", error_overdraw=True)
        elif kind == "ambiguous":
            acct = "Assets:Broker:Strict"
            # Two ACME lots at different costs: a partial `{}` cannot choose.
            self.buy(acct, t="ACME", form="unit", qty=Decimal(10),
                     cost=Decimal("101.00"), same_lot=True)
            self.day += timedelta(days=1)
            self.buy(acct, t="ACME", form="unit", qty=Decimal(10),
                     cost=Decimal("102.00"), same_lot=True)
            self.txn("Ambiguous", [f"{acct}  -3 ACME {{}}", f"{CASH['USD']}  300.00 USD",
                                   "Income:Gains"], [])
        self.count(f"error_{kind}")

    def run(self) -> None:
        r = self.rng
        names = sorted(k for k, w in self.weights.items() if w > 0 and k in SHAPES)
        weights = [self.weights[k] for k in names]
        self.txn("Opening deposit", [f"{CASH['USD']}  250000.00 USD", "Equity:Opening-Balances"],
                 [(CASH["USD"], "USD", Decimal("250000.00")),
                  ("Equity:Opening-Balances", "USD", None)])
        for ccy in ("EUR", "GBP"):
            self.two_legs("Opening deposit", CASH[ccy], "Equity:Opening-Balances",
                          Decimal("20000.00"), ccy, elide=0)
        self.unknown.add(("Equity:Opening-Balances", "USD"))
        self.old_account(close=False)
        if self.tol_accounts:
            # Each `TOL_*` account starts out holding its one currency.
            for acct, ccy, amount in ((TOL_EURO, "EUR", "5000.00"), (TOL_POUND, "GBP", "3000.00"),
                                      *((a, "EUR", "100") for a in TOL_DIVS)):
                self.two_legs("Opening deposit", acct, "Equity:Opening-Balances",
                              Decimal(amount), ccy, elide=0)
            self.tol_plain = {a: Decimal(100) for a in TOL_DIVS}
            self.txn(f"Opening {TOL_TICKER}", [f"{TOL_STOCK}  10 {TOL_TICKER} {{100.00 USD}}",
                                               f"{CASH['USD']}  -1000.00 USD"], None)
        close_at = max(2, self.size * 3 // 10)
        for i in range(self.size):
            self.advance()
            if i == close_at and OLD not in self.closed:
                try:
                    self.old_account(close=True)
                except Skip:
                    close_at += 1
                continue
            shape = r.choices(names, weights)[0]
            try:
                getattr(self, f"shape_{shape}")()
                self.count(shape)
            except Skip:
                self.count(f"skipped_{shape}")
        # Every pad needs its balance.
        while self.pending_pads:
            self.in_push = False
            self.p_same = 0
            self.advance()
        if self.error:
            self.inject_error()

    # --------------------------------------------------------- the files
    def files(self) -> dict[str, str]:
        """Relative path -> content, every file of the ledger."""
        years = sorted(self.out)
        main = [f'option "title" "Random ledger seed={self.seed} size={self.size}"',
                'option "operating_currency" "USD"',
                f'option "booking_method" "{self.global_method}"']
        if self.render_commas:
            main.append('option "render_commas" "TRUE"')
        main += self.option_lines
        main.append("")
        for p in self.plugins:
            main.append(f'plugin "beancount.plugins.{p}"')
        main.append("")
        main.append('include "accounts.beancount"')
        if self.glob_include:
            main.append('include "journal/*.beancount"')
        else:
            main += [f'include "journal/{y}.beancount"' for y in years]
        main.append("")
        for c in ("USD", "EUR", "GBP", *TICKERS, *EURO_TICKERS, "TOK", "HPX"):
            main.append(f"{OPEN_DATE} commodity {c}")
            if c == "TOK":
                main.append('  name: "A token with many decimals"')
        accounts = []
        constrained = {CASH["USD"]: "USD", CASH["EUR"]: "EUR", CASH["GBP"]: "GBP",
                       "Assets:Bank:Savings": "USD", OLD: "USD", "Liabilities:CreditCard": "USD"}
        plain = ["Assets:Bank:Crypto", "Assets:Wallet", "Assets:Wallet2", CRYPTO,
                 DEFAULT_BROKER, EURO_BROKER, "Income:Salary", "Income:Dividends",
                 "Income:Gains", "Income:CryptoGains", "Expenses:Fees", "Expenses:Travel",
                 *EXPENSES, "Equity:Opening-Balances", "Equity:HP"]
        if "auto_accounts" not in self.plugins:
            plain += list(AUTO_EXPENSES)
        rows = [(a, f" {c}") for a, c in constrained.items()]
        rows += [(a, "") for a in plain]
        rows += [(a, f' "{m}"') for a, m in METHOD_ACCOUNTS.items()]
        if self.tol_accounts:
            rows += [(TOL_EURO, " EUR"), (TOL_POUND, ""), (TOL_STOCK, ' "FIFO"')]
            rows += [(a, "") for a in TOL_DIVS]
        if CRYPTO in dict(rows):
            rows = [(a, s + (' "FIFO"' if a == CRYPTO else "")) for a, s in rows]
        for a, suffix in sorted(rows):
            accounts.append(f"{OPEN_DATE} open {a}{suffix}")
        out = {"main.beancount": "\n".join(main) + "\n",
               "accounts.beancount": "\n".join(accounts) + "\n"}
        for y in years:
            out[f"journal/{y}.beancount"] = "\n".join(self.out[y])
        return out

    def manifest(self) -> dict:
        dates = sorted(set(self.window_dates))
        picks = []
        if dates:
            step = max(1, len(dates) // 4)
            picks = dates[::step][:4]
        extra = {}
        if self.modeled:
            # Only the `tolerance` preset's manifests carry these, so every
            # other mix's manifest is unchanged.
            extra = {"tolerance_options": self.option_lines,
                     # Lots bought with their units elided: their lot date
                     # differs by design (B-10), see random-ledger-diff.py.
                     "elided_unit_lots": self.tol_accounts}
        return extra | {
            "seed": self.seed, "size": self.size, "mix": self.mix_spec, "error": self.error,
            "python_safe": self.python_safe,
            # Every AVERAGE sale carries its `POOL_NOTE` when one is needed.
            "average_pools": self.exact_average,
            "booking_method": self.global_method, "plugins": self.plugins,
            "render_commas": self.render_commas, "glob_include": self.glob_include,
            "first_date": str(OPEN_DATE), "last_date": str(self.day),
            "window_dates": picks, "counts": dict(sorted(self.stats.items())),
        }


def generate(seed: int, size: int, mix: str = "all", error: str | None = None):
    """(files, manifest) of one ledger: a pure function of its arguments."""
    gen = Gen(seed, size, mix, error)
    gen.run()
    return gen.files(), gen.manifest()


def write(out_dir: Path, files: dict[str, str], manifest: dict) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    for rel, text in files.items():
        path = out_dir / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    return out_dir / "main.beancount"


def self_test() -> int:
    """Same arguments, same bytes; different seeds, different ledgers."""
    a = generate(11, 300, "all")
    b = generate(11, 300, "all")
    c = generate(12, 300, "all")
    assert a == b, "not reproducible from the seed"
    assert a[0] != c[0], "the seed does not matter"
    for e in ERRORS:
        files, man = generate(5, 120, "all", e)
        assert man["counts"].get(f"error_{e}") == 1, e
    # Seed 374 of the booking mix once drew a pad target 0.01 USD from the
    # balance, inside its tolerance: an unused pad both tools reject. The
    # target must be moved a whole unit away. (Planted: no seed is pinned,
    # as any change to the generator reshuffles which seed draws it.)
    g = Gen(1, 10, "all", None)
    g.bal[("Assets:Bank:Savings", "USD")] = Decimal("100.00")
    g.pending_pads["Assets:Bank:Savings"] = (g.day, Decimal("100.01"), "USD")
    g.p_same = 0
    g.advance()
    assert g.stats.get("pad_balance_moved") == 1, "a pad target inside the tolerance was not moved"
    assert any("balance Assets:Bank:Savings  101.01 USD" in b
               for b in g.out[g.day.year]), "the moved target was not written"
    # Exact averages (B-15): every AVERAGE sale from a pool that is not one
    # lot of today carries its pool note, and every pool's average
    # terminates within MAX_AVERAGE_DIGITS, so beancount can check it.
    files, man = generate(4, 300, "python-average")
    assert man["average_pools"] and man["python_safe"], man
    notes = [line for text in files.values() for line in text.splitlines()
             if line.startswith(POOL_NOTE + " ")]
    sales = sum(v for k, v in man["counts"].items() if k.startswith("sell_average_"))
    assert len(notes) >= 10 and sales >= len(notes), (len(notes), sales)
    for line in notes:
        _, _, _acct, _t, units, total, _ccy = line.split()
        with localcontext(EXACT):
            avg = Decimal(total) / Decimal(units)
        assert avg * Decimal(units) == Decimal(total) and digits(avg) <= MAX_AVERAGE_DIGITS, line
    # The mixes not meant for beancount keep some repeating averages.
    assert any(not generate(s, 60, "booking")[1]["average_pools"] for s in range(1, 20))
    # The `tolerance` preset: reproducible, draws every option, writes every
    # elided form, and its model books what beancount books.
    assert generate(9, 200, "tolerance") == generate(9, 200, "tolerance")
    seen_opts, seen_shapes = set(), set()
    for s in range(1, 40):
        files, man = generate(s, 200, "tolerance")
        assert man["python_safe"] and man["elided_unit_lots"], man
        seen_opts |= {line.split('"')[1] for line in man["tolerance_options"]}
        seen_shapes |= {k for k in man["counts"] if k in TOL_SHAPES}
    assert seen_opts == {"inferred_tolerance_default", "tolerance_multiplier",
                         "infer_tolerance_from_cost"}, seen_opts
    assert seen_shapes == set(TOL_SHAPES), seen_shapes
    g = Gen(1, 10, "tolerance", None)
    g.tol_default, g.multiplier, g.use_cost = {"*": Decimal("0.001")}, Decimal("0.3"), False
    g.bal[(TOL_EURO, "EUR")] = Decimal("1000.00")
    # #3414: `-11.11 USD @ 3.75 EUR` beside an auto-posting books 41.662 EUR.
    booked = g.bc_book(["Assets:Cash  -11.11 USD @ 3.75 EUR", "Expenses:Travel"])
    assert [fmt(l.number) for l in booked] == ["-11.11", "41.662"], booked
    # #3413: a price-only posting takes the account's currency, on the `*` grid.
    booked = g.bc_book([f"{TOL_EURO}  @ 1.25 USD", "Assets:Cash  -500.00 USD"])
    assert (booked[1].currency, fmt(booked[1].number)) == ("EUR", "400.000"), booked
    # B-20: rounded to the `*` grid, then rejected by beancount: not written.
    g.tol_default = {"*": Decimal("0.005")}
    try:
        g.bc_book([f"{TOL_EURO}  -12.3456", "Expenses:Travel"])
        raise AssertionError("a B-20 shape was written")
    except Skip:
        assert g.stats.get("avoid_b20") == 1, g.stats
    # B-4: `EUR @ 3 USD` against `-10 USD` misses by 1E-27 in beancount;
    # #3421's `EUR @ 17374 USD` against `-3552760 USD` balances in both.
    g.tol_default = {}
    try:
        g.bc_book(["Assets:Tol:Div:A  EUR @ 3 USD", "Assets:Cash  -10 USD"])
        raise AssertionError("a B-4 shape was written")
    except Skip:
        assert g.stats.get("avoid_b4") == 1, g.stats
    booked = g.bc_book(["Assets:Tol:Div:A  EUR @ 17374 USD", "Assets:Cash  -3552760 USD"])
    assert fmt(booked[1].number) == "204.4871647289052607344307586", booked
    assert ("Assets:Tol:Div:A", "EUR") in g.inexact
    print("self-test ok")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--size", type=int, default=300, help="events (default 300)")
    ap.add_argument("--mix", default="all", help="preset and/or name=weight list")
    ap.add_argument("--error", choices=ERRORS, help="inject one error of this shape")
    ap.add_argument("--out", type=Path, help="directory to write the ledger into")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.out:
        ap.error("--out is required")
    files, manifest = generate(args.seed, args.size, args.mix, args.error)
    print(write(args.out, files, manifest))
    return 0


if __name__ == "__main__":
    sys.exit(main())
