#!/usr/bin/env python3
"""Write the lot-heavy ledger of the booking-method benchmark, one variant per method.

    python3 .github/bench/gen_booking.py N METHOD [--seed S] > booking-METHOD.beancount
    python3 .github/bench/gen_booking.py N METHOD [--seed S] --hledger > booking-METHOD.journal

N transactions, one a day from 2000-01-01, trading four commodities held at
cost in one brokerage account. About 55% are buys: 10-100 units at the day's
price, each a new lot (every buy's cost differs from the last, since the
price is a random walk). The rest are sells of 5-120 units, capped at the
holding, at the day's price, with the realized gain left for interpolation:
a sell often reduces part of one lot or spans two or three, so the booking
method decides which lots it takes and the gain depends on that choice. The
holdings grow by about two units a transaction, so at 10K the account holds
around a hundred open lots per commodity for each sell to match against.

Every variant has the same transactions, amounts and prices; only the sells'
cost specs and the `booking_method` option differ:

- FIFO, LIFO, HIFO, AVERAGE: each sell is `-Q TICK {}`, and the method picks.
- STRICT: STRICT refuses an ambiguous `{}`, so each sell names its lots: the
  generator books the sells FIFO itself and writes one posting per lot it
  takes, `-Q TICK {COST USD, DATE}`, an exact match for one lot.

HLEDGER_DOC

The output is a pure function of (N, METHOD, seed, format):
`random.Random(seed)`, no clock, no environment; both formats draw the same
random numbers in the same order, so they hold the same transactions.
"""

from __future__ import annotations

import argparse
import random
import sys
from collections import deque
from datetime import date, timedelta
from decimal import Decimal

METHODS = ["STRICT", "FIFO", "LIFO", "HIFO", "AVERAGE"]
# Beancount booking method -> hledger 2 cost basis method (the `lots:` tag).
HLEDGER_METHOD = {"STRICT": "SPECID", "FIFO": "FIFO", "LIFO": "LIFO", "HIFO": "HIFO", "AVERAGE": "AVERAGE"}
TICKERS = ["ACME", "BOLT", "CRUX", "DYNE"]
START = date(2000, 1, 1)
CENT = Decimal("0.01")


def generate(n: int, method: str, seed: int, out, hledger: bool = False) -> None:
    rng = random.Random(seed)
    price = {t: Decimal(rng.randint(2000, 20000)) / 100 for t in TICKERS}
    lots: dict[str, deque[list]] = {t: deque() for t in TICKERS}  # [qty, cost, date], FIFO
    held = {t: 0 for t in TICKERS}

    w = out.write

    def head(day: date, text: str) -> str:
        # beancount quotes the narration; hledger would keep the quotes.
        return f"\n{day} * {text}\n" if hledger else f'\n{day} * "{text}"\n'

    if hledger:
        w(f"; Booking benchmark: {n} transactions, {method} ({HLEDGER_METHOD[method]} in hledger)\n\n")
        w("account Assets:Cash  ; type: A\n")
        w(f"account Assets:Broker  ; type: A, lots: {HLEDGER_METHOD[method]}\n")
        w("account Income:Gains  ; type: G\n")
        w("account Equity:Opening  ; type: E\n")
        for t in TICKERS:
            w(f"commodity {t}\n")
    else:
        w(f'option "title" "Booking benchmark: {n} transactions, {method}"\n')
        w('option "operating_currency" "USD"\n')
        w(f'option "booking_method" "{method}"\n\n')
        w(f"{START} open Assets:Cash USD\n")
        w(f"{START} open Assets:Broker\n")
        w(f"{START} open Income:Gains USD\n")
        w(f"{START} open Equity:Opening USD\n")
        for t in TICKERS:
            w(f'{START} commodity {t}\n')
    w(head(START, "Deposit") + "  Assets:Cash  100000000.00 USD\n  Equity:Opening\n")

    for i in range(n):
        day = START + timedelta(days=i + 1)
        t = TICKERS[rng.randrange(len(TICKERS))]
        # A random walk in cents, kept positive.
        price[t] = max(Decimal("1.00"), price[t] + Decimal(rng.randint(-300, 300)) / 100)
        p = price[t].quantize(CENT)
        buy = rng.random() < 0.55
        qty = rng.randint(10, 100) if buy else min(held[t], rng.randint(5, 120))
        if qty == 0:  # nothing to sell: buy instead
            buy, qty = True, rng.randint(10, 100)
        if buy:
            lots[t].append([qty, p, day])
            held[t] += qty
            w(head(day, f"Buy {t}") +
              f"  Assets:Broker  {qty} {t} {{{p} USD}}\n"
              f"  Assets:Cash  {-(qty * p)} USD\n")
            continue
        held[t] -= qty
        w(head(day, f"Sell {t}"))
        if method == "STRICT":
            left = qty
            while left:
                lot = lots[t][0]
                take = min(left, lot[0])
                spec = f"{lot[2]}, {lot[1]} USD" if hledger else f"{lot[1]} USD, {lot[2]}"
                w(f"  Assets:Broker  -{take} {t} {{{spec}}} @ {p} USD\n")
                lot[0] -= take
                left -= take
                if lot[0] == 0:
                    lots[t].popleft()
        else:
            w(f"  Assets:Broker  -{qty} {t} {{}} @ {p} USD\n")
        w(f"  Assets:Cash  {qty * p} USD\n  Income:Gains\n")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("n", type=int, help="transactions")
    ap.add_argument("method", choices=METHODS)
    ap.add_argument("--seed", type=int, default=1, help="random seed (default 1)")
    ap.add_argument("--hledger", action="store_true",
                    help="write the same transactions as an hledger 2 journal (the method as a lots: tag)")
    args = ap.parse_args()
    generate(args.n, args.method, args.seed, sys.stdout, args.hledger)
    return 0


if __name__ == "__main__":
    sys.exit(main())
