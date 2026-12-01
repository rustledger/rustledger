#!/usr/bin/env python3
"""Byte-for-byte port of hledger's `tools/generatejournal.hs`.

    python3 .github/bench/generatejournal.py NUMTXNS NUMACCTS ACCTDEPTH > FILE.journal

hledger's PERFORMANCE page compares apps on `examples/{1k,10k,100k,1M}txns-1kaccts.journal`,
which hledger's `just samplejournals` writes with `tools/generatejournal N 1000 10`.
Only the 1k-transaction member of that family (`1ktxns-100accts.journal`) is
committed to the hledger repo; the rest are generated. Running the original
needs `stack` and a GHC download (minutes, on every cache miss), so the
benchmark runs this port instead, and `bench.yml` proves on every run that it
is faithful: it regenerates `examples/1ktxns-100accts.journal`
(`generatejournal 1000 100 10`) and compares it, byte for byte, with the copy
hledger committed at the pinned commit (`HLEDGER_COMMIT` in bench.yml).

Only the default ASCII account names are ported (no `--chinese`/`--mixed`),
and no `--start`/`--days`: `samplejournals` uses neither for these files.

What a journal holds, per the original's header: NUMTXNS two-posting
transactions, one per day from 2000-01-01, cycling through NUMACCTS account
names up to ACCTDEPTH deep and through commodities A..Z; one in three
postings has a unit cost (`@`), one in three a total cost (`@@`); and NUMTXNS
market prices (`P ... A ... B`), one per day.
"""

from __future__ import annotations

import datetime
import sys
from decimal import Decimal
from itertools import count, cycle, islice

START = datetime.date(2000, 1, 1)
COMMODITIES = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def account_names(depth: int):
    """`uniqueAccountNames`: hex names 1, 2, ..., grouped `depth` at a time into
    nested chains (`1`, `1:2`, ..., `1:2:...:a`, then `b`, `b:c`, ...)."""
    names = (format(i, "x") for i in count(1))
    while True:
        group = list(islice(names, depth))
        for k in range(1, len(group) + 1):
            yield ":".join(group[:k])


def show_decimal(d: Decimal) -> str:
    """`show` of a Haskell `Data.Decimal`: plain digits, and normalized, so no
    trailing fractional zeros (`0.80` shows as `0.8`, `-8.00` as `-8`)."""
    s = format(d, "f")
    return s.rstrip("0").rstrip(".") if "." in s else s


def market_rates() -> list[str]:
    """`rates ++ init (tail (reverse rates))` for `rates = [0.70, 0.71 .. 1.3]`,
    printed `%.2f`: 0.70 up to 1.30, then back down to 0.71 (120 values)."""
    up = [f"{(70 + i) / 100:.2f}" for i in range(61)]
    return up + up[::-1][1:-1]


def generate(numtxns: int, numaccts: int, depth: int, out) -> None:
    accts = list(islice(account_names(depth), numaccts))
    # `pair $ cycle accts`: consecutive names, two at a time.
    acct_cycle = cycle(accts)
    write = out.write
    for n in range(1, numtxns + 1):
        date = START + datetime.timedelta(days=n - 1)
        a1, a2 = next(acct_cycle), next(acct_cycle)
        comm = COMMODITIES[(n - 1) % 26]
        pricecomm = COMMODITIES[n % 26]
        rate = Decimal("0.70") + Decimal("0.01") * (n % 60)
        if n % 3 == 0:
            amt2, amt2comm, pricesym = show_decimal(Decimal(-n)), comm, ""
        elif n % 3 == 1:
            amt2 = show_decimal(Decimal(-n) * rate)
            amt2comm, pricesym = pricecomm, f" @ {show_decimal(rate)} {pricecomm}"
        else:
            amt2, amt2comm, pricesym = show_decimal(Decimal(-n)), pricecomm, f" @@ {n} {pricecomm}"
        write(f"{date} transaction {n}\n  {a1:<40}  {n:2d} {comm}{pricesym}\n  {a2:<40}  {amt2} {amt2comm}\n\n")
    rates = cycle(market_rates())
    for n in range(numtxns):
        date = START + datetime.timedelta(days=n)
        write(f"P {date} A  {next(rates)} B\n")


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    numtxns, numaccts, depth = (int(a) for a in sys.argv[1:])
    # A buffered ASCII writer over stdout's descriptor (closefd=False leaves
    # the descriptor itself to the interpreter); the `with` flushes and closes
    # the wrapper.
    with open(sys.stdout.fileno(), "w", encoding="ascii", newline="\n", buffering=1 << 20, closefd=False) as out:
        generate(numtxns, numaccts, depth, out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
