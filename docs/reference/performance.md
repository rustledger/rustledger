---
title: Performance
description: How fast rustledger is next to Ledger, hledger, Tackler and Beancount, and how that is measured
---

# Performance

How long rustledger takes, and how much memory it uses, next to the other plain text accounting
apps, on the same data. The method follows hledger's
[comparison of other apps](https://hledger.org/PERFORMANCE.html#other-apps), so the two can be set
side by side: the same synthetic journals, at 10K, 100K and 1M transactions, the same flat
balance, print and register reports, and the same 5-minute / 10 GB cap. A second comparison,
rustledger against hledger 2 and Beancount 3, times each [booking method](#a-booking-method-ledger)
on a ledger built to make lot matching do real work.

The numbers are wall-clock times on GitHub's shared CI runners, measured nightly (10K, 100K) and
weekly (1M) by the [Benchmarks workflow](https://github.com/rustledger/rustledger/actions/workflows/bench.yml).
They are a rough sketch of where each app stands, not a regression gate: see
[Caveats](#caveats).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/commands-chart-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/commands-chart-light.svg">
  <img alt="check, balance and register on a 100K-transaction journal, a dot plot on one shared log time axis, one row per tool per command: a hollow dot is the cold first run, a solid dot joined to it the warm run on the tool's load cache (a hollow dot alone: no load cache); rustledger highlighted, each value labeled with the other tools' cold time as a multiple of rustledger's; the title states how much faster rustledger is than the fastest other tool and than Beancount 3" src="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/commands-chart.png" width="100%">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/booking-chart-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/booking-chart-light.svg">
  <img alt="check on a 10K-transaction lot-heavy ledger once per booking method (STRICT, FIFO, LIFO, HIFO, AVERAGE), first run, a dot plot on a log time axis with a group of rows per method, one row per tool (rustledger, hledger, Beancount 3): rustledger's dot highlighted, each other tool's dot joined to rustledger's time by a line and labeled with its time and its multiple of rustledger's; the title states how much faster rustledger is than the fastest other tool and than Beancount 3" src="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/booking-chart.png" width="100%">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/throughput-chart-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/throughput-chart-light.svg">
  <img alt="Transactions per second against journal size (10K, 100K, 1M), log-log, one line per tool, each named with its rate at its last point, flat balance report, first run; the title states rustledger's rate at the largest size against the fastest other tool's and Beancount 3's" src="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/throughput-chart.png" width="100%">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/memory-chart-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/memory-chart-light.svg">
  <img alt="Memory: peak resident memory against journal size, log scale, one line per app, flat balance report, first run" src="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/memory-chart.png" width="100%">
</picture>

See [Charts](#charts) for how they are drawn. The charts are redrawn after every run from the latest numbers at each size.

## Results

Measured 2026-12-05 ([10K and 100K](https://github.com/rustledger/rustledger/actions/runs/47579096717/job/145861614110),
at rustledger commit `05b52c9`; [1M](https://github.com/rustledger/rustledger/actions/runs/47549470592/job/145768560980),
at `337b6d3`) on GitHub's `ubuntu-latest` runner (Ubuntu 26.04, 4 vCPUs, 16 GB; the 10K and 100K run
got an AMD EPYC 9V45), with rustledger built as the release ships it (fat LTO, mimalloc, PGO; see
[Apps and versions](#apps-and-versions)). Each cell is seconds and peak memory. Times are the hyperfine mean, or a single run where
marked ¹ (every 1M cell, as on hledger's page). "(cached)" rows are warm runs, each a hit on the app's
own load cache; rows are sorted by the 10K time, fastest first. "killed" is a run stopped at the
5-minute or 10 GB cap, and "killed cold" a cached run not attempted because the first run was killed.
The latest numbers are in each run's job summary.

### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 30 MB | 0.07s, 111 MB | 0.42s¹, 873 MB |
| rustledger | 0.02s, 54 MB | 0.13s, 147 MB | 0.78s¹, 844 MB |
| Tackler | 0.03s, 43 MB | 0.18s, 152 MB | 1.2s¹, 1.1 GB |
| hledger | 0.32s, 120 MB | 2.4s, 510 MB | 26s¹, 5.2 GB |
| Ledger | 0.35s, 48 MB | 47s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.57s, 78 MB | 5.1s, 519 MB | 71s¹, 4.7 GB |
| Beancount 3 | 0.91s, 70 MB | 10s¹, 368 MB | 103s¹, 3.2 GB |

### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.07s, 113 MB | 0.40s¹, 871 MB |
| rustledger | 0.01s, 52 MB | 0.12s, 147 MB | 0.79s¹, 848 MB |
| Tackler | 0.02s, 37 MB | 0.21s, 152 MB | 1.7s¹, 1.1 GB |
| hledger | 0.34s, 117 MB | 3.4s, 542 MB | 33s¹, 5.2 GB |
| Beancount 3 (cached) | 0.69s, 78 MB | 7.8s¹, 519 MB | 100s¹, 4.7 GB |
| Beancount 3 | 1.1s, 70 MB | 12s¹, 390 MB | 126s¹, 3.5 GB |
| Ledger | 3.5s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.09s, 112 MB | 0.56s¹, 873 MB |
| rustledger | 0.02s, 52 MB | 0.14s, 147 MB | 0.96s¹, 813 MB |
| Tackler | 0.03s, 38 MB | 0.31s, 153 MB | 2.5s¹, 1.1 GB |
| hledger | 1.5s, 139 MB | 14s¹, 509 MB | 119s¹, 6.0 GB |
| Beancount 3 (cached) | 3.3s, 99 MB | 35s¹, 700 MB | killed cold |
| Beancount 3 | 3.5s, 100 MB | 37s¹, 709 MB | killed, over 5 min |
| Ledger | 12s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

### Check

Validate the file and report nothing (Ledger: `ledger source`, see [Commands](#commands)).

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.06s, 112 MB | 0.30s¹, 871 MB |
| rustledger | 0.01s, 52 MB | 0.11s, 145 MB | 0.71s¹, 859 MB |
| Tackler | 0.02s, 37 MB | 0.15s, 152 MB | 1.1s¹, 1.1 GB |
| Ledger | 0.07s, 38 MB | 0.71s, 298 MB | not yet measured² |
| hledger | 0.18s, 99 MB | 2.0s, 505 MB | 21s¹, 5.2 GB |
| Beancount 3 (cached) | 0.20s, 71 MB | 2.4s, 511 MB | 34s¹, 4.6 GB |
| Beancount 3 | 0.64s, 61 MB | 8.1s¹, 360 MB | 92s¹, 3.2 GB |

² Ledger's 10K and 100K check are from the 2026-12-06 run ([47612535476](https://github.com/rustledger/rustledger/actions/runs/47612535476)), the first to time `ledger source`; the weekly 1M run has not measured it yet.

### Throughput, first run

Transactions per second from the flat balance table, first run (cold), as on hledger's page.

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 595k | 770k | 1.28M |
| Tackler | 315k | 552k | 826k |
| Ledger | 28k | 2k | killed |
| hledger | 32k | 41k | 39k |
| Beancount 3 | 11k | 10k | 10k |

### Beancount-native shape

rustledger and Beancount only, on `gen-profile-workload.py native` (lots, metadata, balance assertions, prices), which has more work per transaction than hledger's journals: booking lots and checking assertions. 10K nightly, 100K weekly.

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.09s, 162 MB |
| rustledger | 0.02s, 52 MB | 0.14s, 178 MB |
| Beancount 3 (cached) | 0.48s, 87 MB | 7.9s¹, 574 MB |
| Beancount 3 | 1.1s, 72 MB | 20s¹, 426 MB |

Check:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.10s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.15s, 182 MB |
| Beancount 3 (cached) | 0.22s, 80 MB | 4.0s, 566 MB |
| Beancount 3 | 0.88s, 64 MB | 18s¹, 419 MB |

### Commentary

- **rustledger is the fastest on every report at every size, first run included.** Its first run
  handles 0.6-1.3 million transactions a second (1.28M at 1M), about 1.4-2.6x Tackler's
  (0.78s against 1.2s for a 1M balance, 0.96s against 2.5s for a 1M register), although Tackler
  does less work: see [Caveats](#caveats). The load cache makes a repeated run about 2x faster again.
- **Against the others,** rustledger's first run is 16-33x hledger on the flat balance (0.13s
  against 2.4s at 100K, 0.78s against 26s at 1M) and 45-132x Beancount (10s and 103s).
- **Ledger grows superlinearly** on these journals, as hledger's page found: its balance takes 0.35s
  at 10K, 47s at 100K and is killed at 1M; its print and register need 3.8 GB at 10K and are killed
  over 10 GB at 100K. Its parse is not the cause: `ledger source` checks the same journal in 0.07s at
  10K and 0.71s at 100K, linear and second only to rustledger and Tackler, so the growth is in the
  reports.
- **hledger and Beancount scale linearly.** hledger's register is its slowest report (119s at 1M);
  Beancount's register is killed at 1M.
- **Memory at 1M:** rustledger 844 MB (873 MB cached), Tackler 1.1 GB, Beancount 3.2 GB (4.7 GB
  cached: loading its pickle costs more than parsing), hledger 5.2 GB. At 10K rustledger's first run
  uses a little more than Tackler or Ledger (54 MB against 43 MB and 48 MB).
- **On the beancount-native shape** rustledger's first run is 44-143x faster than Beancount's (0.14s
  against 20s for a 100K balance), and cached 11-88x.
- **Every app agrees on every balance:** the cross-check below passes for all five at 10K and 100K.

### Cross-check

Each app's flat balance against hledger's, row by row (see [Checking the outputs](#checking-the-outputs)). A row is one account and commodity with a nonzero balance.

| size | result | rustledger | Tackler | ledger | hledger | beancount 3 |
|---|---|---|---|---|---|---|
| 10K | pass | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows |
| 100K | pass | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows |

### Booking methods

`check` on the [booking ledger](#a-booking-method-ledger) at 10K transactions, cold, once per
method. Measured 2026-12-06 ([run](https://github.com/rustledger/rustledger/actions/runs/47624888937),
the first to time hledger) on the same runner, rustledger built as shipped. Every tool reports the
same balance as rustledger for every account in every method it runs, and hledger the same gain
for every sale (AVERAGE to the cent, see [A booking-method ledger](#a-booking-method-ledger)).

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger |
|---|---:|---:|---:|---:|---:|
| STRICT | 0.03s, 48 MB | 1.7s, 66 MB | 62x | 1.8s, 134 MB | 66x |
| FIFO | 0.02s, 46 MB | 1.5s, 60 MB | 62x | 1.0s, 109 MB | 43x |
| LIFO | 0.02s, 46 MB | 1.6s, 60 MB | 67x | 1.0s, 109 MB | 44x |
| HIFO | 0.02s, 46 MB | 1.5s, 60 MB | 60x | 1.1s, 109 MB | 44x |
| AVERAGE | 0.03s, 45 MB | not implemented | | 2.0s, 356 MB | 60x |

Every method takes rustledger about the same time, and Beancount 60-67x as long. hledger is
faster than Beancount on FIFO, LIFO and HIFO (43-44x rustledger's time) and about as fast on
STRICT, where each sale names its lots (SPECID); its AVERAGE takes twice its FIFO time and three
times its memory.

## Method

### Data

**hledger's synthetic journals.** `examples/1ktxns-1kaccts.journal` and its 10K, 100K and 1M
siblings, written by hledger's `tools/generatejournal N 1000 10` (`just samplejournals`): N
two-posting transactions, one a day from 2000-01-01, over 1000 accounts up to 10 levels deep and
26 commodities (A to Z). Two postings in three carry a cost (`@` unit or `@@` total), and the
journal ends with one `P` market price per transaction. There are no lots, balance assertions,
metadata or comments.

The benchmark generates them with
[`generatejournal.py`](https://github.com/rustledger/rustledger/blob/main/.github/bench/generatejournal.py),
a port of hledger's Haskell script (which needs `stack` and a GHC download). Every run proves the
port faithful: it regenerates `examples/1ktxns-100accts.journal`, the one member of the family
hledger commits, and fails unless it matches hledger's copy byte for byte at the pinned commit
(the `2.0` release tag).

**Conversions,** as on hledger's page:

| App | Reads | Conversion |
|---|---|---|
| Ledger, hledger | the journal | none |
| rustledger, Beancount | `FILE.beancount` | `hledger --alias '/^/=Assets:' print --export -o FILE.beancount` |
| Tackler | `FILE.txn` | `hledger --alias '/^/=Assets:' print`, each description quoted (`'transaction 1`), `@@` written as `=`, no price directives |

- The `--alias` is the one step hledger's page does not mention, and both conversions need it: the
  generated top-level accounts are hex numbers (`1`, `b`, `15`, ...), and beancount's roots must be
  `Assets`, `Liabilities`, `Equity`, `Income` or `Expenses`, Tackler's must start with a letter. So
  every account moves under `Assets:`.
- hledger's beancount export also renames each one-letter commodity to a valid beancount one (`A`
  becomes `AA`, `L` `HNL`, `P` `BWP`, ...), capitalizes account segments (`b:c` becomes `B:C`),
  adds an `open` for every account, and keeps the price directives as `price` entries.
- `print` without `--export` writes no price directives, which is what Tackler needs (it keeps
  prices in a separate database).
- Every converted file loads without errors in the apps that read it; the run records any load
  error next to the timings.

**A beancount-native shape.** hledger's journals have none of the features beancount ledgers are
built from, so rustledger and Beancount also run on the `native` shape of
[`scripts/gen-profile-workload.py`](https://github.com/rustledger/rustledger/blob/main/scripts/gen-profile-workload.py):
lots bought and sold at dated costs, transaction and posting metadata, monthly balance assertions
and price directives. Only rustledger and Beancount read it, and it is reported separately.

### A booking-method ledger

hledger's journals have no lots, so they say nothing about booking, the step that decides which
lots a sale reduces. [`gen_booking.py`](https://github.com/rustledger/rustledger/blob/main/.github/bench/gen_booking.py)
writes a ledger where it does real work: one transaction a day, trading four commodities held at
cost in one account. About 55% are buys of 10-100 units at the day's price (a random walk, so
nearly every lot has its own cost); the rest sell 5-120 units, capped at the holding, at the day's
price, with the realized gain left for the booking to compute. A sale often takes part of one lot
or spans two or three, and at 10K transactions the account holds 474 open lots (20 to 257 per
commodity) for each sale to match against.

One variant is written per method, `option "booking_method"` set to each of STRICT, FIFO, LIFO,
HIFO and AVERAGE; the transactions, amounts and prices are identical in all five. STRICT refuses
an ambiguous `{}`, so in its variant every sale names its lots, `{COST USD, DATE}` (the generator
books the sales FIFO itself and writes one posting per lot taken); the others write `{}` and let
the method choose. The output depends only on the size, the method and the seed (`--seed`,
default 1).

**hledger's variant.** hledger 2 tracks lots and computes capital gains itself, with a cost basis
method set by a `lots:` tag on a `commodity` or `account` declaration (hledger manual,
[Lots and capital gains](https://hledger.org/hledger.html#lots-and-capital-gains)).
`gen_booking.py N METHOD --hledger` writes the same transactions as an hledger journal: the buys
are the same `{COST USD}` acquisitions, every sale the same disposal at the day's price with the
same amountless `Income:Gains` posting, which hledger fills with the calculated gain. The
brokerage account carries the method (`account Assets:Broker ; type: A, lots: FIFO`), and
`Income:Gains` is declared a Gain account (`type: G`) rather than left to hledger's name-based
inference.

| Method | hledger | Sale |
|---|---|---|
| FIFO, LIFO, HIFO | the method of the same name | `-Q TICK {} @ PRICE USD` |
| AVERAGE | `AVERAGE` | `-Q TICK {} @ PRICE USD` |
| STRICT | `SPECID` (specific identification) | one posting per lot, `{DATE, COST USD}`, date first as hledger's manual advises (a cost alone can match several lots) |

There is one transaction a day, so no two lots share a date: hledger's same-day read order and
its automatic lot labels never come into play.

- **rustledger, hledger 2 and Beancount 3.** Tackler has no lots or cost basis to book, and
  Ledger has no booking method to set, so the same ledger would not ask it the same question.
- **Only `check`, only cold.** A load cache hit skips booking, which is what this measures; hledger
  has no load cache. hledger's command is `hledger check`: its default checks include `lots`,
  which runs the lot tracking and gain calculation (on this ledger about half of its time, against
  `hledger check -I`, which skips them), and print nothing, as `rledger check` and `bean-check` do.
  A report such as `hledger balance -N` does the same lot work plus a report, about 0.1 s more.
- **Checked, not only timed.** Every method must load without errors in every tool, and each must
  report the same balance as rustledger for every account and commodity: the realized gains depend
  on which lots each sale took (they differ between FIFO, LIFO and HIFO), so a wrong choice cannot
  pass. hledger is also checked sale by sale: every sale's realized gain must equal rustledger's.
  Anything else fails the job.
- **AVERAGE, rustledger and hledger.** Beancount 3 accepts `booking_method "AVERAGE"` but rejects
  every reduction under it ("AVERAGE method is not supported"). The run checks that this is the
  only error Beancount reports for that variant and records the cell as unsupported; any other
  error, or Beancount passing, is handled as for the other methods. hledger's AVERAGE keeps one
  running average cost per account pool, recalculated at each buy; rustledger's (Beancount's
  design) merges the pool into one lot at its average cost at each sale. A sale at the average
  leaves the average unchanged, so both charge every sale the pool's total cost over the units
  held, and every sale's gain agrees to the cent. The two differ in what they record: beancount's
  interpolation books each gain rounded to the cent, while hledger books the exact gain and only
  shows it rounded (hledger manual, [Gains](https://hledger.org/hledger.html#gains): "hledger then
  uses the exact calculated gain"). The average is a non-terminating decimal, so the gain account's
  total differs by the sum of the sub-cent remainders (0.34 USD over 4,504 sales at 10K). For
  AVERAGE the check therefore compares each of hledger's gains rounded to the cent, and the gain
  account as their sum; every other method's gains are whole cents in both tools and are compared
  exactly.
- **10K transactions.** Beancount takes about 1.7 seconds a method there (about 65 seconds at 100K,
  where the open lots grow tenfold), and hledger 1-2 seconds, so the five methods with their
  repeated runs fit in the nightly in about three minutes; and 10K already gives every sale
  hundreds of lots to choose from.

### Apps and versions

Every version is pinned in
[`install-tools.sh`](https://github.com/rustledger/rustledger/blob/main/.github/bench/install-tools.sh)
and recorded in each run's history entry and on the charts:

| App | Version | Installed as |
|---|---|---|
| rustledger | the commit under test | built as the release ships it (below) |
| Tackler | 26.10.1 | `cargo install tackler --locked` |
| Ledger | 3.4.1 | built from the release tag, CMake `Release` |
| hledger | 2.0 | the release binary |
| Beancount 3 | 3.2.3, with beanquery 0.2.0 | `pip install` into a virtualenv, Python 3.11 |
| hyperfine | 1.21.0 | the release binary |

**rustledger's build.** The benchmark times the binary users download, not a plainer local build:
the workflow's `build` job runs the release's own recipe,
[`scripts/pgo-build.sh`](https://github.com/rustledger/rustledger/blob/main/scripts/pgo-build.sh),
which `release-build.yml` also runs to make the x86_64 Linux release binary:

| Setting | Value |
|---|---|
| Cargo profile | `release-linux`: fat LTO, `codegen-units = 1`, stripped; the optimized build goes through [`cargo-zigbuild`](https://github.com/rust-cross/cargo-zigbuild) against glibc 2.28, so the binary runs on older distributions (macOS PGO builds use `release`, thin LTO, since fat LTO crashed Apple's linker) |
| Features | `--no-default-features --features mimalloc`: the `mimalloc` allocator; no `python-plugin-wasm`, which only adds the WASM plugin runtime that the benchmark's ledgers never load |
| PGO | yes: an instrumented build, trained by [`scripts/pgo-train.sh`](https://github.com/rustledger/rustledger/blob/main/scripts/pgo-train.sh) (`check` cold and warm, `report balances` and `register`, three BQL queries and `format`, on three generated 10K-transaction ledgers: plain, lot-heavy FIFO and a beancount-native mix), then rebuilt with the profile |
| Packages | the workspace's default members, as the release builds them |

Each run records this as `rustledger_build` in its history entry, and the charts' versions line
shows it after the commit. Runs before 2026-12 timed `cargo build --release -p rustledger
--no-default-features`: no mimalloc and no PGO, slower than the release binary.

Beancount 2 (2.3.6) was compared until 2026-12 and then dropped; history entries from before then
still hold its numbers, which nothing draws any more.

hledger's page measured hledger 1.52 and 1.99.5, Ledger 3.4.1, Beancount 2.3.6 and 3.2.3, rustledger
0.24.0 and Tackler 26.10.1. Downloads are pinned by SHA-256; Python packages by version.

### Commands

| Report | rustledger | Beancount 3 | Ledger | hledger | Tackler |
|---|---|---|---|---|---|
| flat balance | `rledger report FILE balances` | `bean-query FILE 'select account, sum(position) group by account'` | `ledger balance --flat` | `hledger balance` | `tackler --reports balance` (`type = "flat"`) |
| print | `rledger report FILE journal` | `bean-query FILE print` | `ledger print` | `hledger print` | `tackler --exports identity` |
| register | `rledger report FILE register` | `bean-query FILE journal` | `ledger register` | `hledger register` | `tackler --reports register` |
| check | `rledger check FILE` | `bean-check FILE` | `ledger source` | `hledger check` | `tackler` (no reports or exports) |
| check, booking ledger | `rledger check FILE` | `bean-check FILE` | | `hledger check` (its default `lots` check books every sale) | |

- Each app reads only its arguments: `ledger --args-only` (no `~/.ledgerrc`), `hledger -n` (no
  `hledger.conf`).
- On the booking ledger `hledger check` is the closest analogue of `rledger check` and
  `bean-check`: it books every lot and computes every gain (hledger 2's default `lots` check;
  `-I` would skip it, and halves the time) and prints nothing. See
  [A booking-method ledger](#a-booking-method-ledger).
- Ledger's check is `ledger -f FILE source`, which parses the journal and checks it for errors
  (an unbalanced transaction, a failed balance assertion), exits non-zero on one and prints
  nothing when the file is clean, as hledger's page also times it.
- rustledger has a register (`rledger report FILE register`, a journal with running balances),
  which hledger's page, written against rustledger 0.24.0, says it lacks.
- Ledger's `balance --flat` lists each account's subaccount-inclusive total; the others list each
  account's own balance.
- Tackler's register shows a running balance per account in one commodity, much less to render
  than the others' running totals in every commodity, and its print is an export to a file.

### Cold and warm

rustledger and Beancount keep an on-disk cache of the parsed file, so each is timed twice:

- **cold** (first run after a change): `BEANCOUNT_DISABLE_LOAD_CACHE=1`, Beancount's variable,
  which rustledger honors too, and no cache file, so every run parses the whole file;
- **warm** (`(cached)` rows): the app's own cache written first, then proven hit after the timed
  runs. Beancount only writes its cache for loads over a second, so the benchmark writes it
  through Beancount's own loader beforehand.

Ledger, hledger and Tackler have no load cache, so they have one row. (hledger's page also times
hledger's and Ledger's interactive repl, which keeps the journal in memory between reports; this
benchmark does not.) A cache only helps while the files are unchanged: the next run after any edit
is a cold one.

### Timing and memory

- Each cell first runs once under a watchdog that kills it after 5 minutes of wall clock or 10 GB
  of resident memory, as hledger's page does; a killed run is reported as "killed", not as a
  failure. That run's peak resident set size (GNU `time`'s "Maximum resident set size") is the
  memory figure.
- Then [hyperfine](https://github.com/sharkdp/hyperfine) times it again as many times as fit in
  15 seconds (up to 10 at 10K, 2 at 100K), and the time shown is the mean. Where fewer than two
  more runs fit, and at 1M, the time is that single first run (marked ¹ in the tables).
- Output goes to `/dev/null` (Tackler's export to a file).

### Checking the outputs

hledger's page notes it did not check the outputs. Here every run normalizes each app's flat
balance to (account, commodity, amount), each account's own balance (Ledger's inclusive totals are
differenced), maps the beancount names back, and compares every row exactly with hledger's, at 10K
and 100K. Any disagreement fails the run, so a published number is always for a correct report.
The comparison reads exact numbers: Beancount's and rustledger's balance reports round each amount
to the commodity's display precision (Beancount's display context, so `-637.31 HH` shows as
`-637`), so for them the check runs the BQL query
`select account, currency, str(sum(number)) group by account, currency` instead.

### Hardware

GitHub's standard `ubuntu-latest` hosted runner for public repositories: a shared virtual machine
with 4 vCPUs, 16 GB of RAM (about 15.5 GB visible) and a 14 GB SSD, running Ubuntu 26.04. The CPU
model varies from run to run (runs have got an AMD EPYC 7763, an AMD EPYC 9V45 and an Intel Xeon 6975P-C), and each
run records the one it got. The reports are single-threaded in every app but rustledger, which parses a file of 128 KiB or
more on up to 4 threads (`RLEDGER_PARALLEL_PARSE=0` turns it off), so the shared machine's noise matters more than the
vCPU count. Expect a recent laptop to be faster: hledger's page measured on an Apple M5 Pro.

### Charts

The publish job draws every chart as plain SVG
([`charts_svg.py`](https://github.com/rustledger/rustledger/blob/main/.github/bench/charts_svg.py),
from the latest run at each size), each in a light and a dark variant (`NAME-light.svg`,
`NAME-dark.svg`, picked by the reader's color scheme) with a PNG fallback (`NAME.png`, the light
one), on the `benchmarks` branch:

| Chart | Shows |
|---|---|
| `commands-chart` | `check`, `balance` and `register` at 100K side by side, one row of dots per app |
| `booking-chart` | `check` on the booking ledger, a group of rows per method, one row (and dot) per app |
| `throughput-chart`, `memory-chart` | transactions per second and peak memory against size, log-log |

- **The title states the result**, computed from the data on every render: how much faster
  rustledger is than the fastest other app and than Beancount 3 (a range over the commands or
  booking methods where both have a first-run time), or, on the throughput chart, rustledger's rate
  at the largest size against theirs. The line below it says what was measured.
- **One series is highlighted.** rustledger is drawn in an orange accent, every other app in one
  gray; the row labels say which app is which, and color only says "this is rustledger".
- **Dots, not bars.** A time axis spanning four decades has to be logarithmic, and a log axis has no
  zero, so a bar's length would mean nothing (a bar to 32 ms would look a third as long as one to
  1.8 s). Each time is a dot. On the command chart an app with a load cache is a dumbbell: a hollow
  dot for the cold first run joined by a thin line to a solid dot for the warm run; an app without
  one is a single hollow dot. Two dots closer than a dot's radius are nudged apart vertically,
  never horizontally. The booking chart gives every app its own row within each method, so two
  apps with close times never share a label, and joins each other app's dot to rustledger's time
  for that method with a faint line, to show the gap.
- **Values next to their dots**: the smaller of a row's two to its left, the larger (or a lone
  dot's) to its right,
  followed by the multiplier (the app's time over rustledger's for the same command or method).
  The time axis is fitted so that every dot and label is inside it.
- **One log time axis** shared by every panel, rows aligned across panels, no second axis;
  hairline gridlines at each decade, and at 2 and 5 where an axis spans fewer than three.
- **Lines are named at their ends** on the throughput and memory charts, so they need no legend.
- **Each image ends with one footer line:** rustledger's commit and build, the date, the runner and
  the other apps' versions.

The colors were checked with a palette validator (lightness band, color-vision-deficiency
separation, normal-vision separation, contrast) against both backgrounds, `#ffffff` and GitHub's
dark `#0d1117`: the accent against the gray as a pair
that must be told apart. All of them pass but one expected result: the gray fails the chroma
floor (it is meant to be gray). Cold and warm are told apart by shape (hollow or solid), not by a
tint. Text uses the text colors, never a series color.

To look at a chart change before it runs, draw the charts from the published history (needs
`rsvg-convert` for `--png`):

```bash
git show origin/benchmarks:.github/badges/bench-history.json > bench-history.json
python3 .github/bench/render_charts.py render --history bench-history.json --out charts --png
```

## Caveats

- **Wall clock on shared runners varies by about ±15%** from run to run. Differences smaller than
  that mean nothing; the ordering and the scaling are what to read.
- **The apps do different amounts of work.** Beancount and rustledger book, interpolate, check
  every transaction and balance assertion, and run plugins; Tackler's journal format and data
  model are deliberately small, with few inference rules, so it has less to parse, infer and
  check. hledger and Ledger sit in between, in different ways.
- **The inputs differ slightly.** rustledger and Beancount also read 1000 `open` directives and one
  price per transaction; Tackler's file has no prices; Ledger and hledger read the journal
  itself.
- **The journal has one shape** (simple two-posting transactions, many commodities and accounts,
  costs, prices), which flatters some parsers' fast paths. rustledger's is one of them: it
  converts a clean transaction, price or balance without building its syntax tree
  ([ADR-0012](adr/0012-treeless-loader-parse.md)), which covers 99% of this journal's entries
  and about 83% of the real ledgers in its compatibility corpus. The native shape shows
  rustledger and Beancount on a ledger built from beancount's own features.
- **A cache only helps on unchanged files.** The cold rows are the time after every edit.
- **Times are for one report per process,** startup included.
- **The booking ledger is synthetic and small.** At 10K transactions rustledger's `check` takes tens
  of milliseconds, so its process startup is a visible part of its time; Beancount's is not.

## Regression testing

These wall-clock numbers are not what guards rustledger's performance. Regressions are gated on
deterministic instruction counts (cachegrind) over a suite of workloads, on every pull request and
nightly: see [Benchmarking](../development/benchmarking.md#7-instruction-counts-deterministic) and
[`scripts/instr-bench.py`](https://github.com/rustledger/rustledger/blob/main/scripts/instr-bench.py).
A 1% change there is real; here it is noise.

## Reproducing

Every step is in the repository: the workflow is
[`.github/workflows/bench.yml`](https://github.com/rustledger/rustledger/blob/main/.github/workflows/bench.yml),
the runner [`.github/bench/run_bench.py`](https://github.com/rustledger/rustledger/blob/main/.github/bench/run_bench.py)
(its header documents each step), and the tool installs
[`.github/bench/install-tools.sh`](https://github.com/rustledger/rustledger/blob/main/.github/bench/install-tools.sh).
With the tools installed:

```bash
cargo install cargo-pgo --locked && rustup component add llvm-tools-preview
scripts/pgo-build.sh   # the release build; prints the binary's path last
python3 .github/bench/run_bench.py --work ~/bench --out results.json \
  --sizes 10000 --native-sizes 10000 --rledger target/x86_64-unknown-linux-gnu/release/rledger \
  --rledger-build "release + mimalloc + PGO, as shipped" \
  --booking-size 10000 --bc3 path/to/beancount3-venv/bin
python3 .github/bench/render_charts.py update --badges ~/bench/badges --png results.json
```

Each nightly run's tables are also in its workflow summary, and the latest at every size in
[`performance-tables.md`](https://github.com/rustledger/rustledger/blob/benchmarks/.github/badges/performance-tables.md)
on the `benchmarks` branch.
