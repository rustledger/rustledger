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
rustledger against Beancount 3 only, times each [booking method](#a-booking-method-ledger) on a
ledger built to make lot matching do real work.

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
  <img alt="check on a 10K-transaction lot-heavy ledger once per booking method (STRICT, FIFO, LIFO, HIFO, AVERAGE), first run, a dot plot on a log time axis with one row per method: a rustledger dot and a Beancount 3 dot joined by a line, each labeled with its time and Beancount's as a multiple of rustledger's; the title states the speedup range" src="https://raw.githubusercontent.com/rustledger/rustledger/benchmarks/.github/badges/booking-chart.png" width="100%">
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

Measured 2026-12-01 ([10K and 100K](https://github.com/rustledger/rustledger/actions/runs/46590607940/job/142447243850),
[1M and the native shape at 100K](https://github.com/rustledger/rustledger/actions/runs/46590607940/job/142447243630)) on
GitHub's `ubuntu-latest` runner (Ubuntu 26.04, AMD EPYC 7763, 4 vCPUs, 16 GB), at rustledger commit
`d21206b`. Each cell is seconds and peak memory. Times are the hyperfine mean, or a single run where
marked ¹ (every 1M cell, as on hledger's page). "(cached)" rows are warm runs, each a hit on the app's
own load cache; rows are sorted by the 10K time, fastest first. "killed" is a run stopped at the
5-minute or 10 GB cap, and "killed cold" a cached run not attempted because the first run was killed.
The latest numbers are in each run's job summary.

### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| Tackler | 0.04s, 43 MB | 0.23s, 152 MB | 2.0s¹, 1.1 GB |
| rustledger (cached) | 0.05s, 22 MB | 0.32s, 111 MB | 3.1s¹, 1.0 GB |
| rustledger | 0.11s, 32 MB | 0.98s, 246 MB | 11s¹, 2.3 GB |
| hledger | 0.47s, 110 MB | 3.5s, 506 MB | 37s¹, 5.2 GB |
| ledger | 0.58s, 48 MB | 53s¹, 352 MB | killed, over 5 min |
| beancount 3 (cached) | 0.78s, 78 MB | 6.9s, 518 MB | 64s¹, 4.7 GB |
| beancount 3 | 1.5s, 70 MB | 14s¹, 368 MB | 139s¹, 3.2 GB |

### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| Tackler | 0.03s, 36 MB | 0.29s, 152 MB | 2.8s¹, 1.1 GB |
| rustledger (cached) | 0.07s, 22 MB | 0.65s, 111 MB | 6.7s¹, 1.0 GB |
| rustledger | 0.13s, 32 MB | 1.3s, 246 MB | 15s¹, 2.3 GB |
| hledger | 0.55s, 106 MB | 5.7s, 539 MB | 56s¹, 5.2 GB |
| beancount 3 (cached) | 1.0s, 78 MB | 11s¹, 519 MB | 109s¹, 4.7 GB |
| beancount 3 | 1.7s, 69 MB | 19s¹, 390 MB | 183s¹, 3.5 GB |
| ledger | 5.9s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| Tackler | 0.05s, 39 MB | 0.43s, 153 MB | 4.3s¹, 1.1 GB |
| rustledger (cached) | 0.13s, 23 MB | 1.3s, 153 MB | 14s¹, 1.5 GB |
| rustledger | 0.19s, 32 MB | 2.2s, 246 MB | 27s¹, 2.3 GB |
| hledger | 3.1s, 138 MB | 30s¹, 505 MB | 296s¹, 5.9 GB |
| beancount 3 (cached) | 5.1s, 99 MB | 53s¹, 700 MB | killed cold |
| beancount 3 | 5.5s, 100 MB | 58s¹, 709 MB | killed, over 5 min |
| ledger | 16s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

### Check

Validate the file and report nothing. Ledger has none (see [Commands](#commands)).

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| Tackler | 0.02s, 36 MB | 0.19s, 152 MB | 1.9s¹, 1.1 GB |
| rustledger (cached) | 0.04s, 23 MB | 0.32s, 111 MB | 3.3s¹, 1.0 GB |
| rustledger | 0.09s, 33 MB | 1.00s, 246 MB | 11s¹, 2.3 GB |
| beancount 3 (cached) | 0.26s, 70 MB | 3.0s, 511 MB | 29s¹, 4.6 GB |
| hledger | 0.28s, 93 MB | 2.9s, 500 MB | 31s¹, 5.2 GB |
| beancount 3 | 1.0s, 60 MB | 12s¹, 360 MB | 121s¹, 3.2 GB |

### Throughput, first run

Transactions per second from the flat balance table, first run (cold), as on hledger's page.

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 90k | 102k | 90k |
| Tackler | 227k | 431k | 490k |
| ledger | 17k | 2k | killed |
| hledger | 21k | 28k | 27k |
| beancount 3 | 7k | 7k | 7k |

### Beancount-native shape

rustledger and Beancount only, on `gen-profile-workload.py native` (lots, metadata, balance assertions, prices), which has more work per transaction than hledger's journals: booking lots and checking assertions. 10K nightly, 100K weekly.

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.04s, 23 MB | 0.43s, 164 MB |
| rustledger | 0.11s, 41 MB | 1.3s, 323 MB |
| beancount 3 (cached) | 0.71s, 87 MB | 7.3s, 574 MB |
| beancount 3 | 1.7s, 72 MB | 31s¹, 426 MB |

Check:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.04s, 23 MB | 0.45s, 164 MB |
| rustledger | 0.11s, 42 MB | 1.3s, 324 MB |
| beancount 3 (cached) | 0.29s, 80 MB | 3.6s, 566 MB |
| beancount 3 | 1.4s, 64 MB | 29s¹, 419 MB |

### Commentary

- **rustledger's first run handles about 90-100K transactions a second at every size.** On the flat
  balance that is 3.4-4.3x hledger (0.98s against 3.5s at 100K, 11s against 37s at 1M; measured on the
  1.99.6 preview, and 2.0 times the same, 3.46s against 3.54s for the 100K balance) and
  11-14x Beancount. Its cache makes a repeated run 2-3.5x faster again.
- **Tackler is the fastest,** about 3-6x rustledger's first run, and ahead of its cached run too (2.0s
  against 3.1s for a 1M balance). From 100K up it uses the least memory of any first run (rustledger's
  cached runs use a little less). It also does the least work: see [Caveats](#caveats).
- **Ledger grows superlinearly** on these journals, as hledger's page found: its balance takes 0.58s
  at 10K, 53s at 100K and is killed at 1M; its print and register need 3.8 GB at 10K and are killed
  over 10 GB at 100K.
- **hledger and Beancount scale linearly.** hledger's register is its slowest report (296s at 1M,
  just under the cap); Beancount's register is killed at 1M.
- **Memory at 1M:** Tackler 1.1 GB, rustledger 2.3 GB (1.0 GB cached), Beancount 3.2 GB (4.7 GB
  cached: loading its pickle costs more than parsing), hledger 5.2 GB.
- **On the beancount-native shape** rustledger's first run is 12-24x faster than Beancount's (1.3s
  against 31s for a 100K balance), and cached 7-18x.
- **Every app agrees on every balance:** the cross-check below passes for all five at 10K and 100K.

### Cross-check

Each app's flat balance against hledger's, row by row (see [Checking the outputs](#checking-the-outputs)). A row is one account and commodity with a nonzero balance.

| size | result | rustledger | Tackler | ledger | hledger | beancount 3 |
|---|---|---|---|---|---|---|
| 10K | pass | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows |
| 100K | pass | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows |

### Booking methods

`check` on the [booking ledger](#a-booking-method-ledger) at 10K transactions, cold, once per
method. Measured 2026-12-03 ([run](https://github.com/rustledger/rustledger/actions/runs/47047297840))
on the same runner, rustledger built as shipped. Both tools report the same balance for every
account in every method they both run.

| method | rustledger | Beancount 3 | Beancount / rustledger |
|---|---:|---:|---:|
| STRICT | 0.11s, 72 MB | 2.4s, 66 MB | 22x |
| FIFO | 0.04s, 72 MB | 2.1s, 60 MB | 51x |
| LIFO | 0.04s, 76 MB | 2.3s, 60 MB | 56x |
| HIFO | 0.04s, 78 MB | 2.1s, 60 MB | 51x |
| AVERAGE | 0.10s, 68 MB | not implemented | |

rustledger takes about 2.5x as long on STRICT (whose file is about 10% longer: every sale names
each lot it takes, `{COST USD, DATE}`) and on AVERAGE as on the other three methods.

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

- **Only rustledger and Beancount 3.** Tackler has no lots or cost basis to book, and Ledger and
  hledger handle lots differently (neither has a `booking_method`), so the same ledger would not
  ask them the same question.
- **Only `check`, only cold.** A load cache hit skips booking, which is what this measures.
- **Checked, not only timed.** Every method must load without errors in both tools, and both must
  report the same balance for every account and commodity: the realized gains depend on which lots
  each sale took (they differ between FIFO, LIFO and HIFO), so a wrong choice cannot pass.
  Anything else fails the job.
- **AVERAGE is rustledger's alone.** Beancount 3 accepts `booking_method "AVERAGE"` but rejects
  every reduction under it ("AVERAGE method is not supported"). The run checks that this is the
  only error Beancount reports for that variant and records the cell as unsupported; any other
  error, or Beancount passing, is handled as for the other methods.
- **10K transactions.** Beancount takes about 1.7 seconds a method there (about 65 seconds at 100K,
  where the open lots grow tenfold), so the five methods with their repeated runs fit in the
  nightly in about 90 seconds; and 10K already gives every sale hundreds of lots to choose from.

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
--no-default-features`: no mimalloc and no PGO, slower than the release binary (the
[Results](#results) above are from such a run until the next nightly replaces them).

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
| check | `rledger check FILE` | `bean-check FILE` | none | `hledger check` | `tackler` (no reports or exports) |

- Each app reads only its arguments: `ledger --args-only` (no `~/.ledgerrc`), `hledger -n` (no
  `hledger.conf`).
- Ledger has no command that validates a journal and reports nothing. The old chart timed
  `ledger accounts` there, which only lists accounts, so Ledger has no check row. (hledger's page
  times `ledger source`.)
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
model varies from run to run (these runs got an AMD EPYC 7763 and an Intel Xeon 6975P-C), and each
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
| `booking-chart` | `check` on the booking ledger, one row per method, a rustledger dot and a Beancount 3 dot |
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
  never horizontally. The booking chart joins each method's rustledger and Beancount 3 dots with a
  faint line, to show the gap.
- **Values next to their dots**: the smaller of a row's two to its left, the larger to its right,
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
