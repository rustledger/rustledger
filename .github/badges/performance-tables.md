Measured 2026-12-04 on `ubuntu26 20261129.15.1` (AMD EPYC 9V74 80-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 41 MB | 0.11s, 130 MB |
| rustledger | 0.02s, 97 MB | 0.13s, 189 MB |
| Tackler | 0.04s, 42 MB | 0.18s, 152 MB |
| hledger | 0.36s, 120 MB | 2.8s, 510 MB |
| Ledger | 0.38s, 47 MB | 32s¹, 352 MB |
| Beancount 3 (cached) | 0.68s, 78 MB | 7.0s, 519 MB |
| Beancount 3 | 1.0s, 69 MB | 12s¹, 368 MB |

#### Print

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.14s, 125 MB |
| rustledger | 0.02s, 91 MB | 0.17s, 199 MB |
| Tackler | 0.02s, 37 MB | 0.22s, 153 MB |
| hledger | 0.38s, 117 MB | 4.0s, 542 MB |
| Beancount 3 (cached) | 0.77s, 78 MB | 10s¹, 519 MB |
| Beancount 3 | 1.2s, 70 MB | 15s¹, 390 MB |
| Ledger | 4.5s, 3.8 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.15s, 125 MB |
| rustledger | 0.02s, 87 MB | 0.18s, 195 MB |
| Tackler | 0.04s, 38 MB | 0.34s, 153 MB |
| hledger | 1.6s, 139 MB | 16s¹, 509 MB |
| Beancount 3 (cached) | 3.8s, 99 MB | 42s¹, 700 MB |
| Beancount 3 | 4.1s, 100 MB | 44s¹, 709 MB |
| Ledger | 13s¹, 3.8 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | <0.01s, 37 MB | 0.07s, 123 MB |
| rustledger | 0.01s, 96 MB | 0.10s, 192 MB |
| Tackler | 0.02s, 36 MB | 0.15s, 153 MB |
| hledger | 0.22s, 99 MB | 2.4s, 505 MB |
| Beancount 3 (cached) | 0.22s, 71 MB | 3.0s, 511 MB |
| Beancount 3 | 0.73s, 60 MB | 9.6s¹, 360 MB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger | 478k | 763k |
| Tackler | 275k | 548k |
| Ledger | 26k | 3k |
| hledger | 28k | 35k |
| Beancount 3 | 10k | 8k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | balances agree |
|---|---:|---:|---:|---|
| STRICT | 0.04s, 76 MB | 1.8s, 66 MB | 48x | pass |
| FIFO | 0.03s, 74 MB | 1.5s, 60 MB | 45x | pass |
| LIFO | 0.03s, 76 MB | 1.6s, 60 MB | 49x | pass |
| HIFO | 0.03s, 74 MB | 1.5s, 60 MB | 44x | pass |
| AVERAGE | 0.04s, 68 MB | not supported |  | not run: beancount unsupported |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.02s, 39 MB |
| rustledger | 0.03s, 77 MB |
| Beancount 3 (cached) | 0.72s, 87 MB |
| Beancount 3 | 1.4s, 72 MB |

Check (validate, no report):

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.02s, 38 MB |
| rustledger | 0.03s, 80 MB |
| Beancount 3 (cached) | 0.27s, 80 MB |
| Beancount 3 | 1.0s, 64 MB |

#### Flat balance cross-check (each tool against hledger)

| size | result | rustledger | Tackler | Ledger | hledger | Beancount 3 |
|---|---|---|---|---|---|---|
| 10K | pass | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows |
| 100K | pass | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows |

#### Versions

- beancount: `3.2.3`
- beanquery: `0.2.0`
- hledger: `hledger 2.0, linux-x86_64`
- hyperfine: `hyperfine 1.21.0`
- ledger: `Ledger 3.4.1-20251025, the command-line accounting tool`
- python: `Python 3.11.18`
- rustledger: `rledger 0.24.0`
- rustledger_build: `release + mimalloc + PGO, as shipped`
- rustledger_commit: `4decf2e00c76`
- tackler: `tackler 26.10.1`
