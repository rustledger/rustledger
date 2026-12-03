Measured 2026-12-03 on `ubuntu26 20261129.15.1` (AMD EPYC 9V74 80-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.03s, 36 MB | 0.12s, 128 MB |
| Tackler | 0.04s, 43 MB | 0.18s, 152 MB |
| rustledger | 0.04s, 99 MB | 0.14s, 189 MB |
| hledger | 0.35s, 120 MB | 2.8s, 510 MB |
| Ledger | 0.37s, 47 MB | 33s¹, 352 MB |
| Beancount 3 (cached) | 0.77s, 78 MB | 6.9s, 519 MB |
| Beancount 3 | 1.0s, 69 MB | 12s¹, 368 MB |

#### Print

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.02s, 37 MB | 0.22s, 152 MB |
| rustledger (cached) | 0.06s, 34 MB | 0.51s, 125 MB |
| rustledger | 0.06s, 95 MB | 0.54s, 191 MB |
| hledger | 0.38s, 117 MB | 4.0s, 542 MB |
| Beancount 3 (cached) | 0.93s, 78 MB | 10s¹, 519 MB |
| Beancount 3 | 1.2s, 70 MB | 15s¹, 390 MB |
| Ledger | 4.5s, 3.8 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.04s, 39 MB | 0.34s, 153 MB |
| rustledger (cached) | 0.10s, 38 MB | 1.0s, 191 MB |
| rustledger | 0.11s, 85 MB | 1.1s, 239 MB |
| hledger | 1.6s, 139 MB | 15s¹, 509 MB |
| Beancount 3 (cached) | 4.0s, 99 MB | 41s¹, 700 MB |
| Beancount 3 | 4.0s, 100 MB | 43s¹, 709 MB |
| Ledger | 13s¹, 3.8 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | <0.01s, 37 MB | 0.07s, 125 MB |
| rustledger | 0.01s, 94 MB | 0.10s, 170 MB |
| Tackler | 0.02s, 36 MB | 0.15s, 153 MB |
| hledger | 0.20s, 99 MB | 2.3s, 505 MB |
| Beancount 3 (cached) | 0.24s, 71 MB | 3.0s, 511 MB |
| Beancount 3 | 0.74s, 60 MB | 9.4s¹, 360 MB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger | 261k | 695k |
| Tackler | 275k | 552k |
| Ledger | 27k | 3k |
| hledger | 29k | 36k |
| Beancount 3 | 10k | 9k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | balances agree |
|---|---:|---:|---:|---|
| STRICT | 0.09s, 80 MB | 1.8s, 66 MB | 20x | pass |
| FIFO | 0.03s, 80 MB | 1.6s, 60 MB | 47x | pass |
| LIFO | 0.03s, 74 MB | 1.7s, 60 MB | 50x | pass |
| HIFO | 0.03s, 70 MB | 1.6s, 60 MB | 46x | pass |
| AVERAGE | 0.08s, 73 MB | not supported |  | not run: beancount unsupported |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.02s, 39 MB |
| rustledger | 0.03s, 74 MB |
| Beancount 3 (cached) | 0.74s, 87 MB |
| Beancount 3 | 1.3s, 72 MB |

Check (validate, no report):

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.02s, 38 MB |
| rustledger | 0.02s, 78 MB |
| Beancount 3 (cached) | 0.26s, 80 MB |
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
- rustledger_commit: `fe13018cea4d`
- tackler: `tackler 26.10.1`
