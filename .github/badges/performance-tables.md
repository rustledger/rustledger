Measured 2026-12-05 on `ubuntu26 20261129.15.1` (AMD EPYC 9V45 96-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 30 MB | 0.04s, 111 MB | 0.42s¹, 873 MB |
| rustledger | 0.01s, 54 MB | 0.08s, 145 MB | 0.78s¹, 844 MB |
| Tackler | 0.03s, 43 MB | 0.14s, 152 MB | 1.2s¹, 1.1 GB |
| Ledger | 0.26s, 48 MB | 24s¹, 352 MB | killed, over 5 min |
| hledger | 0.28s, 120 MB | 2.2s, 510 MB | 26s¹, 5.2 GB |
| Beancount 3 (cached) | 0.66s, 78 MB | 7.0s, 519 MB | 71s¹, 4.7 GB |
| Beancount 3 | 0.82s, 69 MB | 10.0s¹, 368 MB | 103s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 112 MB | 0.40s¹, 871 MB |
| rustledger | 0.01s, 52 MB | 0.08s, 145 MB | 0.79s¹, 848 MB |
| Tackler | 0.02s, 36 MB | 0.17s, 152 MB | 1.7s¹, 1.1 GB |
| hledger | 0.30s, 117 MB | 3.0s, 542 MB | 33s¹, 5.2 GB |
| Beancount 3 (cached) | 0.73s, 78 MB | 9.7s¹, 519 MB | 100s¹, 4.7 GB |
| Beancount 3 | 1.0s, 70 MB | 13s¹, 390 MB | 126s¹, 3.5 GB |
| Ledger | 3.4s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 27 MB | 0.05s, 113 MB | 0.56s¹, 873 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 145 MB | 0.96s¹, 813 MB |
| Tackler | 0.03s, 39 MB | 0.26s, 152 MB | 2.5s¹, 1.1 GB |
| hledger | 1.2s, 139 MB | 11s¹, 509 MB | 119s¹, 6.0 GB |
| Beancount 3 (cached) | 2.9s, 99 MB | 33s¹, 699 MB | killed cold |
| Beancount 3 | 3.0s, 100 MB | 32s¹, 709 MB | killed, over 5 min |
| Ledger | 9.7s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.03s, 112 MB | 0.30s¹, 871 MB |
| rustledger | <0.01s, 52 MB | 0.07s, 145 MB | 0.71s¹, 859 MB |
| Tackler | 0.01s, 36 MB | 0.11s, 153 MB | 1.1s¹, 1.1 GB |
| hledger | 0.15s, 99 MB | 1.8s, 505 MB | 21s¹, 5.2 GB |
| Beancount 3 (cached) | 0.19s, 70 MB | 3.2s, 511 MB | 34s¹, 4.6 GB |
| Beancount 3 | 0.52s, 60 MB | 7.7s¹, 360 MB | 92s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 826k | 1.27M | 1.28M |
| Tackler | 372k | 729k | 826k |
| Ledger | 38k | 4k | killed |
| hledger | 36k | 45k | 39k |
| Beancount 3 | 12k | 10k | 10k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | balances agree |
|---|---:|---:|---:|---|
| STRICT | 0.02s, 48 MB | 1.3s, 66 MB | 52x | pass |
| FIFO | 0.02s, 45 MB | 1.1s, 60 MB | 53x | pass |
| LIFO | 0.02s, 45 MB | 1.2s, 60 MB | 58x | pass |
| HIFO | 0.02s, 46 MB | 1.2s, 60 MB | 52x | pass |
| AVERAGE | 0.03s, 42 MB | not supported |  | not run: beancount unsupported |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | <0.01s, 35 MB | 0.09s, 162 MB |
| rustledger | 0.02s, 51 MB | 0.14s, 178 MB |
| Beancount 3 (cached) | 0.43s, 87 MB | 7.9s¹, 574 MB |
| Beancount 3 | 0.92s, 72 MB | 20s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.10s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.15s, 182 MB |
| Beancount 3 (cached) | 0.20s, 80 MB | 4.0s, 566 MB |
| Beancount 3 | 0.73s, 64 MB | 18s¹, 419 MB |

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
- rustledger_build: `release-linux (fat LTO) + mimalloc + PGO, as shipped`
- rustledger_commit: `337b6d3030b0`
- rustledger_release: ``
- tackler: `tackler 26.10.1`
