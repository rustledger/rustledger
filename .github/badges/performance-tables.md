Measured 2026-12-05, 2026-12-06, on release v0.25.0, on `ubuntu26 20261129.15.1` (AMD EPYC 9V45 96-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 30 MB | 0.07s, 113 MB | 0.42s¹, 873 MB |
| rustledger | 0.02s, 54 MB | 0.14s, 147 MB | 0.78s¹, 844 MB |
| Tackler | 0.04s, 42 MB | 0.23s, 152 MB | 1.2s¹, 1.1 GB |
| hledger | 0.47s, 120 MB | 3.5s, 510 MB | 26s¹, 5.2 GB |
| Ledger | 0.57s, 48 MB | 57s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.89s, 78 MB | 6.9s, 519 MB | 71s¹, 4.7 GB |
| Beancount 3 | 1.4s, 70 MB | 15s¹, 368 MB | 103s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.06s, 112 MB | 0.40s¹, 871 MB |
| rustledger | 0.02s, 52 MB | 0.16s, 142 MB | 0.79s¹, 848 MB |
| Tackler | 0.03s, 36 MB | 0.29s, 152 MB | 1.7s¹, 1.1 GB |
| hledger | 0.55s, 117 MB | 5.5s, 542 MB | 33s¹, 5.2 GB |
| Beancount 3 (cached) | 1.1s, 78 MB | 11s¹, 519 MB | 100s¹, 4.7 GB |
| Beancount 3 | 1.8s, 69 MB | 19s¹, 390 MB | 126s¹, 3.5 GB |
| Ledger | 5.8s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.09s, 112 MB | 0.56s¹, 873 MB |
| rustledger | 0.02s, 52 MB | 0.20s, 143 MB | 0.96s¹, 813 MB |
| Tackler | 0.05s, 38 MB | 0.42s, 152 MB | 2.5s¹, 1.1 GB |
| hledger | 2.3s, 139 MB | 23s¹, 509 MB | 119s¹, 6.0 GB |
| Beancount 3 (cached) | 5.2s, 99 MB | 52s¹, 700 MB | killed cold |
| Beancount 3 | 5.5s, 100 MB | 57s¹, 709 MB | killed, over 5 min |
| Ledger | 16s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 114 MB | 0.30s¹, 871 MB |
| rustledger | 0.02s, 52 MB | 0.12s, 143 MB | 0.71s¹, 859 MB |
| Tackler | 0.02s, 37 MB | 0.19s, 152 MB | 1.1s¹, 1.1 GB |
| Beancount 3 (cached) | 0.27s, 71 MB | 3.0s, 511 MB | 34s¹, 4.6 GB |
| hledger | 0.27s, 99 MB | 3.0s, 505 MB | 21s¹, 5.2 GB |
| Beancount 3 | 1.0s, 60 MB | 12s¹, 360 MB | 92s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 543k | 727k | 1.28M |
| Tackler | 228k | 430k | 826k |
| Ledger | 18k | 2k | killed |
| hledger | 21k | 28k | 39k |
| Beancount 3 | 7k | 7k | 10k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | balances agree |
|---|---:|---:|---:|---|
| STRICT | 0.03s, 48 MB | 2.5s, 66 MB | 72x | pass |
| FIFO | 0.03s, 45 MB | 2.1s, 60 MB | 71x | pass |
| LIFO | 0.03s, 48 MB | 2.3s, 60 MB | 77x | pass |
| HIFO | 0.03s, 48 MB | 2.2s, 60 MB | 69x | pass |
| AVERAGE | 0.04s, 45 MB | not supported |  | not run: beancount unsupported |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.09s, 162 MB |
| rustledger | 0.02s, 52 MB | 0.14s, 178 MB |
| Beancount 3 (cached) | 0.68s, 87 MB | 7.9s¹, 574 MB |
| Beancount 3 | 1.7s, 72 MB | 20s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.10s, 162 MB |
| rustledger | 0.02s, 54 MB | 0.15s, 182 MB |
| Beancount 3 (cached) | 0.29s, 79 MB | 4.0s, 566 MB |
| Beancount 3 | 1.4s, 64 MB | 18s¹, 419 MB |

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
