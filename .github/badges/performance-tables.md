Measured 2026-12-05, 2026-12-07 on `ubuntu26 20261129.15.1` (AMD EPYC 9V45 96-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 30 MB | 0.07s, 113 MB | 0.42s¹, 873 MB |
| rustledger | 0.02s, 54 MB | 0.14s, 145 MB | 0.78s¹, 844 MB |
| Tackler | 0.04s, 43 MB | 0.23s, 153 MB | 1.2s¹, 1.1 GB |
| hledger | 0.50s, 120 MB | 3.6s, 510 MB | 26s¹, 5.2 GB |
| Ledger | 0.60s, 48 MB | 62s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.91s, 78 MB | 7.1s, 519 MB | 71s¹, 4.7 GB |
| Beancount 3 | 1.5s, 70 MB | 15s¹, 368 MB | 103s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.07s, 114 MB | 0.40s¹, 871 MB |
| rustledger | 0.02s, 52 MB | 0.13s, 145 MB | 0.79s¹, 848 MB |
| Tackler | 0.03s, 37 MB | 0.29s, 152 MB | 1.7s¹, 1.1 GB |
| hledger | 0.57s, 117 MB | 5.6s, 542 MB | 33s¹, 5.2 GB |
| Beancount 3 (cached) | 1.2s, 78 MB | 12s¹, 518 MB | 100s¹, 4.7 GB |
| Beancount 3 | 1.9s, 69 MB | 19s¹, 390 MB | 126s¹, 3.5 GB |
| Ledger | 6.1s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.10s, 112 MB | 0.56s¹, 873 MB |
| rustledger | 0.02s, 52 MB | 0.16s, 145 MB | 0.96s¹, 813 MB |
| Tackler | 0.05s, 38 MB | 0.43s, 153 MB | 2.5s¹, 1.1 GB |
| hledger | 2.4s, 139 MB | 23s¹, 509 MB | 119s¹, 6.0 GB |
| Beancount 3 (cached) | 5.1s, 99 MB | 53s¹, 700 MB | killed cold |
| Beancount 3 | 5.7s, 100 MB | 58s¹, 709 MB | killed, over 5 min |
| Ledger | 17s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.06s, 112 MB | 0.30s¹, 871 MB |
| rustledger | 0.02s, 52 MB | 0.12s, 145 MB | 0.71s¹, 859 MB |
| Tackler | 0.02s, 37 MB | 0.19s, 152 MB | 1.1s¹, 1.1 GB |
| Ledger | 0.12s, 38 MB | 1.4s, 298 MB |  |
| Beancount 3 (cached) | 0.28s, 71 MB | 3.1s, 511 MB | 34s¹, 4.6 GB |
| hledger | 0.29s, 99 MB | 3.0s, 505 MB | 21s¹, 5.2 GB |
| Beancount 3 | 1.1s, 60 MB | 12s¹, 360 MB | 92s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 508k | 727k | 1.28M |
| Tackler | 223k | 432k | 826k |
| Ledger | 17k | 2k | killed |
| hledger | 20k | 28k | 39k |
| Beancount 3 | 7k | 7k | 10k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.04s, 48 MB | 2.5s, 66 MB | 69x | 2.6s, 162 MB | 74x | Beancount 3: pass, hledger: pass |
| FIFO | 0.03s, 48 MB | 2.2s, 60 MB | 71x | 1.5s, 137 MB | 48x | Beancount 3: pass, hledger: pass |
| LIFO | 0.03s, 45 MB | 2.3s, 60 MB | 78x | 1.5s, 137 MB | 49x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 48 MB | 2.2s, 60 MB | 70x | 1.6s, 137 MB | 50x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.04s, 44 MB | not supported |  | 2.7s, 384 MB | 64x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.09s, 162 MB |
| rustledger | 0.03s, 51 MB | 0.14s, 178 MB |
| Beancount 3 (cached) | 0.70s, 87 MB | 7.9s¹, 574 MB |
| Beancount 3 | 1.7s, 72 MB | 20s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.10s, 162 MB |
| rustledger | 0.03s, 54 MB | 0.15s, 182 MB |
| Beancount 3 (cached) | 0.30s, 80 MB | 4.0s, 566 MB |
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
