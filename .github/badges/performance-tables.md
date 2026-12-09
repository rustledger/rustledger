Measured 2026-12-05, 2026-12-09 on `ubuntu26 20261129.15.1` (AMD EPYC 9V45 96-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.02s, 30 MB | 0.09s, 109 MB | 0.42s¹, 873 MB |
| rustledger | 0.02s, 54 MB | 0.17s, 136 MB | 0.78s¹, 844 MB |
| Tackler | 0.04s, 42 MB | 0.24s, 152 MB | 1.2s¹, 1.1 GB |
| hledger | 0.43s, 120 MB | 3.1s, 510 MB | 26s¹, 5.2 GB |
| Ledger | 0.46s, 48 MB | 55s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.79s, 78 MB | 5.9s, 519 MB | 71s¹, 4.7 GB |
| Beancount 3 | 1.3s, 69 MB | 13s¹, 368 MB | 103s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.08s, 112 MB | 0.40s¹, 871 MB |
| rustledger | 0.02s, 52 MB | 0.16s, 136 MB | 0.79s¹, 848 MB |
| Tackler | 0.03s, 37 MB | 0.29s, 152 MB | 1.7s¹, 1.1 GB |
| hledger | 0.48s, 117 MB | 4.6s, 542 MB | 33s¹, 5.2 GB |
| Beancount 3 (cached) | 0.99s, 78 MB | 9.8s¹, 518 MB | 100s¹, 4.7 GB |
| Beancount 3 | 1.6s, 70 MB | 16s¹, 390 MB | 126s¹, 3.5 GB |
| Ledger | 5.0s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.11s, 112 MB | 0.56s¹, 873 MB |
| rustledger | 0.02s, 52 MB | 0.19s, 137 MB | 0.96s¹, 813 MB |
| Tackler | 0.05s, 38 MB | 0.41s, 153 MB | 2.5s¹, 1.1 GB |
| hledger | 2.0s, 139 MB | 19s¹, 509 MB | 119s¹, 6.0 GB |
| Beancount 3 (cached) | 4.6s, 99 MB | 46s¹, 700 MB | killed cold |
| Beancount 3 | 5.0s, 100 MB | 51s¹, 709 MB | killed, over 5 min |
| Ledger | 16s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.07s, 114 MB | 0.30s¹, 871 MB |
| rustledger | 0.02s, 52 MB | 0.14s, 136 MB | 0.71s¹, 859 MB |
| Tackler | 0.02s, 37 MB | 0.20s, 152 MB | 1.1s¹, 1.1 GB |
| Ledger | 0.11s, 38 MB | 1.3s, 298 MB |  |
| Beancount 3 (cached) | 0.24s, 71 MB | 2.6s, 511 MB | 34s¹, 4.6 GB |
| hledger | 0.25s, 99 MB | 2.5s, 505 MB | 21s¹, 5.2 GB |
| Beancount 3 | 0.91s, 60 MB | 11s¹, 360 MB | 92s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 439k | 590k | 1.28M |
| Tackler | 233k | 408k | 826k |
| Ledger | 22k | 2k | killed |
| hledger | 23k | 32k | 39k |
| Beancount 3 | 8k | 8k | 10k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.04s, 48 MB | 2.0s, 66 MB | 53x | 2.1s, 162 MB | 56x | Beancount 3: pass, hledger: pass |
| FIFO | 0.03s, 47 MB | 1.8s, 60 MB | 55x | 1.2s, 137 MB | 38x | Beancount 3: pass, hledger: pass |
| LIFO | 0.03s, 46 MB | 1.9s, 60 MB | 58x | 1.2s, 137 MB | 38x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 46 MB | 1.8s, 60 MB | 53x | 1.3s, 137 MB | 39x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.04s, 42 MB | not supported |  | 2.3s, 384 MB | 56x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.09s, 162 MB |
| rustledger | 0.03s, 51 MB | 0.14s, 178 MB |
| Beancount 3 (cached) | 0.68s, 87 MB | 7.9s¹, 574 MB |
| Beancount 3 | 1.5s, 72 MB | 20s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.10s, 162 MB |
| rustledger | 0.03s, 54 MB | 0.15s, 182 MB |
| Beancount 3 (cached) | 0.27s, 80 MB | 4.0s, 566 MB |
| Beancount 3 | 1.2s, 64 MB | 18s¹, 419 MB |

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
