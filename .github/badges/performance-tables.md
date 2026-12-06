Measured 2026-12-05, 2026-12-06 on `ubuntu26 20261129.15.1` (AMD EPYC 9V45 96-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 30 MB | 0.04s, 111 MB | 0.42s¹, 873 MB |
| rustledger | 0.01s, 54 MB | 0.07s, 145 MB | 0.78s¹, 844 MB |
| Tackler | 0.03s, 41 MB | 0.14s, 151 MB | 1.2s¹, 1.1 GB |
| Ledger | 0.24s, 48 MB | 19s¹, 352 MB | killed, over 5 min |
| hledger | 0.25s, 91 MB | 2.2s, 482 MB | 26s¹, 5.2 GB |
| Beancount 3 (cached) | 0.44s, 78 MB | 6.7s, 518 MB | 71s¹, 4.7 GB |
| Beancount 3 | 0.71s, 69 MB | 9.3s¹, 368 MB | 103s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 114 MB | 0.40s¹, 871 MB |
| rustledger | <0.01s, 52 MB | 0.07s, 145 MB | 0.79s¹, 848 MB |
| Tackler | 0.02s, 36 MB | 0.17s, 151 MB | 1.7s¹, 1.1 GB |
| hledger | 0.27s, 87 MB | 3.0s, 512 MB | 33s¹, 5.2 GB |
| Beancount 3 (cached) | 0.57s, 78 MB | 9.3s¹, 518 MB | 100s¹, 4.7 GB |
| Beancount 3 | 0.84s, 70 MB | 12s¹, 390 MB | 126s¹, 3.5 GB |
| Ledger | 3.1s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 112 MB | 0.56s¹, 873 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 145 MB | 0.96s¹, 813 MB |
| Tackler | 0.03s, 37 MB | 0.26s, 152 MB | 2.5s¹, 1.1 GB |
| hledger | 1.1s, 110 MB | 11s¹, 481 MB | 119s¹, 6.0 GB |
| Beancount 3 (cached) | 2.6s, 98 MB | 32s¹, 700 MB | killed cold |
| Beancount 3 | 2.9s, 100 MB | 32s¹, 708 MB | killed, over 5 min |
| Ledger | 9.1s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.03s, 112 MB | 0.30s¹, 871 MB |
| rustledger | <0.01s, 52 MB | 0.06s, 145 MB | 0.71s¹, 859 MB |
| Tackler | 0.01s, 35 MB | 0.11s, 151 MB | 1.1s¹, 1.1 GB |
| Ledger | 0.06s, 38 MB | 0.70s, 298 MB |  |
| hledger | 0.15s, 70 MB | 1.8s, 476 MB | 21s¹, 5.2 GB |
| Beancount 3 (cached) | 0.17s, 70 MB | 3.1s, 511 MB | 34s¹, 4.6 GB |
| Beancount 3 | 0.48s, 60 MB | 7.4s, 360 MB | 92s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 833k | 1.37M | 1.28M |
| Tackler | 375k | 740k | 826k |
| Ledger | 42k | 5k | killed |
| hledger | 40k | 46k | 39k |
| Beancount 3 | 14k | 11k | 10k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.02s, 48 MB | 1.2s, 66 MB | 54x | 1.3s, 138 MB | 58x | Beancount 3: pass, hledger: pass |
| FIFO | 0.02s, 46 MB | 1.0s, 60 MB | 52x | 0.71s, 109 MB | 36x | Beancount 3: pass, hledger: pass |
| LIFO | 0.02s, 46 MB | 1.1s, 60 MB | 58x | 0.73s, 109 MB | 38x | Beancount 3: pass, hledger: pass |
| HIFO | 0.02s, 46 MB | 1.0s, 60 MB | 52x | 0.79s, 109 MB | 39x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 44 MB | not supported |  | 1.5s, 356 MB | 56x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | <0.01s, 35 MB | 0.09s, 162 MB |
| rustledger | 0.01s, 52 MB | 0.14s, 178 MB |
| Beancount 3 (cached) | 0.39s, 87 MB | 7.9s¹, 574 MB |
| Beancount 3 | 0.86s, 72 MB | 20s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.10s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.15s, 182 MB |
| Beancount 3 (cached) | 0.19s, 80 MB | 4.0s, 566 MB |
| Beancount 3 | 0.67s, 64 MB | 18s¹, 419 MB |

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
