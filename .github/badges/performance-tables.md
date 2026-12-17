Measured 2026-12-12, 2026-12-17 on `ubuntu26 20261129.15.1` (AMD EPYC 7763 64-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 30 MB | 0.07s, 114 MB | 0.59s¹, 866 MB |
| rustledger | 0.02s, 54 MB | 0.13s, 145 MB | 1.3s¹, 801 MB |
| Tackler | 0.03s, 43 MB | 0.18s, 152 MB | 2.0s¹, 1.1 GB |
| hledger | 0.32s, 120 MB | 2.5s, 510 MB | 36s¹, 5.2 GB |
| Ledger | 0.36s, 47 MB | 47s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.51s, 78 MB | 5.1s, 519 MB | 63s¹, 4.7 GB |
| Beancount 3 | 0.91s, 70 MB | 9.5s¹, 368 MB | 134s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.06s, 114 MB | 0.60s¹, 867 MB |
| rustledger | 0.01s, 52 MB | 0.12s, 147 MB | 1.4s¹, 803 MB |
| Tackler | 0.02s, 37 MB | 0.21s, 153 MB | 2.8s¹, 1.1 GB |
| hledger | 0.34s, 117 MB | 3.5s, 542 MB | 54s¹, 5.2 GB |
| Beancount 3 (cached) | 0.64s, 78 MB | 7.8s¹, 519 MB | 110s¹, 4.7 GB |
| Beancount 3 | 1.1s, 70 MB | 12s¹, 390 MB | 181s¹, 3.5 GB |
| Ledger | 3.7s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.09s, 112 MB | 0.91s¹, 866 MB |
| rustledger | 0.02s, 52 MB | 0.14s, 145 MB | 1.6s¹, 799 MB |
| Tackler | 0.03s, 39 MB | 0.31s, 152 MB | 4.2s¹, 1.1 GB |
| hledger | 1.5s, 139 MB | 15s¹, 509 MB | 227s¹, 5.9 GB |
| Beancount 3 (cached) | 3.2s, 99 MB | 35s¹, 700 MB | killed cold |
| Beancount 3 | 3.5s, 100 MB | 37s¹, 709 MB | killed, over 5 min |
| Ledger | 12s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.06s, 112 MB | 0.46s¹, 869 MB |
| rustledger | 0.01s, 52 MB | 0.11s, 145 MB | 1.3s¹, 800 MB |
| Tackler | 0.02s, 37 MB | 0.14s, 152 MB | 1.8s¹, 1.1 GB |
| Ledger | 0.08s, 38 MB | 0.90s, 298 MB | 15s¹, 2.9 GB |
| hledger | 0.19s, 99 MB | 2.0s, 505 MB | 32s¹, 5.2 GB |
| Beancount 3 (cached) | 0.19s, 71 MB | 2.4s, 511 MB | 29s¹, 4.6 GB |
| Beancount 3 | 0.65s, 60 MB | 7.6s¹, 360 MB | 114s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 595k | 766k | 763k |
| Tackler | 316k | 560k | 505k |
| Ledger | 28k | 2k | killed |
| hledger | 31k | 40k | 28k |
| Beancount 3 | 11k | 11k | 7k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.03s, 48 MB | 1.5s, 66 MB | 51x | 1.6s, 166 MB | 53x | Beancount 3: pass, hledger: pass |
| FIFO | 0.03s, 46 MB | 1.3s, 60 MB | 52x | 0.92s, 137 MB | 36x | Beancount 3: pass, hledger: pass |
| LIFO | 0.03s, 47 MB | 1.4s, 60 MB | 55x | 0.93s, 137 MB | 36x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 46 MB | 1.3s, 60 MB | 52x | 0.97s, 137 MB | 38x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 43 MB | not supported |  | 1.8s, 384 MB | 52x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 52 MB | 0.22s, 178 MB |
| Beancount 3 (cached) | 0.47s, 87 MB | 7.0s, 574 MB |
| Beancount 3 | 1.1s, 72 MB | 30s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 54 MB | 0.23s, 182 MB |
| Beancount 3 (cached) | 0.22s, 80 MB | 3.5s, 566 MB |
| Beancount 3 | 0.88s, 64 MB | 27s¹, 419 MB |

#### Flat balance cross-check (each tool against hledger)

| size | result | rustledger | Tackler | Ledger | hledger | Beancount 3 |
|---|---|---|---|---|---|---|
| 10K | pass | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows |
| 100K | pass | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows |

#### Versions

- beancount: `3.2.3`
- beanquery: `0.2.0`
- hledger: `hledger 2.0, linux-x86_64`
- hyperfine: `hyperfine 2.0.0`
- ledger: `Ledger 3.4.1-20251025, the command-line accounting tool`
- python: `Python 3.11.18`
- rustledger: `rledger 0.25.0`
- rustledger_build: `release-linux (fat LTO) + mimalloc + PGO, as shipped`
- rustledger_commit: `2fbfe51f96cc`
- rustledger_release: ``
- tackler: `tackler 26.10.1`
