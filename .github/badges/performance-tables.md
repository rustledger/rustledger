Measured 2026-12-26, 2026-12-30 on `ubuntu26 20261214.36.1` (AMD EPYC 7763 64-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 30 MB | 0.04s, 113 MB | 0.58s¹, 868 MB |
| rustledger | 0.01s, 54 MB | 0.12s, 145 MB | 1.3s¹, 800 MB |
| Tackler | 0.03s, 42 MB | 0.13s, 153 MB | 2.0s¹, 1.1 GB |
| Ledger | 0.29s, 48 MB | 24s¹, 352 MB | killed, over 5 min |
| hledger | 0.30s, 120 MB | 2.3s, 510 MB | 36s¹, 5.2 GB |
| Beancount 3 (cached) | 0.67s, 78 MB | 7.1s, 519 MB | 63s¹, 4.7 GB |
| Beancount 3 | 0.77s, 70 MB | 10s¹, 368 MB | 132s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.04s, 114 MB | 0.60s¹, 869 MB |
| rustledger | 0.01s, 52 MB | 0.08s, 145 MB | 1.3s¹, 802 MB |
| Tackler | 0.02s, 34 MB | 0.16s, 152 MB | 2.7s¹, 1.1 GB |
| hledger | 0.31s, 117 MB | 3.1s, 542 MB | 54s¹, 5.2 GB |
| Beancount 3 (cached) | 0.72s, 78 MB | 9.6s¹, 519 MB | 110s¹, 4.7 GB |
| Beancount 3 | 1.2s, 70 MB | 12s¹, 390 MB | 181s¹, 3.5 GB |
| Ledger | 3.4s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 112 MB | 0.92s¹, 866 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 145 MB | 1.6s¹, 801 MB |
| Tackler | 0.03s, 38 MB | 0.25s, 152 MB | 4.2s¹, 1.1 GB |
| hledger | 1.2s, 139 MB | 12s¹, 509 MB | 227s¹, 6.0 GB |
| Beancount 3 (cached) | 2.8s, 99 MB | 33s¹, 699 MB | killed cold |
| Beancount 3 | 3.2s, 100 MB | 33s¹, 709 MB | killed, over 5 min |
| Ledger | 9.8s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.03s, 114 MB | 0.46s¹, 867 MB |
| rustledger | 0.01s, 52 MB | 0.07s, 145 MB | 1.2s¹, 802 MB |
| Tackler | 0.01s, 35 MB | 0.11s, 154 MB | 1.8s¹, 1.1 GB |
| Ledger | 0.07s, 38 MB | 0.71s, 298 MB | 15s¹, 2.9 GB |
| hledger | 0.16s, 99 MB | 1.9s, 505 MB | 31s¹, 5.2 GB |
| Beancount 3 (cached) | 0.18s, 70 MB | 3.3s, 511 MB | 30s¹, 4.6 GB |
| Beancount 3 | 0.61s, 60 MB | 8.0s¹, 360 MB | 111s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 746k | 801k | 769k |
| Tackler | 372k | 749k | 493k |
| Ledger | 34k | 4k | killed |
| hledger | 33k | 43k | 28k |
| Beancount 3 | 13k | 10k | 8k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.02s, 48 MB | 1.3s, 66 MB | 54x | 1.4s, 166 MB | 58x | Beancount 3: pass, hledger: pass |
| FIFO | 0.02s, 47 MB | 1.1s, 60 MB | 52x | 0.76s, 137 MB | 36x | Beancount 3: pass, hledger: pass |
| LIFO | 0.02s, 48 MB | 1.2s, 60 MB | 58x | 0.80s, 137 MB | 39x | Beancount 3: pass, hledger: pass |
| HIFO | 0.02s, 46 MB | 1.2s, 60 MB | 53x | 0.85s, 137 MB | 38x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 42 MB | not supported |  | 1.5s, 384 MB | 54x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.12s, 162 MB |
| rustledger | 0.02s, 51 MB | 0.22s, 178 MB |
| Beancount 3 (cached) | 0.42s, 87 MB | 7.0s, 574 MB |
| Beancount 3 | 0.90s, 72 MB | 30s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.23s, 181 MB |
| Beancount 3 (cached) | 0.20s, 80 MB | 3.5s, 566 MB |
| Beancount 3 | 0.71s, 64 MB | 27s¹, 419 MB |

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
- rustledger_commit: `e256a3898b1e`
- rustledger_release: ``
- tackler: `tackler 26.12.1`
