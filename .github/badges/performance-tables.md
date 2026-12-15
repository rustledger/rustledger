Measured 2026-12-12, 2026-12-15 on `ubuntu26 20261129.15.1` (AMD EPYC 7763 64-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 30 MB | 0.05s, 112 MB | 0.59s¹, 866 MB |
| rustledger | 0.01s, 55 MB | 0.10s, 145 MB | 1.3s¹, 801 MB |
| Tackler | 0.04s, 42 MB | 0.18s, 152 MB | 2.0s¹, 1.1 GB |
| hledger | 0.38s, 120 MB | 2.8s, 510 MB | 36s¹, 5.2 GB |
| Ledger | 0.39s, 47 MB | 34s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.63s, 78 MB | 6.8s, 519 MB | 63s¹, 4.7 GB |
| Beancount 3 | 1.1s, 70 MB | 12s¹, 368 MB | 134s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 112 MB | 0.60s¹, 867 MB |
| rustledger | 0.01s, 52 MB | 0.10s, 145 MB | 1.4s¹, 803 MB |
| Tackler | 0.02s, 36 MB | 0.22s, 153 MB | 2.8s¹, 1.1 GB |
| hledger | 0.41s, 117 MB | 4.0s, 542 MB | 54s¹, 5.2 GB |
| Beancount 3 (cached) | 0.78s, 78 MB | 10s¹, 519 MB | 110s¹, 4.7 GB |
| Beancount 3 | 1.2s, 69 MB | 16s¹, 390 MB | 181s¹, 3.5 GB |
| Ledger | 4.8s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.07s, 114 MB | 0.91s¹, 866 MB |
| rustledger | 0.01s, 52 MB | 0.12s, 148 MB | 1.6s¹, 799 MB |
| Tackler | 0.04s, 38 MB | 0.34s, 152 MB | 4.2s¹, 1.1 GB |
| hledger | 1.6s, 139 MB | 16s¹, 509 MB | 227s¹, 5.9 GB |
| Beancount 3 (cached) | 3.8s, 99 MB | 41s¹, 700 MB | killed cold |
| Beancount 3 | 4.0s, 100 MB | 44s¹, 709 MB | killed, over 5 min |
| Ledger | 13s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 112 MB | 0.46s¹, 869 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 147 MB | 1.3s¹, 800 MB |
| Tackler | 0.02s, 36 MB | 0.14s, 152 MB | 1.8s¹, 1.1 GB |
| Ledger | 0.10s, 38 MB | 1.1s, 298 MB | 15s¹, 2.9 GB |
| hledger | 0.21s, 99 MB | 2.4s, 505 MB | 32s¹, 5.2 GB |
| Beancount 3 (cached) | 0.22s, 70 MB | 3.0s, 511 MB | 29s¹, 4.6 GB |
| Beancount 3 | 0.73s, 60 MB | 9.3s¹, 360 MB | 114s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 676k | 968k | 763k |
| Tackler | 278k | 561k | 505k |
| Ledger | 26k | 3k | killed |
| hledger | 27k | 35k | 28k |
| Beancount 3 | 9k | 8k | 7k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.03s, 48 MB | 1.8s, 66 MB | 63x | 1.9s, 162 MB | 65x | Beancount 3: pass, hledger: pass |
| FIFO | 0.03s, 45 MB | 1.6s, 60 MB | 61x | 1.1s, 137 MB | 41x | Beancount 3: pass, hledger: pass |
| LIFO | 0.03s, 48 MB | 1.7s, 60 MB | 66x | 1.1s, 137 MB | 43x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 45 MB | 1.5s, 60 MB | 61x | 1.1s, 137 MB | 44x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 44 MB | not supported |  | 2.0s, 384 MB | 60x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 51 MB | 0.22s, 178 MB |
| Beancount 3 (cached) | 0.72s, 87 MB | 7.0s, 574 MB |
| Beancount 3 | 1.3s, 72 MB | 30s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.23s, 182 MB |
| Beancount 3 (cached) | 0.27s, 80 MB | 3.5s, 566 MB |
| Beancount 3 | 1.0s, 64 MB | 27s¹, 419 MB |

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
