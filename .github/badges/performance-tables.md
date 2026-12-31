Measured 2026-12-26, 2026-12-31 on `ubuntu26 20261214.36.1` (AMD EPYC 7763 64-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 30 MB | 0.05s, 112 MB | 0.58s¹, 868 MB |
| rustledger | 0.01s, 55 MB | 0.08s, 145 MB | 1.3s¹, 800 MB |
| Tackler | 0.03s, 42 MB | 0.15s, 153 MB | 2.0s¹, 1.1 GB |
| Ledger | 0.28s, 47 MB | 23s¹, 352 MB | killed, over 5 min |
| hledger | 0.31s, 117 MB | 2.5s, 581 MB | 36s¹, 5.2 GB |
| Beancount 3 (cached) | 0.48s, 78 MB | 7.8s, 518 MB | 63s¹, 4.7 GB |
| Beancount 3 | 0.76s, 69 MB | 11s¹, 368 MB | 132s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 112 MB | 0.60s¹, 869 MB |
| rustledger | 0.01s, 52 MB | 0.08s, 145 MB | 1.3s¹, 802 MB |
| Tackler | 0.02s, 35 MB | 0.17s, 153 MB | 2.7s¹, 1.1 GB |
| hledger | 0.29s, 116 MB | 3.2s, 620 MB | 54s¹, 5.2 GB |
| Beancount 3 (cached) | 0.62s, 78 MB | 10s¹, 518 MB | 110s¹, 4.7 GB |
| Beancount 3 | 0.90s, 70 MB | 13s¹, 390 MB | 181s¹, 3.5 GB |
| Ledger | 3.4s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.06s, 112 MB | 0.92s¹, 866 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 145 MB | 1.6s¹, 801 MB |
| Tackler | 0.03s, 39 MB | 0.27s, 153 MB | 4.2s¹, 1.1 GB |
| hledger | 1.2s, 134 MB | 13s¹, 711 MB | 227s¹, 6.0 GB |
| Beancount 3 | 2.9s, 100 MB | 35s¹, 709 MB | killed, over 5 min |
| Beancount 3 (cached) | 3.0s, 99 MB | 34s¹, 700 MB | killed cold |
| Ledger | 9.6s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 112 MB | 0.46s¹, 867 MB |
| rustledger | 0.01s, 52 MB | 0.07s, 145 MB | 1.2s¹, 802 MB |
| Tackler | 0.01s, 34 MB | 0.12s, 152 MB | 1.8s¹, 1.1 GB |
| Ledger | 0.07s, 38 MB | 0.78s, 298 MB | 15s¹, 2.9 GB |
| hledger | 0.18s, 110 MB | 2.1s, 614 MB | 31s¹, 5.2 GB |
| Beancount 3 (cached) | 0.19s, 71 MB | 3.6s, 511 MB | 30s¹, 4.6 GB |
| Beancount 3 | 0.51s, 60 MB | 8.6s¹, 360 MB | 111s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 820k | 1.24M | 769k |
| Tackler | 379k | 688k | 493k |
| Ledger | 36k | 4k | killed |
| hledger | 33k | 40k | 28k |
| Beancount 3 | 13k | 9k | 8k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.02s, 48 MB | 1.4s, 66 MB | 60x | 1.3s, 156 MB | 57x | Beancount 3: pass, hledger: pass |
| FIFO | 0.02s, 46 MB | 1.2s, 60 MB | 55x | 0.75s, 137 MB | 34x | Beancount 3: pass, hledger: pass |
| LIFO | 0.02s, 48 MB | 1.3s, 60 MB | 65x | 0.79s, 137 MB | 40x | Beancount 3: pass, hledger: pass |
| HIFO | 0.02s, 48 MB | 1.3s, 60 MB | 54x | 0.81s, 137 MB | 34x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 43 MB | not supported |  | 1.2s, 143 MB | 43x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | <0.01s, 35 MB | 0.12s, 162 MB |
| rustledger | 0.02s, 52 MB | 0.22s, 178 MB |
| Beancount 3 (cached) | 0.44s, 87 MB | 7.0s, 574 MB |
| Beancount 3 | 1.1s, 72 MB | 30s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.23s, 181 MB |
| Beancount 3 (cached) | 0.22s, 80 MB | 3.5s, 566 MB |
| Beancount 3 | 0.72s, 64 MB | 27s¹, 419 MB |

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
