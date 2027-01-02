Measured 2027-01-02, on release v0.26.0, on `ubuntu26 20261220.41.1` (INTEL(R) XEON(R) PLATINUM 8573C, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 26 MB | 0.05s, 99 MB | 0.75s¹, 868 MB |
| rustledger | 0.01s, 52 MB | 0.10s, 144 MB | 1.5s¹, 801 MB |
| Tackler | 0.03s, 42 MB | 0.14s, 152 MB | 2.0s¹, 1.1 GB |
| Ledger | 0.31s, 48 MB | 34s¹, 352 MB | killed, over 5 min |
| hledger | 0.35s, 117 MB | 2.7s, 615 MB | 30s¹, 5.3 GB |
| Beancount 3 (cached) | 0.78s, 78 MB | 8.0s¹, 519 MB | 59s¹, 4.7 GB |
| Beancount 3 | 1.1s, 69 MB | 12s¹, 368 MB | 114s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 0.01s, 48 MB | 0.08s, 144 MB | 1.5s¹, 803 MB |
| rustledger (cached) | 0.01s, 24 MB | 0.04s, 99 MB | 0.77s¹, 867 MB |
| Tackler | 0.02s, 34 MB | 0.17s, 152 MB | 2.6s¹, 1.1 GB |
| hledger | 0.35s, 120 MB | 3.3s, 614 MB | 42s¹, 5.3 GB |
| Beancount 3 (cached) | 0.79s, 78 MB | 11s¹, 519 MB | 95s¹, 4.7 GB |
| Beancount 3 | 1.2s, 70 MB | 15s¹, 390 MB | 149s¹, 3.5 GB |
| Ledger | 3.5s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 22 MB | 0.06s, 99 MB | 1.0s¹, 869 MB |
| rustledger | 0.01s, 48 MB | 0.10s, 136 MB | 1.8s¹, 800 MB |
| Tackler | 0.03s, 39 MB | 0.27s, 152 MB | 3.7s¹, 1.1 GB |
| hledger | 1.3s, 134 MB | 12s¹, 703 MB | 182s¹, 6.2 GB |
| Beancount 3 (cached) | 3.1s, 99 MB | 36s¹, 700 MB | killed cold |
| Beancount 3 | 3.3s, 100 MB | 37s¹, 709 MB | killed, over 5 min |
| Ledger | 9.9s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 26 MB | 0.04s, 100 MB | 0.64s¹, 869 MB |
| rustledger | 0.01s, 48 MB | 0.07s, 140 MB | 1.4s¹, 803 MB |
| Tackler | 0.01s, 35 MB | 0.11s, 152 MB | 1.8s¹, 1.1 GB |
| Ledger | 0.08s, 38 MB | 0.85s, 298 MB | 13s¹, 2.9 GB |
| hledger | 0.19s, 93 MB | 2.3s, 609 MB | 26s¹, 5.3 GB |
| Beancount 3 (cached) | 0.25s, 71 MB | 3.8s, 511 MB | 27s¹, 4.6 GB |
| Beancount 3 | 0.67s, 60 MB | 9.5s¹, 360 MB | 93s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 694k | 995k | 676k |
| Tackler | 352k | 707k | 495k |
| Ledger | 33k | 3k | killed |
| hledger | 29k | 37k | 34k |
| Beancount 3 | 9k | 8k | 9k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.02s, 48 MB | 1.3s, 66 MB | 55x | 1.3s, 156 MB | 53x | Beancount 3: pass, hledger: pass |
| FIFO | 0.02s, 42 MB | 1.1s, 60 MB | 55x | 0.77s, 136 MB | 38x | Beancount 3: pass, hledger: pass |
| LIFO | 0.02s, 42 MB | 1.3s, 60 MB | 61x | 0.76s, 136 MB | 36x | Beancount 3: pass, hledger: pass |
| HIFO | 0.02s, 44 MB | 1.1s, 60 MB | 50x | 0.80s, 136 MB | 36x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 43 MB | not supported |  | 1.2s, 144 MB | 41x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 27 MB | 0.15s, 159 MB |
| rustledger | 0.02s, 48 MB | 0.24s, 178 MB |
| Beancount 3 (cached) | 0.45s, 87 MB | 6.2s, 574 MB |
| Beancount 3 | 0.90s, 72 MB | 25s¹, 427 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 29 MB | 0.17s, 160 MB |
| rustledger | 0.02s, 50 MB | 0.25s, 181 MB |
| Beancount 3 (cached) | 0.22s, 80 MB | 3.0s, 566 MB |
| Beancount 3 | 0.70s, 64 MB | 23s¹, 419 MB |

#### Flat balance cross-check (each tool against hledger)

| size | result | rustledger | Tackler | Ledger | hledger | Beancount 3 |
|---|---|---|---|---|---|---|
| 10K | pass | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows |
| 100K | pass | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows |

#### Versions

- beancount: `3.2.3`
- beanquery: `0.2.0`
- hledger: `hledger 2.0.4, linux-x86_64`
- hyperfine: `hyperfine 2.0.0`
- ledger: `Ledger 3.4.1-20251025, the command-line accounting tool`
- python: `Python 3.11.18`
- rustledger: `rledger 0.25.0`
- rustledger_build: `release-linux (fat LTO) + mimalloc + PGO, as shipped`
- rustledger_commit: `3c682ceb6de8`
- rustledger_release: ``
- tackler: `tackler 26.12.1`
