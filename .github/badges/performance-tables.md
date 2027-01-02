Measured 2027-01-02 on `ubuntu26 20261220.41.1` (INTEL(R) XEON(R) PLATINUM 8573C, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 99 MB | 0.75s¹, 868 MB |
| rustledger | 0.02s, 53 MB | 0.11s, 146 MB | 1.5s¹, 801 MB |
| Tackler | 0.03s, 42 MB | 0.18s, 152 MB | 2.0s¹, 1.1 GB |
| hledger | 0.36s, 117 MB | 3.1s, 615 MB | 30s¹, 5.3 GB |
| Ledger | 0.38s, 48 MB | 39s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.69s, 78 MB | 6.9s, 519 MB | 59s¹, 4.7 GB |
| Beancount 3 | 1.1s, 69 MB | 12s¹, 368 MB | 114s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 22 MB | 0.05s, 98 MB | 0.77s¹, 867 MB |
| rustledger | 0.01s, 47 MB | 0.10s, 146 MB | 1.5s¹, 803 MB |
| Tackler | 0.02s, 34 MB | 0.21s, 152 MB | 2.6s¹, 1.1 GB |
| hledger | 0.39s, 120 MB | 3.9s, 614 MB | 42s¹, 5.3 GB |
| Beancount 3 (cached) | 0.94s, 78 MB | 10s¹, 518 MB | 95s¹, 4.7 GB |
| Beancount 3 | 1.3s, 70 MB | 15s¹, 390 MB | 149s¹, 3.5 GB |
| Ledger | 4.5s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 22 MB | 0.07s, 99 MB | 1.0s¹, 869 MB |
| rustledger | 0.01s, 48 MB | 0.12s, 146 MB | 1.8s¹, 800 MB |
| Tackler | 0.04s, 38 MB | 0.34s, 152 MB | 3.7s¹, 1.1 GB |
| hledger | 1.6s, 134 MB | 15s¹, 703 MB | 182s¹, 6.2 GB |
| Beancount 3 (cached) | 3.9s, 99 MB | 41s¹, 700 MB | killed cold |
| Beancount 3 | 4.1s, 100 MB | 44s¹, 709 MB | killed, over 5 min |
| Ledger | 13s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 26 MB | 0.04s, 99 MB | 0.64s¹, 869 MB |
| rustledger | 0.01s, 50 MB | 0.08s, 134 MB | 1.4s¹, 803 MB |
| Tackler | 0.02s, 35 MB | 0.14s, 152 MB | 1.8s¹, 1.1 GB |
| Ledger | 0.09s, 38 MB | 1.1s, 298 MB | 13s¹, 2.9 GB |
| hledger | 0.21s, 93 MB | 2.6s, 609 MB | 26s¹, 5.3 GB |
| Beancount 3 (cached) | 0.22s, 71 MB | 2.9s, 511 MB | 27s¹, 4.6 GB |
| Beancount 3 | 0.74s, 60 MB | 9.4s¹, 359 MB | 93s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 662k | 941k | 676k |
| Tackler | 287k | 566k | 495k |
| Ledger | 27k | 3k | killed |
| hledger | 28k | 32k | 34k |
| Beancount 3 | 9k | 8k | 9k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.03s, 46 MB | 1.7s, 66 MB | 61x | 1.7s, 156 MB | 61x | Beancount 3: pass, hledger: pass |
| FIFO | 0.03s, 42 MB | 1.5s, 60 MB | 58x | 0.98s, 136 MB | 39x | Beancount 3: pass, hledger: pass |
| LIFO | 0.02s, 42 MB | 1.6s, 60 MB | 64x | 0.99s, 136 MB | 40x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 44 MB | 1.5s, 60 MB | 56x | 1.1s, 136 MB | 39x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 43 MB | not supported |  | 1.6s, 144 MB | 46x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.15s, 159 MB |
| rustledger | 0.02s, 52 MB | 0.24s, 178 MB |
| Beancount 3 (cached) | 0.54s, 87 MB | 6.2s, 574 MB |
| Beancount 3 | 1.2s, 72 MB | 25s¹, 427 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 29 MB | 0.17s, 160 MB |
| rustledger | 0.02s, 50 MB | 0.25s, 181 MB |
| Beancount 3 (cached) | 0.24s, 80 MB | 3.0s, 566 MB |
| Beancount 3 | 0.95s, 64 MB | 23s¹, 419 MB |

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
