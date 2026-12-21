Measured 2026-12-19, 2026-12-21 on `ubuntu26 20261214.36.1` (Intel(R) Xeon(R) 6975P-C, 4 vCPUs, 15.3 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 30 MB | 0.05s, 111 MB | 0.68s¹, 869 MB |
| rustledger | 0.02s, 54 MB | 0.12s, 147 MB | 1.3s¹, 821 MB |
| Tackler | 0.03s, 43 MB | 0.17s, 152 MB | 1.6s¹, 1.1 GB |
| Ledger | 0.35s, 47 MB | 42s¹, 352 MB | killed, over 5 min |
| hledger | 0.40s, 120 MB | 2.8s, 510 MB | 24s¹, 5.2 GB |
| Beancount 3 (cached) | 1.1s, 78 MB | 8.6s¹, 519 MB | 48s¹, 4.7 GB |
| Beancount 3 | 1.3s, 70 MB | 14s¹, 368 MB | 91s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 112 MB | 0.65s¹, 867 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 147 MB | 1.3s¹, 803 MB |
| Tackler | 0.02s, 34 MB | 0.20s, 152 MB | 2.0s¹, 1.1 GB |
| hledger | 0.41s, 117 MB | 3.8s, 542 MB | 34s¹, 5.2 GB |
| Beancount 3 (cached) | 1.2s, 78 MB | 12s¹, 519 MB | 75s¹, 4.7 GB |
| Beancount 3 | 1.6s, 69 MB | 17s¹, 390 MB | 116s¹, 3.5 GB |
| Ledger | 4.2s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.06s, 112 MB | 0.84s¹, 869 MB |
| rustledger | 0.01s, 51 MB | 0.11s, 147 MB | 1.5s¹, 831 MB |
| Tackler | 0.03s, 39 MB | 0.30s, 153 MB | 3.0s¹, 1.1 GB |
| hledger | 1.5s, 139 MB | 14s¹, 509 MB | 146s¹, 6.0 GB |
| Beancount 3 (cached) | 4.0s, 99 MB | 40s¹, 699 MB | killed cold |
| Beancount 3 | 4.1s, 100 MB | 43s¹, 709 MB | killed, over 5 min |
| Ledger | 12s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 114 MB | 0.61s¹, 869 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 144 MB | 1.2s¹, 835 MB |
| Tackler | 0.02s, 34 MB | 0.13s, 152 MB | 1.4s¹, 1.1 GB |
| Ledger | 0.09s, 38 MB | 0.96s, 298 MB | 10s¹, 2.9 GB |
| hledger | 0.22s, 99 MB | 2.3s, 505 MB | 21s¹, 5.2 GB |
| Beancount 3 (cached) | 0.31s, 70 MB | 4.3s, 511 MB | 23s¹, 4.6 GB |
| Beancount 3 | 0.87s, 60 MB | 9.8s¹, 360 MB | 74s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 541k | 804k | 794k |
| Tackler | 307k | 603k | 637k |
| Ledger | 28k | 2k | killed |
| hledger | 25k | 36k | 41k |
| Beancount 3 | 7k | 7k | 11k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.03s, 50 MB | 1.8s, 66 MB | 61x | 1.7s, 166 MB | 58x | Beancount 3: pass, hledger: pass |
| FIFO | 0.03s, 47 MB | 1.5s, 60 MB | 57x | 0.98s, 137 MB | 37x | Beancount 3: pass, hledger: pass |
| LIFO | 0.03s, 48 MB | 1.6s, 60 MB | 57x | 0.99s, 137 MB | 35x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 47 MB | 1.5s, 60 MB | 57x | 1.0s, 137 MB | 39x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 44 MB | not supported |  | 1.9s, 384 MB | 54x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 160 MB |
| rustledger | 0.02s, 51 MB | 0.19s, 178 MB |
| Beancount 3 (cached) | 0.72s, 87 MB | 5.3s, 574 MB |
| Beancount 3 | 1.4s, 72 MB | 21s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.20s, 182 MB |
| Beancount 3 (cached) | 0.28s, 80 MB | 2.5s, 566 MB |
| Beancount 3 | 1.0s, 64 MB | 19s¹, 419 MB |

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
- rustledger_commit: `1b7e7fbc0839`
- rustledger_release: ``
- tackler: `tackler 26.12.1`
