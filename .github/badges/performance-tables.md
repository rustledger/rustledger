Measured 2026-12-19, 2026-12-24 on `ubuntu26 20261214.36.1` (Intel(R) Xeon(R) 6975P-C, 4 vCPUs, 15.3 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 30 MB | 0.07s, 114 MB | 0.68s¹, 869 MB |
| rustledger | 0.02s, 56 MB | 0.11s, 145 MB | 1.3s¹, 821 MB |
| Tackler | 0.04s, 42 MB | 0.18s, 151 MB | 1.6s¹, 1.1 GB |
| Ledger | 0.40s, 47 MB | 46s¹, 352 MB | killed, over 5 min |
| hledger | 0.42s, 91 MB | 2.9s, 481 MB | 24s¹, 5.2 GB |
| Beancount 3 (cached) | 0.95s, 78 MB | 7.4s, 519 MB | 48s¹, 4.7 GB |
| Beancount 3 | 1.4s, 70 MB | 13s¹, 368 MB | 91s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 110 MB | 0.65s¹, 867 MB |
| rustledger | 0.01s, 52 MB | 0.10s, 145 MB | 1.3s¹, 803 MB |
| Tackler | 0.02s, 34 MB | 0.22s, 152 MB | 2.0s¹, 1.1 GB |
| hledger | 0.46s, 87 MB | 4.0s, 512 MB | 34s¹, 5.2 GB |
| Beancount 3 (cached) | 1.1s, 78 MB | 11s¹, 518 MB | 75s¹, 4.7 GB |
| Beancount 3 | 1.5s, 69 MB | 15s¹, 390 MB | 116s¹, 3.5 GB |
| Ledger | 4.5s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.07s, 112 MB | 0.84s¹, 869 MB |
| rustledger | 0.02s, 52 MB | 0.12s, 145 MB | 1.5s¹, 831 MB |
| Tackler | 0.04s, 37 MB | 0.34s, 152 MB | 3.0s¹, 1.1 GB |
| hledger | 1.7s, 111 MB | 15s¹, 481 MB | 146s¹, 6.0 GB |
| Beancount 3 (cached) | 4.1s, 98 MB | 42s¹, 700 MB | killed cold |
| Beancount 3 | 4.4s, 100 MB | 45s¹, 709 MB | killed, over 5 min |
| Ledger | 13s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 112 MB | 0.61s¹, 869 MB |
| rustledger | 0.01s, 52 MB | 0.09s, 145 MB | 1.2s¹, 835 MB |
| Tackler | 0.02s, 34 MB | 0.14s, 152 MB | 1.4s¹, 1.1 GB |
| Ledger | 0.10s, 38 MB | 1.1s, 298 MB | 10s¹, 2.9 GB |
| hledger | 0.24s, 70 MB | 2.4s, 476 MB | 21s¹, 5.2 GB |
| Beancount 3 (cached) | 0.25s, 70 MB | 3.2s, 511 MB | 23s¹, 4.6 GB |
| Beancount 3 | 0.87s, 60 MB | 11s¹, 360 MB | 74s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 641k | 875k | 794k |
| Tackler | 277k | 563k | 637k |
| Ledger | 25k | 2k | killed |
| hledger | 24k | 35k | 41k |
| Beancount 3 | 7k | 8k | 11k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | hledger | hledger / rustledger | balances agree |
|---|---:|---:|---:|---:|---:|---|
| STRICT | 0.03s, 48 MB | 1.9s, 66 MB | 64x | 1.9s, 135 MB | 66x | Beancount 3: pass, hledger: pass |
| FIFO | 0.02s, 45 MB | 1.6s, 60 MB | 64x | 1.1s, 109 MB | 43x | Beancount 3: pass, hledger: pass |
| LIFO | 0.03s, 48 MB | 1.7s, 60 MB | 66x | 1.1s, 109 MB | 42x | Beancount 3: pass, hledger: pass |
| HIFO | 0.03s, 48 MB | 1.6s, 60 MB | 59x | 1.1s, 109 MB | 42x | Beancount 3: pass, hledger: pass |
| AVERAGE | 0.03s, 42 MB | not supported |  | 2.0s, 356 MB | 59x | hledger: pass, gains to the cent |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 160 MB |
| rustledger | 0.02s, 52 MB | 0.19s, 178 MB |
| Beancount 3 (cached) | 0.81s, 87 MB | 5.3s, 574 MB |
| Beancount 3 | 1.5s, 72 MB | 21s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 35 MB | 0.13s, 162 MB |
| rustledger | 0.02s, 53 MB | 0.20s, 182 MB |
| Beancount 3 (cached) | 0.30s, 80 MB | 2.5s, 566 MB |
| Beancount 3 | 1.1s, 64 MB | 19s¹, 419 MB |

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
