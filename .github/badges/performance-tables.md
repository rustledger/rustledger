Measured 2026-12-04 on `ubuntu26 20261129.15.1` (Intel(R) Xeon(R) 6975P-C, 4 vCPUs, 15.3 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 40 MB | 0.10s, 142 MB |
| rustledger | 0.02s, 81 MB | 0.15s, 175 MB |
| Tackler | 0.03s, 42 MB | 0.18s, 153 MB |
| hledger | 0.31s, 120 MB | 2.5s, 510 MB |
| Ledger | 0.36s, 47 MB | 53s¹, 352 MB |
| Beancount 3 (cached) | 0.56s, 78 MB | 5.3s, 519 MB |
| Beancount 3 | 0.90s, 70 MB | 10s¹, 368 MB |

#### Print

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 31 MB | 0.13s, 131 MB |
| Tackler | 0.02s, 36 MB | 0.21s, 153 MB |
| rustledger | 0.02s, 85 MB | 0.18s, 173 MB |
| hledger | 0.35s, 117 MB | 3.5s, 542 MB |
| Beancount 3 (cached) | 0.68s, 78 MB | 7.9s¹, 519 MB |
| Beancount 3 | 1.1s, 70 MB | 12s¹, 390 MB |
| Ledger | 3.7s, 3.8 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.02s, 31 MB | 0.15s, 131 MB |
| rustledger | 0.03s, 89 MB | 0.21s, 159 MB |
| Tackler | 0.03s, 39 MB | 0.31s, 153 MB |
| hledger | 1.5s, 139 MB | 15s¹, 509 MB |
| Beancount 3 (cached) | 3.3s, 99 MB | 35s¹, 700 MB |
| Beancount 3 | 3.6s, 100 MB | 38s¹, 709 MB |
| Ledger | 12s¹, 3.8 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 33 MB | 0.08s, 135 MB |
| Tackler | 0.02s, 37 MB | 0.15s, 152 MB |
| rustledger | 0.02s, 94 MB | 0.13s, 172 MB |
| hledger | 0.18s, 99 MB | 2.0s, 505 MB |
| Beancount 3 (cached) | 0.20s, 71 MB | 2.4s, 511 MB |
| Beancount 3 | 0.66s, 60 MB | 8.2s¹, 360 MB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger | 431k | 648k |
| Tackler | 323k | 543k |
| Ledger | 28k | 2k |
| hledger | 32k | 40k |
| Beancount 3 | 11k | 10k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | balances agree |
|---|---:|---:|---:|---|
| STRICT | 0.04s, 60 MB | 1.5s, 66 MB | 38x | pass |
| FIFO | 0.04s, 62 MB | 1.3s, 60 MB | 37x | pass |
| LIFO | 0.03s, 62 MB | 1.4s, 60 MB | 42x | pass |
| HIFO | 0.03s, 68 MB | 1.3s, 60 MB | 40x | pass |
| AVERAGE | 0.04s, 63 MB | not supported |  | not run: beancount unsupported |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.02s, 33 MB |
| rustledger | 0.03s, 79 MB |
| Beancount 3 (cached) | 0.43s, 87 MB |
| Beancount 3 | 1.1s, 72 MB |

Check (validate, no report):

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.02s, 34 MB |
| rustledger | 0.03s, 84 MB |
| Beancount 3 (cached) | 0.21s, 80 MB |
| Beancount 3 | 0.87s, 64 MB |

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
- rustledger_build: `release + mimalloc + PGO, as shipped`
- rustledger_commit: `fcb92c05e1f4`
- tackler: `tackler 26.10.1`
