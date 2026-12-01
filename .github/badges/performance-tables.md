Measured 2026-12-01 on `ubuntu26 20261122.9.1` (AMD EPYC 9V45 96-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.03s, 42 MB | 0.16s, 152 MB |
| rustledger (cached) | 0.03s, 21 MB | 0.19s, 111 MB |
| rustledger | 0.06s, 22 MB | 0.42s, 99 MB |
| ledger | 0.30s, 48 MB | 26s¹, 352 MB |
| hledger | 0.30s, 110 MB | 2.3s, 507 MB |
| beancount 2 (cached) | 0.40s, 74 MB | 6.2s, 514 MB |
| beancount 3 (cached) | 0.44s, 78 MB | 7.3s, 519 MB |
| beancount 2 | 0.62s, 65 MB | 11s¹, 364 MB |
| beancount 3 | 0.75s, 69 MB | 10s¹, 368 MB |

#### Print

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.02s, 37 MB | 0.17s, 153 MB |
| rustledger (cached) | 0.05s, 22 MB | 0.44s, 111 MB |
| rustledger | 0.07s, 22 MB | 0.65s, 100 MB |
| hledger | 0.31s, 106 MB | 3.3s, 539 MB |
| beancount 2 (cached) | 0.43s, 74 MB | 6.9s, 514 MB |
| beancount 3 (cached) | 0.63s, 78 MB | 9.8s¹, 519 MB |
| beancount 2 | 0.67s, 64 MB | 12s¹, 363 MB |
| beancount 3 | 0.88s, 70 MB | 12s¹, 390 MB |
| ledger | 3.6s, 3.8 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.03s, 38 MB | 0.26s, 153 MB |
| rustledger (cached) | 0.08s, 23 MB | 0.87s, 153 MB |
| rustledger | 0.11s, 23 MB | 1.2s, 154 MB |
| hledger | 1.6s, 138 MB | 16s¹, 505 MB |
| beancount 2 (cached) | 2.4s, 108 MB | 29s¹, 840 MB |
| beancount 2 | 2.5s, 110 MB | 32s¹, 850 MB |
| beancount 3 (cached) | 2.9s, 99 MB | 35s¹, 699 MB |
| beancount 3 | 3.0s, 100 MB | 34s¹, 709 MB |
| ledger | 9.9s¹, 3.8 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.01s, 36 MB | 0.12s, 152 MB |
| rustledger (cached) | 0.02s, 23 MB | 0.19s, 112 MB |
| rustledger | 0.05s, 24 MB | 0.43s, 100 MB |
| hledger | 0.15s, 93 MB | 1.9s, 501 MB |
| beancount 2 (cached) | 0.16s, 68 MB | 3.4s, 508 MB |
| beancount 3 (cached) | 0.18s, 71 MB | 3.3s, 511 MB |
| beancount 2 | 0.46s, 58 MB | 7.7s¹, 357 MB |
| beancount 3 | 0.51s, 60 MB | 8.2s¹, 360 MB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger | 174k | 239k |
| Tackler | 365k | 631k |
| ledger | 34k | 4k |
| hledger | 34k | 43k |
| beancount 3 | 13k | 10k |
| beancount 2 | 16k | 9k |

#### Beancount-native shape (rustledger and beancount only)

Flat balance report:

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.03s, 23 MB |
| rustledger | 0.06s, 25 MB |
| beancount 2 (cached) | 0.36s, 83 MB |
| beancount 3 (cached) | 0.43s, 87 MB |
| beancount 2 | 0.83s, 67 MB |
| beancount 3 | 1.00s, 72 MB |

Check (validate, no report):

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.03s, 23 MB |
| rustledger | 0.06s, 25 MB |
| beancount 2 (cached) | 0.19s, 77 MB |
| beancount 3 (cached) | 0.21s, 80 MB |
| beancount 2 | 0.65s, 61 MB |
| beancount 3 | 0.84s, 64 MB |

#### Flat balance cross-check (each tool against hledger)

| size | result | rustledger | Tackler | ledger | hledger | beancount 3 | beancount 2 |
|---|---|---|---|---|---|---|---|
| 10K | pass | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows | pass, 15333 rows |
| 100K | pass | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows | pass, 19500 rows |

#### Versions

- beancount: `3.2.3`
- beancount2: `2.3.6`
- beanquery: `0.2.0`
- hledger: `hledger 1.99.6, linux-x86_64`
- hyperfine: `hyperfine 1.21.0`
- ledger: `Ledger 3.4.1-20251025, the command-line accounting tool`
- python: `Python 3.11.18`
- rustledger: `rledger 0.24.0`
- rustledger_commit: `b03a93bdee58`
- tackler: `tackler 26.10.1`
