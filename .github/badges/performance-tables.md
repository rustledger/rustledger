Measured 2026-12-02 on `ubuntu26 20261129.15.1` (AMD EPYC 7763 64-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.04s, 42 MB | 0.23s, 153 MB |
| rustledger (cached) | 0.05s, 24 MB | 0.29s, 111 MB |
| rustledger | 0.08s, 28 MB | 0.48s, 113 MB |
| hledger | 0.52s, 110 MB | 3.6s, 506 MB |
| ledger | 0.61s, 48 MB | 58s¹, 352 MB |
| beancount 2 (cached) | 0.71s, 74 MB | 5.9s, 514 MB |
| beancount 3 (cached) | 0.92s, 78 MB | 6.7s, 518 MB |
| beancount 2 | 1.4s, 65 MB | 13s¹, 364 MB |
| beancount 3 | 1.6s, 70 MB | 14s¹, 368 MB |

#### Print

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.03s, 37 MB | 0.29s, 153 MB |
| rustledger (cached) | 0.07s, 24 MB | 0.64s, 111 MB |
| rustledger | 0.09s, 28 MB | 0.78s, 113 MB |
| hledger | 0.58s, 106 MB | 5.7s, 539 MB |
| beancount 2 (cached) | 0.78s, 74 MB | 7.7s¹, 514 MB |
| beancount 3 (cached) | 1.2s, 78 MB | 11s¹, 518 MB |
| beancount 2 | 1.5s, 64 MB | 15s¹, 363 MB |
| beancount 3 | 1.9s, 70 MB | 19s¹, 390 MB |
| ledger | 5.9s, 3.8 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.05s, 38 MB | 0.43s, 153 MB |
| rustledger (cached) | 0.14s, 26 MB | 1.4s, 155 MB |
| rustledger | 0.16s, 29 MB | 1.5s, 168 MB |
| hledger | 3.1s, 138 MB | 30s¹, 505 MB |
| beancount 2 (cached) | 4.2s, 109 MB | 43s¹, 840 MB |
| beancount 2 | 4.7s, 110 MB | 48s¹, 850 MB |
| beancount 3 (cached) | 5.2s, 99 MB | 52s¹, 700 MB |
| beancount 3 | 5.8s, 100 MB | 58s¹, 709 MB |
| ledger | 17s¹, 3.8 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| Tackler | 0.02s, 37 MB | 0.19s, 152 MB |
| rustledger (cached) | 0.03s, 25 MB | 0.26s, 112 MB |
| rustledger | 0.05s, 28 MB | 0.40s, 114 MB |
| beancount 2 (cached) | 0.24s, 68 MB | 2.9s, 508 MB |
| beancount 3 (cached) | 0.27s, 71 MB | 3.0s, 511 MB |
| hledger | 0.30s, 93 MB | 2.9s, 500 MB |
| beancount 2 | 0.96s, 58 MB | 11s¹, 357 MB |
| beancount 3 | 1.1s, 60 MB | 12s¹, 360 MB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger | 130k | 210k |
| Tackler | 225k | 428k |
| ledger | 16k | 2k |
| hledger | 19k | 28k |
| beancount 3 | 6k | 7k |
| beancount 2 | 7k | 7k |

#### Beancount-native shape (rustledger and beancount only)

Flat balance report:

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.04s, 23 MB |
| rustledger | 0.06s, 28 MB |
| beancount 2 (cached) | 0.54s, 83 MB |
| beancount 3 (cached) | 0.69s, 87 MB |
| beancount 2 | 1.5s, 67 MB |
| beancount 3 | 1.7s, 72 MB |

Check (validate, no report):

| tool | 10K txns |
|---|---:|
| rustledger (cached) | 0.04s, 23 MB |
| rustledger | 0.06s, 29 MB |
| beancount 2 (cached) | 0.26s, 77 MB |
| beancount 3 (cached) | 0.30s, 80 MB |
| beancount 2 | 1.2s, 61 MB |
| beancount 3 | 1.4s, 64 MB |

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
- rustledger_commit: `d777fb270af0`
- tackler: `tackler 26.10.1`
