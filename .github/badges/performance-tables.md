Measured 2026-12-05 on `ubuntu26 20261129.15.1` (AMD EPYC 7763 64-Core Processor, 4 vCPUs, 15.6 GB). Seconds (the hyperfine mean; ¹ marks a single run) and peak RSS (GNU time). "(cached)" rows are warm runs, each a hit on the tool's own load cache.

#### Flat balance report

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 31 MB | 0.06s, 112 MB | 0.78s¹, 906 MB |
| rustledger | 0.02s, 59 MB | 0.13s, 154 MB | 1.5s¹, 922 MB |
| Tackler | 0.04s, 43 MB | 0.18s, 152 MB | 2.0s¹, 1.1 GB |
| hledger | 0.37s, 120 MB | 2.9s, 510 MB | 37s¹, 5.2 GB |
| Ledger | 0.38s, 48 MB | 42s¹, 352 MB | killed, over 5 min |
| Beancount 3 (cached) | 0.84s, 78 MB | 7.1s, 519 MB | 66s¹, 4.7 GB |
| Beancount 3 | 1.1s, 69 MB | 13s¹, 368 MB | 137s¹, 3.2 GB |

#### Print

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.05s, 113 MB | 0.82s¹, 906 MB |
| rustledger | 0.01s, 58 MB | 0.11s, 156 MB | 1.6s¹, 919 MB |
| Tackler | 0.02s, 37 MB | 0.22s, 152 MB | 2.8s¹, 1.1 GB |
| hledger | 0.41s, 117 MB | 4.0s, 542 MB | 53s¹, 5.2 GB |
| Beancount 3 (cached) | 0.97s, 78 MB | 10s¹, 518 MB | 112s¹, 4.7 GB |
| Beancount 3 | 1.4s, 70 MB | 16s¹, 390 MB | 182s¹, 3.5 GB |
| Ledger | 4.6s, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Register

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | 0.01s, 28 MB | 0.10s, 112 MB | 1.3s¹, 906 MB |
| rustledger | 0.02s, 58 MB | 0.15s, 156 MB | 2.1s¹, 962 MB |
| Tackler | 0.04s, 39 MB | 0.34s, 152 MB | 4.2s¹, 1.1 GB |
| hledger | 1.6s, 139 MB | 15s¹, 509 MB | 226s¹, 6.0 GB |
| Beancount 3 (cached) | 4.1s, 99 MB | 42s¹, 700 MB | killed cold |
| Beancount 3 | 4.2s, 100 MB | 45s¹, 709 MB | killed, over 5 min |
| Ledger | 13s¹, 3.8 GB | killed, over 10 GB | killed, over 10 GB |

#### Check (validate, no report)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger (cached) | <0.01s, 28 MB | 0.04s, 112 MB | 0.67s¹, 906 MB |
| rustledger | 0.01s, 57 MB | 0.10s, 156 MB | 1.4s¹, 904 MB |
| Tackler | 0.02s, 37 MB | 0.15s, 153 MB | 1.8s¹, 1.1 GB |
| hledger | 0.22s, 99 MB | 2.4s, 505 MB | 32s¹, 5.2 GB |
| Beancount 3 (cached) | 0.24s, 71 MB | 3.0s, 511 MB | 30s¹, 4.6 GB |
| Beancount 3 | 0.80s, 60 MB | 9.8s¹, 360 MB | 116s¹, 3.2 GB |

#### Throughput, first run (transactions per second, flat balance, cold)

| tool | 10K txns | 100K txns | 1M txns |
|---|---:|---:|---:|
| rustledger | 610k | 773k | 649k |
| Tackler | 275k | 546k | 498k |
| Ledger | 26k | 2k | killed |
| hledger | 27k | 35k | 27k |
| Beancount 3 | 9k | 8k | 7k |

#### Booking methods (10K transactions, `check`, cold)

| method | rustledger | Beancount 3 | Beancount / rustledger | balances agree |
|---|---:|---:|---:|---|
| STRICT | 0.03s, 52 MB | 1.8s, 66 MB | 54x | pass |
| FIFO | 0.03s, 50 MB | 1.5s, 60 MB | 51x | pass |
| LIFO | 0.03s, 52 MB | 1.6s, 60 MB | 56x | pass |
| HIFO | 0.03s, 52 MB | 1.5s, 60 MB | 50x | pass |
| AVERAGE | 0.04s, 50 MB | not supported |  | not run: beancount unsupported |

#### Beancount-native shape (rustledger and Beancount only)

Flat balance report:

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 37 MB | 0.17s, 153 MB |
| rustledger | 0.02s, 54 MB | 0.27s, 214 MB |
| Beancount 3 (cached) | 0.76s, 87 MB | 7.6s, 574 MB |
| Beancount 3 | 1.4s, 72 MB | 30s¹, 426 MB |

Check (validate, no report):

| tool | 10K txns | 100K txns |
|---|---:|---:|
| rustledger (cached) | 0.01s, 37 MB | 0.19s, 163 MB |
| rustledger | 0.02s, 56 MB | 0.30s, 208 MB |
| Beancount 3 (cached) | 0.27s, 80 MB | 3.7s, 566 MB |
| Beancount 3 | 1.1s, 63 MB | 27s¹, 419 MB |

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
- rustledger_build: `release-linux (fat LTO) + mimalloc + PGO, as shipped`
- rustledger_commit: `c0fca5ad10ec`
- rustledger_release: ``
- tackler: `tackler 26.10.1`
