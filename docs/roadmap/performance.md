# Performance

> Part of the [rustledger roadmap](./index.md).

rustledger is the fastest of the plain-text accounting tools we benchmark
(see [Performance](../reference/performance.md) for the nightly figures).
Performance is in **maintenance mode**: the job is to protect that lead, and
to chase only the bottlenecks profiling shows on real workloads.

## Now / In progress

| Item | Notes |
|------|-------|
| Protect the lead | Every PR's benchmark reports the per-workload instruction-count change (`scripts/instr-bench.py`, the real `rledger` binary under cachegrind), and the nightly `profile.yml` run fails and opens a `perf-drift` issue when a workload drifts more than 10% above `scripts/perf-baseline.json`. Keep the baseline re-pinned at each release and investigate every drift issue. |

## Next

| Item | Notes |
|------|-------|
| Parser and validation micro-optimizations | Continue the fast-path approach (zero-alloc collections, SIMD escape and scan, hand-rolled numeric parsing) for any hot spot profiling still surfaces. Each one gets a switch and a verify-mode check ([Fast-path switches](../development/verify-mode.md)). |

## Exploring / Later

Ideas that are not committed and may not pan out.

| Item | Notes |
|------|-------|
| Memory-mapped files for large ledgers | Optional `mmap` (via `memmap2`) above a size threshold, with a fallback to a normal read for smaller files. The payoff is concentrated in the largest files, where I/O dominates parse time. Gate on a benchmark with a representative large ledger. |
| Pre-size the query executor's maps | The hot maps already use `FxHashMap`. What's left is sizing the remaining query-executor maps with `with_capacity_and_hasher` on known-size inputs. Only if a profile shows rehashing. |
| Query-result caching / materialized views | Cache or pre-materialize results of repeated BQL queries (balance and inventory rollups) so dashboards and watch-mode workflows avoid recomputing from scratch. Needs an invalidation story tied to ledger changes. |
| Streaming / large-ledger handling | The loader already parses a file a chunk of items at a time and drops each chunk's syntax tree ([ADR-0011](../reference/adr/0011-streamed-loader-parse.md)), and the load cache is written to disk as a stream, but the full directive set is still held in memory through booking and validation. Ledgers beyond comfortable memory budgets would need streaming validation and chunked computation as well. Depends on demand for 1M+ transaction files. |
| Further parallelism | A large file is already parsed on up to 4 threads ([ADR-0011](../reference/adr/0011-streamed-loader-parse.md#parallel-regions-3191)), a ledger of 16,384 directives or more is booked on up to 4 threads, and validation runs in parallel only above a size threshold. Extend parallelism into other independent stages only where profiling shows multi-core headroom, keeping order-sensitive steps sequential. |

Incremental LSP reparse moved to [The Engine for Tools and Agents](./engine.md)
(Exploring).

## Notes

- Measure each change with `scripts/instr-bench.py`. `cargo bench --bench pipeline_bench` remains for wall-clock Criterion runs. See [Benchmarking](../development/benchmarking.md).
- Per-subsystem cachegrind harnesses exist as `profile_*` examples (`pipeline` / `query` / `booking` / `validate` / `format` / `import`): build with `--profile profiling`, then run under `valgrind --tool=cachegrind` and `cg_annotate`.
- The booking lot inventory's `imbl::Vector` cost (about 20% on cost-heavy ledgers) is a **deliberate** trade for O(1) BQL JOURNAL snapshots (#1086, documented on `core::Inventory`). It is not a target; don't revert it to `Vec`.

---

Shipped performance work: see [CHANGELOG](https://github.com/rustledger/rustledger/blob/main/CHANGELOG.md).
