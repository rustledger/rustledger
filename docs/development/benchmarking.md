# Benchmarking Guide

This document describes rustledger's benchmarking infrastructure, how to run benchmarks, and how to interpret results.

## Overview

rustledger uses multiple benchmarking systems for different purposes:

| System | Purpose | When to Use |
|--------|---------|-------------|
| **Criterion** | Micro-benchmarks for components | Local development, PR validation |
| **PR Benchmarks** | Quick comparison on pull requests | Automatic on PRs touching Rust code |
| **CI Comparison** | Compare against ledger, hledger, Tackler and Beancount 3 on hledger's journals; hledger 2 and Beancount 3 per booking method | Nightly (10K, 100K), weekly (1M), release validation |
| **Instruction counts** | Deterministic regression signal (cachegrind) | Nightly, on PRs, and locally via `scripts/instr-bench.py` |
| **Local Script** | Quick full-tool comparison | Before submitting performance PRs |

## Quick Start

### Micro-benchmarks (Criterion)

Run benchmarks for a specific crate:

```bash
# Core inventory operations
cargo bench -p rustledger-core

# Parser performance
cargo bench -p rustledger-parser

# BQL query engine
cargo bench -p rustledger-query

# Validation engine
cargo bench -p rustledger-validate

# Full pipeline (parse → validate → interpolate)
cargo bench -p rustledger
```

Run a specific benchmark:

```bash
cargo bench -p rustledger-parser -- parse_large
cargo bench -p rustledger-core -- inventory_merge
```

Results are saved to `target/criterion/` with HTML reports. Open `target/criterion/report/index.html` in a browser to view interactive charts.

### Full Tool Comparison (Local)

Compare rustledger against beancount, ledger, and hledger:

```bash
# Enter benchmark environment (downloads comparison tools)
nix develop .#bench

# Run comparison benchmark (default: 10,000 transactions)
./scripts/bench.sh

# Custom transaction count
./scripts/bench.sh 50000
```

## Benchmark Systems in Detail

### 1. Criterion Micro-benchmarks

Located in `crates/*/benches/`. Each crate has focused benchmarks:

#### rustledger-core (`inventory_bench.rs`)

- `inventory_add` - Adding positions to inventory
- `inventory_merge` - Merging two inventories
- `reduce_fifo/lifo/strict` - Cost basis reduction methods
- `inventory_units/book_value/at_cost` - Query operations

#### rustledger-parser (`parser_bench.rs`)

- `parse_small/medium/large` - Parsing different file sizes
- `parse_scaling` - Scaling behavior (10→1000 transactions)
- `tokenize_*` - Lexer-only performance
- `tokenize_vs_parse` - Lexer vs full parser comparison

#### rustledger-query (`query_bench.rs`)

- `query_simple_select` - Basic SELECT queries
- `query_where` - WHERE clause with regex
- `query_group_by` - Aggregation queries
- `query_balances` - Built-in BALANCES query
- `query_scaling` - Query scaling (100→5000 directives)

#### rustledger-validate (`validate_bench.rs`)

- `validate_valid` - Valid ledgers without errors
- `validate_with_errors` - Ledgers with validation errors
- `validate_balance_assertions` - Balance assertion checking

#### rustledger (`pipeline_bench.rs`)

- `pipeline_parse` - Parse-only baseline
- `pipeline_parse_validate` - Parse + validate
- `pipeline_full` - Full pipeline including interpolation
- `throughput` - Raw transaction throughput (10K transactions)

### 2. CI Comparison Benchmarks

**Workflow:** `.github/workflows/bench.yml`. Runner: `.github/bench/run_bench.py` (its header documents
every step). Tools and pinned versions: `.github/bench/install-tools.sh`. Method, tables and caveats
for readers: `docs/reference/performance.md`.

Modeled on hledger's [comparison of plain text accounting apps](https://hledger.org/PERFORMANCE.html#other-apps),
so the numbers can be set beside it.

**Triggers:**

- Nightly at 10:07 UTC (the quietest hour for PR CI): 10K and 100K transactions, plus the
  beancount-native shape at 10K and the booking-method ledger at 10K
- Weekly, Saturday 04:37 UTC (job `large`, own 180-minute timeout): 1M transactions, plus the
  native shape at 100K
- On release publication (the nightly job)
- Manual via `workflow_dispatch`; `large: true` adds the large job, and `large_txns` shrinks it for
  a dry run. Only `main` and releases publish to the `benchmarks` branch.

**Tools compared** (each version pinned, cached, and recorded in every history entry):
rustledger (this commit), Tackler, ledger, hledger and Beancount 3 (with beanquery). Beancount 2
was dropped in 2026-12; history entries from before then still hold its cells.

**The rustledger build** is the binary the release ships (#3206): a `build` job runs
`scripts/pgo-build.sh`, the release's own recipe (`[profile.release]`,
`--no-default-features --features mimalloc`, profile-guided optimization trained by
`scripts/pgo-train.sh` on `check`, reports, BQL queries and `format`), uploads the binary once, and both timing jobs download it. The
history records it as `versions.rustledger_build`, and the charts' versions line shows it.

**Test data:**

- hledger's synthetic journals, `generatejournal N 1000 10` (hledger's
  `examples/*txns-1kaccts.journal`): two-posting transactions over 1000 accounts and 26
  commodities, a cost on two postings in three, and one `P` price per transaction.
  `.github/bench/generatejournal.py` is a byte-for-byte port of hledger's
  `tools/generatejournal.hs`; every run regenerates `examples/1ktxns-100accts.journal` and fails
  unless it matches the copy at the pinned hledger commit (`HLEDGER_COMMIT`).
- ledger and hledger read the journal. rledger and beancount read
  `hledger --alias '/^/=Assets:' print --export -O beancount` of it; Tackler reads
  `hledger --alias '/^/=Assets:' print` with each description quoted (`'`), `@@` written as `=`,
  and no price directives. The alias is needed because the generated root accounts are hex
  numbers, which neither beancount nor Tackler accept.
- The `native` shape of `scripts/gen-profile-workload.py` (lots, metadata, balance assertions,
  prices), for rledger and beancount only.
- The booking-method ledger, `.github/bench/gen_booking.py N METHOD --seed S`: seeded buys of four
  commodities at varying costs and partial sells, one variant per `booking_method` (STRICT, FIFO,
  LIFO, HIFO, AVERAGE; STRICT's sells name their lots), and with `--hledger` the same transactions
  as an hledger 2 journal, the method as the brokerage account's `lots:` tag (STRICT as `SPECID`,
  each sell selecting its lots by `{DATE, COST}`). `check` only (`hledger check`, whose default
  `lots` check books every sale), cold only, rledger, beancount and hledger. Each method must load
  without errors in every tool, and each tool must agree with rledger on every balance (hledger
  also on every sale's gain; AVERAGE's to the cent, `BOOKING_ROUNDED_GAINS` in `run_bench.py`
  says why), or the job fails; Beancount's AVERAGE, which it does not implement, must fail with
  exactly that error (`KNOWN_UNSUPPORTED` in `run_bench.py`).

**Commands** (where the tool has one): flat balance (`rledger report FILE balances`,
`bean-query FILE 'select account, sum(position) group by account'`, `ledger balance --flat`,
`hledger balance`, `tackler --reports balance` with `type = "flat"`), print (`rledger report FILE journal`, `bean-query FILE print`, `ledger print`, `hledger print`, Tackler's `identity` export),
register (`rledger report FILE register`, `bean-query FILE journal`, `ledger register`,
`hledger register`, `tackler --reports register`) and check (`rledger check`, `bean-check`,
`ledger source`, `hledger check`, Tackler with no reports).

**Cold and warm:** every command is timed in both modes.

- **Cold**: `BEANCOUNT_DISABLE_LOAD_CACHE=1` turns off both rledger's and beancount's on-disk load
  caches and any cache file is deleted first, so every run parses the whole file. With the caches
  on, every run is a cache hit that never parses, so a parser regression only shows here.
- **Warm**: each tool's own cache on and written before the timed runs, then proven hit. beancount
  writes its pickle cache only for loads over 1 s, so `.github/bench/beancount_cache.py seed` writes
  it through beancount's own loader first, and `verify` fails the job unless the timed runs hit it.
  ledger, hledger and Tackler have no load cache: their warm run at 10K is a second measurement
  (kept so the website's 10K series keep every tool), and above 10K they are not run warm.

**Timing and memory:** each cell runs once under a watchdog that kills it past 5 minutes or 10 GB of
resident memory (recorded as `killed`, not a failure); that run's GNU time peak RSS is the cell's
memory. Then hyperfine times it again as many times as fit in 15 seconds, up to 10 at 10K and 2 at
100K; a cell that fits fewer than two (and every cell at 1M) is timed by that single run.

**Cross-check:** each tool's flat balance is normalized to (account, commodity) → amount and
compared exactly with hledger's, at 10K and 100K. A disagreement fails the job (allowlist with
reasons: `KNOWN_GAPS` in `run_bench.py`).

**Results location** (branch `benchmarks`, `.github/badges/`):

- `bench-history.json`: every cell of every run (per family, size, command, tool and mode), with
  the versions, runner, cross-check and load errors
- `validation-history.json`, `balance-history.json`: the README charts' series in their original
  flat shape (`<tool>_ms` cold, `<tool>_warm_ms` warm). Entries with `dataset` time hledger's 10K
  journal; entries without it the old generated ledger; entries without `"cache": "cold"` timed a
  cache hit (before #3103)
- `<chart>-light.svg`, `<chart>-dark.svg`, `<chart>.png` for `commands-chart`, `booking-chart`,
  `throughput-chart` and `memory-chart`, and `performance-tables.md`

### 3. PR Benchmarks

**Workflow:** `.github/workflows/bench-pr.yml`

**Triggers:**

- Pull requests to `main` that modify:
  - `crates/**/*.rs`
  - `Cargo.toml`
  - `Cargo.lock`

**What it measures:**

- Instruction counts (cachegrind) of the PR and its base over the whole workload suite
  (see [Instruction counts](#7-instruction-counts-deterministic)), with cumulative drift
  from the pinned baseline. Deterministic, so a 1% change is real; this is the signal to read.
- Wall clock and peak RSS of the PR's `rledger check` and its base's, built and measured in
  the same job (hyperfine, 10K transactions per shape, 20 runs / 3 warmup). Both come from
  the same runs (hyperfine 2's `memory_peak_resident`), so each is a mean ± stddev, and a
  difference in either gets a verdict only if it clears twice the standard error of the two
  means and is at least 5%

**Tools compared:**

- rustledger vs beancount only (ledger/hledger omitted for speed)

**Output:**

- Posts/updates a PR comment with results
- Shows speedup factor and peak RSS against beancount
- Marks each time and RSS change vs base: ✅ within noise, 🟢 faster / less, 🟡 slower / more,
  🔴 regression (over 10%)

(Criterion benchmarks are not run here; they are tracked separately on main branch pushes.)

### 4. Scaling Benchmarks

Folded into the CI comparison above: 10K and 100K nightly, 1M weekly. The throughput chart
(`throughput-chart.svg`: transactions per second against size, log scale, cold flat balance, one
line per tool) is drawn from the latest run at each size. The old opt-in 1K-50K `scaling` dispatch
input is gone.

### 5. Memory Profiling

Also part of the CI comparison: the peak RSS (GNU time) of every tool, size, command and mode, from
each cell's first run. `memory-chart.svg` draws the cold flat balance across sizes.

### 6. Local Comparison Script

**Script:** `scripts/bench.sh`

Mirrors the CI workflow for local development. Requires the benchmark nix shell:

```bash
nix develop .#bench
./scripts/bench.sh [transaction_count]
```

The script:

1. Builds `rledger` with `cargo build --release -p rustledger --no-default-features`, without
   the mimalloc allocator and profile-guided optimization the release and the CI comparison use,
   so it times a somewhat slower binary than users download (`scripts/pgo-build.sh` builds the
   shipped one)
1. Generates test ledgers (`.beancount` and `.ledger` formats)
1. Runs hyperfine with 10 runs, 3 warmups (validation and balance benchmarks), parse caches disabled
1. Outputs JSON and a formatted summary

### 7. Instruction counts (deterministic)

**Script:** `scripts/instr-bench.py` · **Workflows:** `profile.yml` (nightly), `bench-pr.yml` (PRs)

Wall clock on a shared runner moves about ±15% run to run, so it cannot see a 1–5% step, and
fifteen such steps compounded to +23% on `rledger check` without any benchmark noticing.
Instruction counts under `valgrind --tool=cachegrind` are a property of the binary and its
input: repeat runs agree to ~0.02% (the suite pins `RAYON_NUM_THREADS=1`, since idle rayon
workers spin for a scheduling-dependent number of instructions).

The suite runs the real `rledger` binary (`--features mimalloc`, as released) over:

| Workloads | What they cover |
|-----------|-----------------|
| `check/<shape>` for simple, investment, tagged, multicurrency, fifo, metadata | `rledger check` with the parse cache disabled |
| `check/hledger` | `rledger check`, cold, on hledger's benchmark journal at 100,000 transactions (`scripts/gen-hledger-perf-journal.py`): 27 commodities, a `price` directive per transaction, `@`/`@@` prices on two in three. Added after v0.24.0, so `perf-baseline.json` lists it under `excluded` until the v0.25.0 re-pin |
| `check-warm/simple` | the cache-hit path, separately |
| `format/simple`, `format/metadata`, `format/errors` | the formatter |
| `check/errors`, `check-json/errors` | error recovery and diagnostics (~10% junk lines, BOMs, stray CRs), text and JSON |
| `check/junkline`, `check-json/junkline` | one 8 KB junk line (text rendering was once quadratic in line length) |
| `query/journal/simple`, `query/groupby/{simple,investment}` | BQL |
| `query/arith/native`, `query/functions/native` | BQL expression work on every posting of the `native` ledger: arithmetic and comparisons (`number * 2 + 1, abs(number) > 5 WHERE number > 0 AND year(date) >= 2020`), and ten scalar functions with six comparisons. A journal or GROUP BY barely evaluates an expression per row, so a 17% regression here went unseen (#3625). Added after v0.25.0; their pins in `perf-baseline.json` are v0.25.0 measured by a `baseline_ref` dispatch (Rust 1.101.0, where the rest of the file says 1.100.0: `check/simple` differs by 0.03% between the two) |
| `report/holdings/{native,investment}` | `rledger report holdings`: each account's units and cost basis, summed from every lot it holds, on the two lot-heavy ledgers. Added after v0.25.0; their pins in `perf-baseline.json` are v0.25.0 measured by a `baseline_ref` dispatch (Rust 1.101.0, where the rest of the file says 1.100.0: `check/simple` differs by 0.03% between the two) |
| `report/register/hledger` | `rledger report register` on the `check/hledger` journal, as the cross-tool benchmark runs it: a running total over its 26 posted commodities after each of its 200,000 postings. Added after v0.24.0, so `perf-baseline.json` lists it under `excluded` until the v0.25.0 re-pin |
| `report/balances/hledger` | `rledger report balances` on the same journal, as the cross-tool benchmark runs it: every account's balance, written to a non-terminal stdout. Added after v0.24.0, so `perf-baseline.json` lists it under `excluded` until the v0.25.0 re-pin |
| `lsp/open-diagnostics/{simple,metadata}` | `rledger-lsp`: `didOpen` of the ledger until its `publishDiagnostics` |
| `lsp/format/{simple,metadata}` | `rledger-lsp`: open, then `textDocument/formatting` |
| `lsp/edit/simple` | `rledger-lsp`: open, one single-line `didChange` (a narration edit mid-file), and the debounced re-validation it triggers |
| `wasm/validate/{simple,metadata}`, `wasm/format/{simple,metadata}`, `wasm/query/simple` | the `rustledger-wasm` package: `validateSource`, `format`, `query` (BQL journal), in wasmtime fuel |
| `ffi/load/{simple,metadata}`, `ffi/query/simple`, `ffi/validate/simple`, `ffi/format/simple` | the FFI component (`rustledger:ledger@6.x`): `ledger.load`, `ledger.query` (BQL journal), `ledger.validate`, `format.format-source`, in wasmtime fuel |

The `lsp/` workloads run `rledger-lsp` (same profile; it is released without an allocator
feature) under cachegrind and play the editor with `scripts/instr_bench_lsp.py`, a stdlib
JSON-RPC client: `initialize`/`initialized`, the script above, then `shutdown`/`exit`. Each
count is the whole server process, startup to exit. The client never sleeps or polls: it
sends a message, then blocks reading the server's stdout until the reply or notification it
needs arrives, so the client's speed does not reach the count. The edit workload waits out
the 200 ms `DIAGNOSTICS_DEBOUNCE`, but the server parks in `select!` on an `at(deadline)`
timer (a futex wait, not a spin), so that wait costs no instructions. A clean shape that
starts producing diagnostics is recorded as `unexpected-diagnostics`, like a CLI workload's
`unexpected-exit`. `run` takes the server as `--rledger-lsp`; without it the `lsp/`
workloads are skipped (with a warning), which is how `bench-pr.yml` handles a base commit
whose `rledger-lsp` does not build. They were added after v0.24.0, so `perf-baseline.json`
lists them under `excluded` until the v0.25.0 re-pin measures them.

The `wasm/` and `ffi/` workloads count **wasmtime fuel**, not instructions: the number of
WebAssembly operators the guest executed, from instantiation to the end of the call.
Cachegrind on `wasmtime` would count wasmtime itself and the machine code Cranelift emitted for
the host CPU; fuel is a function of the `.wasm` bytes, the input and wasmtime's fuel rules only,
so it is exact: the same artifact on the same input gives the same fuel on any machine. The
harness is `fuel-bench` (`crates/rustledger-ffi-component-tests/src/bin/fuel-bench`). It runs
each workload three times (`--fuel-runs`) on fresh instances and reports `nondeterministic`
unless all three agree exactly, and it fixes everything else the guest can observe (no
environment, no files, a constant clock, a constant `wasi:random` stream, which seeds the
guest's `HashMap`s). Both surfaces measure the artifact as released:

- `ffi/`: the release `wasm32-wasip2` component, through its typed WIT exports.
- `wasm/`: `rustledger_wasm_bg.wasm` from `wasm-pack build --target web --release` (wasm-opt
  included), through the raw exports its JS glue calls. The harness plays the glue in Rust: it
  reads the generated `rustledger_wasm.js`, recognizes each import by its JS body, and keeps the
  JS values the module builds in a small model, so it can check the result (`valid: true`, no
  errors, a non-empty `formatted`). An import it does not model traps with its name, so a change
  that makes an export call into JS in a new way fails the workload instead of being measured
  against a wrong stub. Building the same functions for `wasip1` instead was rejected: it would
  measure a different build than the one embedders load.

Host work is not in the count: wasmtime lifting the component's results, the WASI calls, the JS
glue. Fuel follows the `.wasm` bytes exactly, including bytes that are not code: two component
builds of one commit whose only difference was the length of the embedded source paths (a
`rustc` wrapper remapping `~/.cargo/registry`) differed by 0.01–0.03% on the `ffi/` workloads,
presumably because the static data in front of the component's heap shifts its allocations. CI builds both
sides of a comparison with the same paths, and two such builds are byte-identical, so they agree
exactly; a PR that only changes message strings can still show a few hundredths of a percent. Fuel is recorded under its own `fuel` key in the results, in a separate `fuel` map in
`history.jsonl` and in `perf-baseline.json`, and in its own table in every report, so it is
never compared with an instruction count. A wasmtime bump can change fuel rules, as a toolchain
bump changes instruction counts; the results record the wasmtime version (from `Cargo.lock`)
and `drift` warns when it differs from the baseline's. `run` takes `--fuel-bench`, `--wasm-pkg`
and `--ffi-component`; a surface whose artifact is not given is skipped with a warning, which
is how `bench-pr.yml` handles a base that does not build it. The PR's `fuel-bench` measures
both sides, as valgrind does. These workloads, too, are `excluded` until the v0.25.0 re-pin.

`scripts/instr-bench.py list` prints the current list. Inputs come from
`scripts/gen-profile-workload.py` and are sized so that a regression to quadratic
behavior comes out as a large number, not a hung job; each workload also has a timeout, and
a timeout counts as a regression.

Run it locally (needs valgrind):

```bash
cargo build --profile profiling -p rustledger --no-default-features --features mimalloc --bin rledger
cargo build --profile profiling -p rustledger-lsp --bin rledger-lsp   # separately: see below
(cd crates/rustledger-wasm && wasm-pack build --target web --release --out-dir ../../wasm-pkg)
cargo build --release --target wasm32-wasip2 -p rustledger-ffi-component
cargo build --release -p rustledger-ffi-component-tests --bin fuel-bench
python3 scripts/instr-bench.py run --rledger target/profiling/rledger \
  --rledger-lsp target/profiling/rledger-lsp \
  --fuel-bench target/release/fuel-bench --wasm-pkg wasm-pkg \
  --ffi-component target/wasm32-wasip2/release/rustledger_ffi_component.wasm --out after.json
python3 scripts/instr-bench.py compare before.json after.json --baseline scripts/perf-baseline.json
```

Build the two binaries in separate `cargo build` invocations, as the workflows do: one
invocation unifies their features over the shared crates, which can change the `rledger` being
measured.

Compare numbers from the same environment only: counts include libc and the CPU features
detected at run time, so a local build differs from CI's by 1–2% on identical source (fuel
does not depend on the machine, only on the `.wasm` the toolchain produced). Compare
two local runs with each other, and CI with CI (the baseline is measured by CI for this reason).

**Nightly (`profile.yml`):** the counts go to `history.jsonl` on the `profiling` branch
(a `workloads` map per entry, alongside the original keys) and to the
[dashboard](https://rustledger.github.io/rustledger/), whose source is
`scripts/profiling-dashboard.html`. Each workload's `cachegrind.out` is uploaded for
`cg_annotate` / `cg_diff`.

**Drift gate:** the nightly compares the counts with `scripts/perf-baseline.json`, a pinned
baseline (a release, measured by CI with the current toolchain). Any workload more than 10%
above it fails the job and opens or updates a single `perf-drift` issue. When a cost is
accepted, or after a toolchain bump (counts move with the compiler), re-pin it: dispatch
`profile.yml` with `baseline_ref` set to the release tag, download the
`perf-baseline-candidate` artifact, and commit it as `scripts/perf-baseline.json` in a
reviewed PR.

**PRs (`bench-pr.yml`):** both sides run the suite in the same job and the comment shows the
change per workload (🟡 ≥ 1%, 🔴 ≥ 5%) and the drift from the baseline. Advisory: it never
fails the PR.

## Input Size Guidelines

When adding benchmarks, use sizes appropriate to the operation's complexity:

### Standard Transaction/Directive Sizes

| Category | Size | Use Case |
|----------|------|----------|
| tiny | 100 | Quick iteration during development |
| small | 1,000 | Default for CI and local testing |
| medium | 5,000 | Scaling behavior verification |
| large | 10,000 | Match CI comparison benchmark |
| xlarge | 50,000 | Stress testing and scaling limits |

### Domain-Specific Sizes

Different components have different complexity characteristics:

| Component | Recommended Sizes | Reasoning |
|-----------|-------------------|-----------|
| **Inventory** | [10, 100, 500, 1000] | Operations can be O(n²) in worst case |
| **Parser** | [10, 100, 500, 1000] | O(n) with lexer overhead |
| **Query** | [100, 500, 1000, 5000] | O(n) with aggregation |
| **Validate** | [100, 500, 1000, 5000] | O(n) per validation pass |
| **Pipeline** | [100, 500, 1000] + 10K throughput | End-to-end measurement |

Use the `_scaling` benchmark pattern for algorithmic complexity analysis:

```rust
fn bench_operation_scaling(c: &mut Criterion) {
    let mut group = c.benchmark_group("operation_scaling");

    // Use sizes appropriate to the operation's complexity
    for size in [100, 500, 1000, 5000] {
        let data = generate_test_data(size);
        group.throughput(Throughput::Elements(size as u64));
        group.bench_with_input(
            BenchmarkId::from_parameter(size),
            &data,
            |b, data| b.iter(|| operation(data)),
        );
    }

    group.finish();
}
```

## Adding New Benchmarks

### Criterion Benchmark

1. Add to the appropriate `benches/*.rs` file
1. Use `BenchmarkGroup` for related benchmarks
1. Include throughput metrics where applicable
1. Test multiple input sizes

```rust
fn bench_my_feature(c: &mut Criterion) {
    let mut group = c.benchmark_group("my_feature");

    for size in [100, 1000, 5000, 10000] {
        group.throughput(Throughput::Elements(size as u64));
        group.bench_with_input(
            BenchmarkId::new("operation", size),
            &size,
            |b, &size| {
                let data = generate_test_data(size);
                b.iter(|| my_operation(&data))
            },
        );
    }

    group.finish();
}
```

### CI Comparison Benchmark

For changes to the CI benchmark workflow, modify `.github/workflows/bench.yml`.
Consider adding new benchmarks only if they provide meaningful cross-tool comparison.

## Interpreting Results

### Criterion Output

```
my_benchmark/1000       time:   [1.2345 ms 1.2456 ms 1.2567 ms]
                        thrpt:  [795.74 Kelem/s 802.82 Kelem/s 810.05 Kelem/s]
                        change: [-2.5% -1.2% +0.1%] (p = 0.12 > 0.05)
                        No change in performance detected.
```

- **time**: [lower bound, estimate, upper bound] with 95% confidence
- **thrpt**: Throughput (elements per second)
- **change**: Comparison to previous run
- **p-value**: Statistical significance (< 0.05 = significant)

### CI Benchmark Results

View the benchmark charts on the `benchmarks` branch, each as `NAME-light.svg`, `NAME-dark.svg`
and a `NAME.png` fallback:

- `commands-chart` - the README's headline: `check`, `balance` and `register` at 100K side by
  side, a dot per run (hollow cold, solid warm) on one log time axis
- `booking-chart` - `check` on the booking ledger per booking method, rustledger, hledger and
  Beancount 3, a row per tool within each method
- `throughput-chart`, `memory-chart` - every size, one line per tool
- `performance-tables.md` - the result tables (also in each run's job summary)

`.github/bench/render_charts.py` writes all of them, drawing the SVG with `charts_svg.py` (no
dependencies) and the PNGs with `rsvg-convert` (`--png`). The design rules and the palette check
are in [Performance](../reference/performance.md#charts). To try a chart change locally, run it on
a run's `results-*` artifacts, or draw the charts from the published history:

```bash
python3 .github/bench/render_charts.py update --badges badges --png results-nightly.json results-large.json
git show origin/benchmarks:.github/badges/bench-history.json > bench-history.json
python3 .github/bench/render_charts.py render --history bench-history.json --out charts --png
```

## Performance Regression Detection

Wall-clock timings from `bench.yml` are **not** used to gate regressions. On shared runners
the run-to-run noise is about ±15%, as large as any threshold worth setting, so a
night-over-night comparison can neither catch a real 5% regression nor be trusted when it fires.
The workflow still prints the night-over-night change, as information.

Regressions are caught on deterministic instruction counts (cachegrind) by the `profile.yml`
workflow instead.

To investigate a regression:

1. Check the benchmark history charts
1. Run local Criterion benchmarks to isolate the component
1. Use `cargo flamegraph` for profiling (install separately via `cargo install flamegraph`)

## Nix Development Shells

### Default Shell (`nix develop`)

Standard development with Rust toolchain and pre-commit hooks.

### Benchmark Shell (`nix develop .#bench`)

Includes:

- All comparison tools (beancount, ledger, hledger)
- hyperfine for timing
- Python with beancount/beanquery (for bean-check and bean-query)
- Build dependencies for ledger (cmake, boost, gmp)

### Nightly Shell (`nix develop .#nightly`)

For fuzzing and nightly-only features:

- cargo-fuzz
- Nightly Rust toolchain

## Troubleshooting

### Criterion results vary too much

Ensure a stable environment:

```bash
# Disable CPU frequency scaling (Linux)
sudo cpupower frequency-set -g performance

# Close other applications
# Run multiple times to verify consistency
```

### CI benchmark shows regression but local doesn't

CI runners have different characteristics than local machines:

- Shared resources may cause variance
- Check if other tools also show variance
- Look at the trend over multiple days, not single runs

### Missing comparison tools in bench shell

The benchmark shell auto-downloads tools on first use:

```bash
# Force re-download
rm -rf .bench-tools
nix develop .#bench
```

## See Also

- [Testing](testing.md) - Test organization and fixtures
- [Criterion Documentation](https://bheisler.github.io/criterion.rs/book/)
