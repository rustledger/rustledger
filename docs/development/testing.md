# Testing Guide

This document describes rustledger's testing infrastructure, how to run tests, and how to add new tests.

## Overview

rustledger uses multiple testing systems for different purposes:

| System | Purpose | When to Use |
|--------|---------|-------------|
| **Unit Tests** | Test individual functions/modules | During development |
| **Integration Tests** | Test crate-level behavior | Before PRs |
| **Property Tests** | Verify invariants with random inputs | Algorithm changes |
| **TLA+ Specs** | Formal verification of critical algorithms | Booking/inventory changes |
| **Compatibility Tests** | Compare against Python beancount | Every PR and nightly |
| **Drift guards** | Assert that two surfaces, or rustledger and beancount, agree | Changes to any surface or shared logic |
| **Fuzzing** | Find crashes and green/red, streamed/whole and format divergences | Every PR (replay) and nightly (discovery) |
| **Mutation Testing** | Find code the tests do not exercise | Monthly, and PRs to verified modules |
| **Instruction counts** | Catch performance drift | Nightly, and every PR's benchmark comment |

## Quick Start

### Run All Tests

```bash
# All tests (default features)
cargo test

# All tests with all features
cargo test --all-features

# Specific crate
cargo test -p rustledger-core
cargo test -p rustledger-parser
cargo test -p rustledger-query
```

### Run Specific Test Types

```bash
# Unit tests only (skip integration)
cargo test --lib

# Integration tests only
cargo test --test '*'

# Property tests (longer running)
cargo test --all-features proptest

# Run tests matching a pattern
cargo test inventory
cargo test parse_transaction
```

## Test Organization

### Directory Structure

```
rustledger/
├── crates/
│   ├── rustledger-core/
│   │   ├── src/
│   │   │   └── inventory.rs        # Unit tests in #[cfg(test)] modules
│   │   └── tests/
│   │       ├── property_tests.rs   # Proptest-based tests
│   │       ├── tla_proptest.rs     # TLA+ invariant verification
│   │       └── tla_fifo_bug_test.rs
│   ├── rustledger-parser/
│   │   └── tests/
│   │       └── parser_integration_test.rs
│   ├── rustledger-query/
│   │   └── tests/
│   │       └── bql_integration_test.rs
│   ├── rustledger-validate/
│   │   └── tests/
│   │       ├── validation_integration_test.rs
│   │       └── tla_proptest.rs
│   ├── rustledger-loader/
│   │   └── tests/
│   │       ├── loader_test.rs
│   │       └── fixtures/           # Per-crate fixtures
│   ├── rustledger-plugin/
│   │   └── tests/
│   │       └── native_plugins_test.rs
│   └── rustledger/
│       └── tests/
│           ├── integration_test.rs
│           └── fixture_tests.rs
├── tests/
│   ├── fixtures/                   # Parser and example fixtures
│   │   ├── booking-scenarios.beancount
│   │   ├── validation-errors.beancount
│   │   ├── syntax-edge-cases.beancount
│   │   ├── examples/
│   │   ├── lima-tests/
│   │   └── python-plugins/
│   ├── compatibility/
│   │   ├── files/                  # ~800 files (gitignored, fetched on demand;
│   │   │                           #   only files/plugins/ is committed)
│   │   ├── README.md
│   │   ├── sources.toml
│   │   ├── bql-queries.toml
│   │   └── exclusions.toml
│   ├── baselines/
│   └── regressions/
├── spec/
│   └── tla/                        # TLA+ specifications
│       ├── FIFOCorrect.tla
│       ├── Conservation.tla
│       └── ...
└── scripts/
    ├── compat-bql-test.py          # BQL compatibility tests
    └── fetch-compat-test-files.sh  # Download full test suite
```

### Test Types by Crate

| Crate | Unit | Integration | Property | TLA+ |
|-------|:----:|:-----------:|:--------:|:----:|
| rustledger-core | Yes | - | Yes | Yes |
| rustledger-parser | Yes | Yes | Yes | - |
| rustledger-query | Yes | Yes | Yes | Yes |
| rustledger-validate | Yes | Yes | Yes | Yes |
| rustledger-loader | Yes | Yes | - | - |
| rustledger-plugin | Yes | Yes | Yes | Yes |
| rustledger-booking | Yes | Yes | Yes | Yes |
| rustledger | Yes | Yes | - | - |

## Test Systems in Detail

### 1. Unit Tests

Located in `#[cfg(test)]` modules within source files. Test individual functions and edge cases.

```rust
// In src/inventory.rs
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_add_position() {
        let mut inv = Inventory::new();
        inv.add(Position::simple(Amount::new(dec!(100), "USD")));
        assert_eq!(inv.len(), 1);
    }
}
```

**Run:**

```bash
cargo test -p rustledger-core inventory
```

### 2. Integration Tests

Located in `crates/*/tests/`. Test crate-level functionality with realistic inputs.

**Key integration tests:**

- `parser_integration_test.rs` - Parser with snapshot testing (insta)
- `bql_integration_test.rs` - BQL query execution
- `validation_integration_test.rs` - Full validation pipeline
- `loader_test.rs` - File loading and includes
- `native_plugins_test.rs` - Plugin registration and execution

**Run:**

```bash
cargo test -p rustledger-parser --test parser_integration_test
cargo test -p rustledger-query --test bql_integration_test
```

### 3. Property Tests (Proptest)

Use random inputs to verify invariants hold across many cases.

Located in:

- `crates/rustledger-core/tests/property_tests.rs`
- `crates/rustledger-core/tests/tla_proptest.rs`
- `crates/rustledger-validate/tests/tla_proptest.rs`
- `crates/*/tests/pipeline_invariants.rs` — pipeline invariant property suites
  (parser, query, validate, booking, plugin)
- `crates/{rustledger-query,rustledger-plugin,rustledger-booking}/tests/tla_proptest.rs`

**Example:**

```rust
proptest! {
    #[test]
    fn inventory_units_always_non_negative(
        amounts in prop::collection::vec(1i64..100, 1..10)
    ) {
        let mut inv = Inventory::new();
        for a in amounts {
            inv.add(Position::simple(Amount::new(Decimal::from(a), "USD")));
        }
        // Invariant: all positions have positive units
        for pos in inv.iter() {
            prop_assert!(pos.units().number() > Decimal::ZERO);
        }
    }
}
```

**Run:**

```bash
cargo test -p rustledger-core proptest
cargo test -p rustledger-validate proptest
```

### 4. TLA+ Model Checking

Formal specifications in `spec/tla/` verify critical algorithms:

| Spec | Purpose |
|------|---------|
| `Conservation.tla` | Value conservation in transactions |
| `DoubleEntry.tla` | Double-entry bookkeeping invariant |
| `FIFOCorrect.tla` | FIFO booking method correctness |
| `LIFOCorrect.tla` | LIFO booking method correctness |
| `AVERAGECorrect.tla` | Average cost booking |
| `Interpolation.tla` | Missing amount interpolation |
| `ValidationCorrect.tla` | Validation rules |

**Run locally (requires Java):**

```bash
# In nix develop
java -jar ~/tla2tools.jar -config spec/tla/Conservation.cfg spec/tla/Conservation.tla
```

**CI:** Runs on changes to `spec/tla/`, `inventory.rs`, or booking code.

**Proptest integration:** TLA+ invariants are also verified via proptest:

```bash
cargo test -p rustledger-core tla_proptest
```

### 5. Compatibility Tests

Compare rustledger against Python beancount to ensure identical behavior.
The `compat.yml` workflow runs on every PR, on pushes to `main` and nightly,
in four jobs:

| Job | What it compares |
|-----|------------------|
| `compatibility-test` | `rledger check` and BQL over the corpus, booked values, and the booking, budget, capital-gains and returns fuzzers against beancount |
| `python-gated-cargo-tests` | Cargo test suites that need Python tools (beancount, beanprice, beancount-options, the CPython WASI runtime): `upstream_checks_test`, `plugin_conformance`, `options_plugins_parity`, `bean_price_compat`, the lexer drift test and others |
| `parse-error-parity` | Where beancount 3.2.3 and rledger report syntax errors (`scripts/compat-parse-error-parity.py`) |
| `semantic-parity` | What beancount 3.2.3 and rledger make of each ledger after a full load: booking, interpolation, prices, tolerances, pads and balances, options and plugins (`scripts/compat-semantic-parity.py`) |

Every check beancount can report has a row in the upstream check table
saying what rledger does about it; see [Upstream checks](../reference/upstream-checks.md).

**Test corpus (~800 files):** Most files are downloaded on demand; only
`tests/compatibility/files/plugins/` is committed in-tree.

```bash
# Inside nix develop — download the corpus first
./scripts/fetch-compat-test-files.sh
```

The script fetches each upstream repository at a commit it pins, so the
corpus is the same everywhere and the baselines in `tests/baselines/` fail
on any file they do not pin. Taking newer upstream files is a pin bump
(`--bump`) that regenerates those manifests in the same PR; see
`tests/baselines/README.md` ("Bumping the pins").

The compat suite itself is driven by the `compat.yml` workflow, which builds
`rledger` and compares its output against Python beancount over the fetched
corpus.

**BQL compatibility:**

```bash
python3 scripts/compat-bql-test.py \
  --corpus tests/compatibility/bql-queries.toml \
  --rledger ./target/release/rledger
```

**CI:** `.github/workflows/compat.yml`, on every PR and nightly at 3 AM UTC.

### 6. Drift Guards

When two code paths compute the same thing (a surface that cannot call
`rledger check`'s pipeline directly, or the tree parse and the tree-less one),
a test asserts that they agree on real inputs. A guard must compare the exact
observable, so a future divergence fails it.

| Guard | Compares |
|-------|----------|
| `rustledger-surface-parity-tests` (`surface_parity`) | Every ledger of the corpus through `rledger check`, WASM, the FFI component and the LSP; diagnostics compared exactly, with an allowlist that gives each legitimate difference a reason and fails once it is no longer needed |
| `rustledger-loader/tests/surface_agreement` | One hand-written case per shape that broke a surface before |
| `query_report_realization_parity_test` | `rledger query` against `rledger report` |
| `streamed_parse_parity`, `fuzz_streamed_eq_whole` | The streamed and parallel parse against the whole-tree parse |
| `fuzz_green_eq_red` | The parser's green tree against its red-tree conversion |
| `fuzz_format_roundtrip` and the formatter round-trip properties | That formatting never changes what a file means |
| `skill_drift_test` | Every `rledger` command and flag the agent skill in `skills/rledger/` names, against the CLI. Whether the skill *helps* is measured separately by the [agent skill evals](skill-evals.md) |
| Verify mode (`RLEDGER_VERIFY=1`, the nightly `verify-mode` job) | Every performance fast path against its canonical path, in the release binary; see [Fast-path switches and verify mode](verify-mode.md) |

### 7. Random-Ledger Differentials

The checks above run on fixed inputs, and fuzzing mostly feeds the parser
malformed text. `scripts/gen-random-ledger.py` writes rich, *valid* ledgers
from a seed instead, and `scripts/random-ledger-diff.py` compares what
rledger makes of them two ways.

The generator is a pure function of `--seed`, `--size` and `--mix` (no clock,
no environment): the same arguments give the same bytes. A ledger is several
files (`main.beancount` includes `accounts.beancount` and one
`journal/<year>.beancount` per year), and can hold:

- lots at a per-unit, total or compound (`#`) cost, with lot dates and
  labels, under every booking method (global and per-account `open`):
  STRICT, FIFO, LIFO, HIFO, AVERAGE and NONE; partial, multi-lot and
  exhausting sales; STRICT naming lots by cost, date or label; lot transfers;
  merged lots; opening lots held short by equity;
- elided amounts, `@` and `@@` prices, three currencies with conversions;
- `pad` with `balance`, `balance` exact and with `~` tolerances, residuals
  inside the inferred tolerance;
- tags, links, metadata, `pushtag` / `pushmeta`, notes, events, a closed
  account;
- same-day ties (more per day as the size grows, so a large ledger takes the
  parallel parse and booking paths);
- amounts with up to 25 decimal places, every total kept within 28
  significant digits;
- the plugins `implicit_prices`, `check_closing`, `auto_accounts`,
  `sellgains`, `check_commodity`, `leafonly`, `check_drained` and
  `noduplicates`.

It simulates the ledger as it writes it, so every ledger passes
`rledger check` and `bean-check`, unless `--error <shape>` asks for exactly
one error (an unbalanced transaction, a failing balance, an unopened or
closed account, an oversold lot, an ambiguous STRICT match). The `python`
mix leaves out the totals beancount rounds differently by design (totals
that do not divide evenly); `python-average` is `python` with AVERAGE
booking weighted heavily; `tolerance` is `python` with tolerance options and
elided amounts (below).

The `tolerance` mix draws `inferred_tolerance_default` (none, `*:q`, per
currency, or both), `tolerance_multiplier` (0.05 to 1.5) and
`infer_tolerance_from_cost`, which then apply to every shape, and adds
postings that leave an amount for booking to find: a number without its
currency (`Assets:X  -12.3456`, the account's one currency), a price or a
cost without units (`Assets:X  @ 1.25 USD`, `Assets:X  {41.25 USD}`), a
units currency alone (`Assets:X  EUR @ 1.25 USD`), a price number without
its currency (`@ 1.25`, `EUR @ 1.25`, `50.00 EUR @ 1.25`), and whole
numbers whose quotient does not terminate (`EUR @ 17374 USD` against
`-3552760 USD`, `7 EUR @ USD`): the shapes of #3413, #3414 and #3421. The
generator books each transaction of such a ledger against a model of
beancount's tolerance inference, interpolation grid and balance check, so it
knows each filled-in number and writes no transaction beancount would
reject. Where that rejection is a deliberate deviation it skips the
transaction and counts it in `manifest.json` (`avoid_b20`: beancount rounds
to a grid its own check then rejects, B-20; `avoid_b4`: its 28-digit weight
of a quotient misses a total with no tolerance, B-4; `avoid_b9`). It writes
no sale with its units elided (B-6) and no `balance` of a 28-digit quotient
(rledger keeps a 29th digit). The check lowers the two it does write: a lot
bought with its units elided, which beancount leaves undated (B-10), gets
its date written for beancount, and a 28-digit quotient compares to within
one unit in its last place (B-4).

Beancount refuses every sale from an AVERAGE account (B-15), so the `python`
check cannot compare an AVERAGE ledger as written. It compares an equivalent
one instead: above each AVERAGE sale the generator writes a comment,
`; rl-average-pool <account> <commodity> <units> <total> <currency>`, and the
check gives beancount the ledger with each comment expanded into a
transaction that sells the whole pool at its lots' own costs and buys it back
as one lot at the pool's total cost (<span v-pre>`{{T}}`</span>), with the AVERAGE accounts
booked STRICT. Beancount divides out the average itself, so its booked sale
cost, interpolated gain, cash and balances are an independent answer to
rledger's pool; the added transactions are left out of the comparison. This
needs an average that terminates, so the generator steers each buy into a
non-empty pool to a quantity that keeps it so, in every `python` mix and in
nine ledgers in ten of the others (`average_pools` in `manifest.json`).
The rest keep repeating averages for the `fastpath` check, and only those are
masked by B-15.

The two checks:

| Check | Compares |
|-------|----------|
| `fastpath` | rledger with every fast path on (the default) against every one switched off, and with `--each` against each one off on its own; byte for byte over `check` (text and JSON), a BQL dump of every posting with its location, booked cost, price, weight and running balance, `report balances / balsheet / income / register / holdings`, the same reports with `--from` / `--to` on the sale days the generator marks, and an `OPEN ON ... CLOSE ON` query. The default run is repeated once to tell nondeterminism apart, and a panic, or a report that refuses a ledger `check` accepts, is a finding whatever the other paths do. The switches are listed in `scripts/random-ledger-switches.txt`, one `NAME=VALUE` per line. |
| `python` | rledger against beancount 3.2.3 / beanquery 0.2.0: whether each rejects the ledger and with which kinds of error, the booked postings, the per-account balances and the price entries. Everything is normalized by `scripts/compat-values.py`'s own functions. The only differences masked are deliberate deviations from [the compatibility report](../reference/compatibility.md), each by its ID (`B-1`, `B-3`, `B-15`) with a predicate that must explain the whole difference, and, field by field, `B-4`'s 28th digit; `B-10` and `B-15` are compared through a lowered ledger instead. |

Every divergence is minimized (blocks are removed while the same divergence
persists; the ledger is flattened to one file when that keeps it), and the
seed and both ledgers are kept under `--out`:

```bash
# Inside nix develop
cargo build --release -p rustledger --no-default-features --bin rledger
python3 -I scripts/gen-random-ledger.py --seed 7 --size 400 --out /tmp/l7
python3 -I scripts/random-ledger-diff.py fastpath --rledger target/release/rledger \
    --seeds 1-200 --each --error-every 10 --big-every 100 --out /tmp/rl-fast
# A venv with beancount==3.2.3 beanquery==0.2.0:
venv/bin/python -I scripts/random-ledger-diff.py python --rledger target/release/rledger \
    --seeds 1-50 --out /tmp/rl-python
```

The nightly `random-ledgers.yml` workflow runs both on fresh seeds (and a
small fixed range on pull requests that touch the scripts). It asserts that
beancount and beanquery are installed at those versions before anything
runs, so it cannot skip, and on a divergence it fails, names the seed, and
attaches the generated and minimized ledgers.

## Test Fixtures

### Parser Fixtures (`tests/fixtures/`)

| File | Purpose |
|------|---------|
| `booking-scenarios.beancount` | Cost basis booking edge cases |
| `validation-errors.beancount` | All validation error types |
| `syntax-edge-cases.beancount` | Parser edge cases |
| `examples/` | Complete example ledgers |
| `lima-tests/` | beancount-parser-lima test cases |
| `python-plugins/` | Python plugin compatibility fixtures |

### Crate Fixtures (`crates/*/tests/fixtures/`)

Per-crate test data:

- `rustledger-loader/tests/fixtures/` - Include paths, cycles, errors
- `rustledger/tests/fixtures/` - CLI integration test files

### Compatibility Fixtures (`tests/compatibility/files/`)

Most of the corpus is downloaded on demand and gitignored. The only category
committed in-tree is:

- `plugins/` - Plugin configuration fixtures

The downloaded corpus (~800 files) is organized by upstream source under
`files/` (e.g. `beancount-v2/`, `beancount-v3/`, `fava/`).

## CI Workflows

| Workflow | Trigger | Tests Run |
|----------|---------|-----------|
| `ci.yml` | Push, PR | `cargo nextest run --all-features` (plus `cargo test --doc`) |
| `compat.yml` | Push to `main`, PR, nightly (3 AM UTC) | Compatibility suite, Python-gated cargo tests, parse-error and semantic parity |
| `tla.yml` | Changes to TLA+/`inventory.rs`/booking | TLA+ model checking |
| `mutation.yml` | Monthly / PR to verified modules | Mutation testing (`cargo-mutants`, see below) |
| `fuzz.yml` | Nightly / PR to parser, query, booking | Fuzzing (see below) |
| `miri.yml` | Weekly | Miri (undefined-behavior checks) |
| `kani.yml` | Weekly / PR to core, booking | Kani model checking |
| `plugin-platforms.yml` | Nightly | Plugin conformance on macOS and Windows |
| `skill-evals.yml` | Manual only | Agent skill evals, with and without the skill, per model (see [Agent skill evals](skill-evals.md)) |
| `profile.yml` | Nightly | Instruction counts of the real `rledger` binary, gated against `scripts/perf-baseline.json` (see [Benchmarking](benchmarking.md)) |

### Mutation testing

`mutation.yml` mutates `rustledger-core`, `-parser`, `-booking`, `-validate`,
`-loader` and `-plugin` monthly, each package in its own sharded jobs, and
`rustledger-core` on a PR that touches a verified module. A shard fails when
cargo-mutants' unmutated baseline does not pass or when it tested no mutants,
so a run that could not test anything no longer goes green (#3220).
`.cargo/mutants.toml` holds the shared settings (`copy_vcs = true`, since the
parser's lexer drift test runs `git ls-files`), so a local
`cargo mutants -p <crate>` runs the same way.

### Fuzzing: gate on PRs, discovery at night

`fuzz.yml` runs in two modes, and the difference is deliberate.

**On a PR** it replays the whole corpus (`-runs=0`) and then mutates for 30
seconds. Replaying answers the question a PR actually needs answered: did this
change break an input the fuzzer already knows is interesting? That takes
seconds. It will *not* find a new bug in new code, and it is not meant to.

**Nightly** it mutates for 30 minutes per target, minimizes the result with
`cargo fuzz cmin`, and commits it to the `fuzz-corpus` data branch. Every PR
afterwards replays that stronger corpus. This is what makes the short PR run
defensible: discovery still happens, just on a schedule where latency is free.

#### When the fuzzer finds a crash

Commit the crashing input, alongside the fix, to:

```
crates/<crate>/fuzz/regressions/<target>/
```

Those files are seeded into every run, on top of whatever the corpus branch
holds. The corpus branch is machine-maintained and minimized, so an input left
only there can be dropped by a later `cmin`; an input in `regressions/` is
permanent. That is the difference between "we fixed it" and "it cannot come
back".

#### Running a target locally

```bash
cargo +nightly fuzz run fuzz_parse                    # fuzz until interrupted
cargo +nightly fuzz run fuzz_parse -- -runs=0         # replay the corpus, then exit
cargo +nightly fuzz run fuzz_parse -- -max_total_time=60
```

Targets: `fuzz_parse`, `fuzz_parse_line`, `fuzz_green_eq_red`,
`fuzz_streamed_eq_whole`, `fuzz_format_roundtrip` (rustledger-parser),
`fuzz_options`, `fuzz_include_path` (rustledger-loader), `fuzz_query_parse`,
`fuzz_query_execute` (rustledger-query), `fuzz_booking` (rustledger-booking),
`fuzz_input_entry` (rustledger-ffi-wasi).

Some regression directories are also replayed under `cargo test`
(`green_equals_red_on_fuzz_regressions` replays
`crates/rustledger-parser/fuzz/regressions/fuzz_green_eq_red/`), so a fixed
input is checked by every test run, not only by the fuzz job.

## Adding New Tests

### Unit Test

Add to the `#[cfg(test)]` module in the source file:

```rust
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_my_feature() {
        // ...
    }
}
```

### Integration Test

Create or add to `crates/<crate>/tests/<name>_test.rs`:

```rust
use rustledger_core::*;

#[test]
fn test_integration_scenario() {
    // ...
}
```

### Property Test

Add to `crates/<crate>/tests/property_tests.rs`:

```rust
use proptest::prelude::*;

proptest! {
    #[test]
    fn my_invariant_holds(input in any::<u32>()) {
        // ... property assertions
    }
}
```

### Fixture File

1. Determine the appropriate location:

   - Parser/syntax: `tests/fixtures/`
   - Committed compatibility plugin fixtures: `tests/compatibility/files/plugins/`
   - Crate-specific: `crates/<crate>/tests/fixtures/`

1. Create a minimal `.beancount` file that reproduces the case

1. Update `tests/compatibility/sources.toml` if adding compatibility files

### TLA+ Specification

1. Create `spec/tla/MySpec.tla` with the specification
1. Create `spec/tla/MySpec.cfg` with model configuration
1. Add model check step to `.github/workflows/tla.yml`
1. Optionally add proptest integration in `tla_proptest.rs`

## Test Conventions

- **Hermetic environment.** A test that writes files uses its own temporary
  directory (`tempfile::tempdir()`), never a shared path. A test never
  asserts what the developer's machine holds ("stdout is not a TTY", "no
  `~/.config/rledger` exists", "this env var is unset"): inject the input
  instead, and never `set_var` in tests that run in parallel.
- **Availability-gated tests fail loudly somewhere.** A test that skips when
  a tool (beancount, beanprice, the CPython WASI runtime) is missing must
  run in the `python-gated-cargo-tests` job, which asserts that the tools
  are present before it runs and fails if the log shows a skip. Add a new
  gated suite to that job.
- **Timing tests compare ratios, not times.** A "linear, not quadratic"
  test times an input and one four times its size, asserts a bound well
  below the quadratic ratio (9x against 16x), and retries a few times, so a
  scheduling stall on a shared runner does not fail it. No absolute time
  bounds.
- **Process-wide counters run alone.** A test that asserts on a process-wide
  counter runs in a child process of the test binary, so other tests'
  work in the same process cannot satisfy it.
- **Every Python deviation is pinned.** A deliberate difference from
  beancount gets a regression test, as the
  [compatibility policy](https://github.com/rustledger/rustledger/blob/main/AGENTS.md#python-compatibility-policy)
  describes.

## Snapshot Testing

Parser tests use `insta` for snapshot testing:

```rust
#[test]
fn test_parse_transaction() {
    let result = parse("2024-01-01 * \"Test\"\n  Assets:Cash 100 USD");
    insta::assert_debug_snapshot!(result);
}
```

**Update snapshots:**

```bash
cargo insta review
```

## Test Coverage

Generate coverage report:

```bash
# Using cargo-llvm-cov
cargo llvm-cov --all-features --html
open target/llvm-cov/html/index.html
```

## Troubleshooting

### Tests timeout or run slowly

Property tests can take longer. Set a shorter case count:

```bash
PROPTEST_CASES=10 cargo test proptest
```

`PROPTEST_CASES` sets every property's count; `RLEDGER_PROPTEST_MULTIPLIER=20`
multiplies each property's own default instead, which is what a deep run
wants (`property-nightly.yml` runs that way every night). A failing seed is
written to `crates/<crate>/proptest-regressions/` and replayed first on every
later run: commit it with the fix.

### Compatibility tests fail to find beancount

Run inside the nix development shell, which provides beancount and
beanquery:

```bash
nix develop
./scripts/fetch-compat-test-files.sh
```

The Python-gated cargo tests look for `python3`; `RLEDGER_UPSTREAM_PYTHON`
(`upstream_checks_test`) and `RLEDGER_BEANCOUNT_PYTHON` (the lexer drift
test) name another interpreter.

### TLA+ model checking fails

Ensure Java 17+ is installed:

```bash
java -version  # Should be 17+
```

### Snapshot tests fail after expected changes

Review and update snapshots:

```bash
cargo insta test
cargo insta review
```

## See Also

- [Benchmarking](benchmarking.md) - Performance benchmarks
