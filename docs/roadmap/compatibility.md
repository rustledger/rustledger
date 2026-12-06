# Compatibility: Switchable for Real Setups

> Part of the [rustledger roadmap](./index.md). This is
> [bet 2: switchable for real setups](./index.md#_2-switchable-for-real-setups).

rustledger has 100% check, BQL and full-AST parity with Python Beancount on the
compatibility corpus. The remaining gap is not syntax. It is the setup around a
ledger: the formatter run on save, the scripts that call the `bean-*` tools,
and the error messages people have learned to act on. This file tracks what
it takes for a real setup to switch without surprises.

A deliberate non-goal: loading a Python plugin by the name of an installed
module stays unsupported. Python plugins keep the sandboxed path (CPython on
WASI, see [Plugins](../reference/plugins.md)).

## Now / In progress

Nothing is in progress; the next items are below.

## Next

| Item | Why it matters | Approach |
|------|----------------|----------|
| **Formatter fidelity guarantee** | Formatter fidelity is the 4th most-reported user pain. `rledger format` already certifies its own output item by item ([ADR-0009](../reference/adr/0009-certified-formatter.md)), and `format_roundtrip_properties` generates ledgers with comments, metadata, separators and includes. But "never loses content" is not yet a stated promise users can rely on, and text added to a ledger by other means (`rledger add` appending, `extract` output appended with `>>`) is not checked against what was already there. | State the guarantee in the [format docs](../commands/format.md) as a list of what is never lost (every comment, metadata entry, blank-line separator and `include`), with a property test per category that fails on the exact element lost. Extend it to every command that changes an existing ledger, through the [edit API](./engine.md). |
| **Tooling-parity audit: `bean-check`, `bean-query`, `bean-price`** | Scripts and muscle memory should port unchanged. Beancount 3 ships these three (there is no `bean-report` in v3). `bean-price` had a flag-by-flag sweep (#967); `bean-check` and `bean-query` have had no equivalent audit at the CLI level. | One audit across the three: every flag, output format and exit code, each either matched or listed as a documented divergence, with differential tests against the Python tools for the matched ones. |
| **Error-message helpfulness suite** | Parity on *which* lines carry errors is measured (`scripts/compat-parse-error-parity.py` compares parse-error lines with Beancount 3.2.3), and CLI output is pinned by snapshots (`crates/rustledger/tests/cli_snapshot_test.rs`). Nothing measures whether a message *helps*: says where, says what, and says what to do. | A curated set of known-bad ledgers with expected message properties (file and line, the offending value named, an actionable hint), checked in CI and compared against what `bean-check` says for the same input. |

Plugin commutativity is a testing item, not a compatibility gap: Beancount runs
plugins in declared order, and so does rustledger. See
[Testing & Quality](./testing-and-quality.md).

## Exploring / Later

Nothing yet.
