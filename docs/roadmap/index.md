# Rustledger Roadmap

Last reviewed 2026-12-06.

This is a **forward-looking** document: where rustledger is going and why. It
lists what's planned and what we're weighing, not what's already done. Shipped
work lives in the [CHANGELOG](https://github.com/rustledger/rustledger/blob/main/CHANGELOG.md).

## Where we are

rustledger is a Rust-native, Beancount-compatible plain-text accounting
engine.

- **It is the fastest of the PTA tools we benchmark** (Tackler, Ledger, hledger
  and Beancount 3) on check, balance, print and register, from 10K to 1M
  transactions. See [Performance](../reference/performance.md).
- **It has 100% check, BQL and full-AST parity** with Python Beancount on the
  compatibility corpus.
- **It has a versioned plugin ABI with a SemVer gate** (`cargo-semver-checks`
  on `rustledger-plugin-types`, advisory for now), a property-tested pipeline,
  nightly fuzzing, and TLA+ specs and Kani proofs in CI.

A lot has shipped since the last version of this roadmap, and some of it
changes the premises:

- **Reports:** `register`, `returns` (money-weighted and time-weighted) and
  `budget` (Fava-compatible `custom "budget"` directives). See
  [rledger report](../commands/report.md).
- **Agents:** the MCP server (`npx @rustledger/mcp-server`), `ag-rledger` (the
  agent-native CLI with JSON envelopes), the `rledger` agent skill and its
  Claude Code plugin marketplace, and [skill evals](../development/skill-evals.md)
  that measure whether the skill helps, per model.
- **Distribution:** nightly builds of `main`, the VS Code extension on Open
  VSX, Linux binaries that run on glibc 2.28 and newer, and signed build
  provenance plus a CycloneDX SBOM on every release.
- **Embedding:** the `rustledger:ledger` WIT component at 5.0.0, and a
  [browser playground](https://rustledger.github.io/playground.html) running
  the WASM engine.

The engine is in good shape. The leverage now is in the parts of a real setup
that still keep people from switching, and in what others can build on the
engine.

## Strategy

Four bets, in priority order. Everything in the area files ladders up to one
of these.

### 1. Make ingestion painless

For plain-text accounting the hard part isn't the ledger format. It's getting
bank data into it, and trusting that nothing was missed. This is where most
product leverage sits, and where the existing ML and WASM building blocks pay
off. It stays **local-first**: cloud and LLM paths are strictly opt-in.

- **Reconciliation that builds trust:** extract statement balances, compare
  them against the computed ledger, and surface mismatches instead of
  importing silently.
- **Declarative institution profiles**, backed by an anonymized fixture
  corpus, so common banks work without per-user CSV column mapping.
- **Categorization that improves** from user corrections.
- **Bank-API sync**, starting with SimpleFIN.

See [Importing & Ingestion](./importing.md).

### 2. Switchable for real setups

The corpus is at 100%. What still stops a Beancount user from switching is the
setup around the ledger: the formatter they run on save, the scripts that call
`bean-check`, `bean-query` and `bean-price`, and the errors they have learned
to read.

- **A formatter fidelity guarantee:** formatting never loses content, stated
  as a promise and property-tested for comments, metadata, separators and
  includes.
- **A tooling-parity audit** of `bean-check`, `bean-query` and `bean-price`:
  flags, output and exit codes.
- **An error-message helpfulness suite.**

See [Compatibility](./compatibility.md).

### 3. Investments

Make investments a primary strength of rustledger. How investments work in
plain-text accounting is being redesigned from scratch, and a design document
will follow. The redesign has to answer three questions: query-based
assertions, a realized-gains report that matches Python Beancount, and
per-period lot-selection policy.

See [Investments](./investments.md).

### 4. The engine for tools and agents

rustledger should be the engine other tools build on: exact, fast, embeddable,
and safe to edit a ledger with.

- **A format-preserving edit API** over the lossless CST, exposed in WASM and
  WIT: what `rledger add`, `extract` and agents need to change a ledger
  without disturbing anything else.
- **Embedding docs and examples** for app builders using the WASM and WIT
  surfaces.
- **Agents that write reusable import rules**, with query assertions as
  guardrails and evals run per release.
- **A public "How we know it's correct" page.**

See [The Engine for Tools and Agents](./engine.md).

## Out of scope

GUIs are third-party. rustledger is the engine, the CLI, the LSP, and the WASM
and WIT surfaces. Web, desktop and mobile apps build on those, and this
roadmap carries no UI items.

## Visibility

- Get rustledger into the feature matrix on
  [plaintextaccounting.org](https://plaintextaccounting.org/). It is listed on
  the site but absent from the matrix.
- Link the [playground](https://rustledger.github.io/playground.html) and the
  "How we know it's correct" page from the README.

## The substrate: keep raising the floor

These don't ship features, but they're why the bets can move fast without
regressions.

- **[Performance](./performance.md):** maintenance mode. Protect the lead with
  the instruction-count gate, and chase only what profiling shows.
- **[Testing & Engineering Quality](./testing-and-quality.md):** close the
  remaining gaps in API-stability gates, panic-free library code and
  cross-platform coverage.
- **[Formal Verification](./formal-verification.md):** prove the real
  inventory and decimal code, and turn every counterexample into a regression
  test.

[Verifiable Ledger Statements](./verifiable-statements.md) (signed statements
of computed balances) is an Exploring design, not a committed bet.

## How this is organized

Each area file is **forward-only** and groups work into **Now** (in progress /
next up), **Next** (committed, well-scoped), and **Exploring / Later**
(genuinely uncertain: may be reshaped or dropped). When something ships it
moves to the [CHANGELOG](https://github.com/rustledger/rustledger/blob/main/CHANGELOG.md),
so these files never accumulate stale "done" entries. A Next item without an
issue link has no tracking issue yet.

> Lifecycle: **idea** (Exploring) → **tracked issue** (Next) → **in progress**
> (Now) → **shipped** (CHANGELOG). The roadmap captures intent and rationale;
> GitHub issues track the committed work.
