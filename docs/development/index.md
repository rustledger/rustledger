---
title: Development
description: Contributing to rustledger
---

# Development

Guides for contributing to rustledger development.

## Getting Started

1. Clone the repository
1. Install Rust toolchain
1. Run `cargo build --all-features`
1. Run `cargo test --all-features`

A change adds its changelog entry as a file under `changelog.d/`, never by editing
`CHANGELOG.md`; see [changelog.d/README.md](https://github.com/rustledger/rustledger/blob/main/changelog.d/README.md).

See [CONTRIBUTING.md](https://github.com/rustledger/rustledger/blob/main/CONTRIBUTING.md) for detailed setup.

## Where the Docs Are Published

This `docs/` directory is published to [rustledger.github.io](https://rustledger.github.io/) in two channels:

| URL | Built from | Audience |
|-----|-----------|----------|
| [`/`](https://rustledger.github.io/) | `docs/` at the latest published release tag | Users of released binaries |
| [`/next/`](https://rustledger.github.io/next/) | `docs/` on `main` | Unreleased changes (marked with a banner) |

A docs change merged to `main` appears under `/next/` right away and under `/` with the next release, so document a feature in the PR that adds it. The site, its VitePress config, and the build live in [rustledger/rustledger.github.io](https://github.com/rustledger/rustledger.github.io).

## Guides

| Guide | Description |
|-------|-------------|
| [Contributing Plugins](contributing-plugins.md) | Adding native plugins to rustledger |
| [Testing](testing.md) | Running tests, adding test cases |
| [Fast-path switches and verify mode](verify-mode.md) | Switching each performance fast path off, and checking them all in a release build |
| [Benchmarking](benchmarking.md) | Performance testing and profiling |
| [Agent skill evals](skill-evals.md) | Measuring whether the `rledger` agent skill helps, with and without it, per model |
| [LSP Support](lsp-support.md) | LSP test layers and supported editor clients |
| [Import Architecture](import-architecture.md) | Design of the import framework |

## Roadmaps

The [roadmap index](../roadmap/index.md) sets out the strategy and its bets. The area files:

| Roadmap | Description |
|---------|-------------|
| [Importing & Ingestion](../roadmap/importing.md) | Imports, reconciliation, categorization (design: [import-architecture.md](import-architecture.md)) |
| [Compatibility](../roadmap/compatibility.md) | Formatter fidelity, `bean-*` tooling parity, error-message helpfulness |
| [Investments](../roadmap/investments.md) | Query assertions, realized gains, lot-selection policy |
| [The Engine for Tools and Agents](../roadmap/engine.md) | Edit API, embedding, agents, correctness evidence |
| [Performance](../roadmap/performance.md) | Speed, memory, caching |
| [Testing & Quality](../roadmap/testing-and-quality.md) | Test depth, fuzzing, API stability |
| [Formal Verification](../roadmap/formal-verification.md) | TLA+ specs and Kani proofs |
| [Verifiable Ledger Statements](../roadmap/verifiable-statements.md) | Signed statements of computed balances (Exploring) |

## Quick Commands

```bash
# Build
cargo build --all-features

# Test
cargo test --all-features

# Lint
cargo clippy --all-features --all-targets -- -D warnings

# Format all files (Rust, Markdown, Nix, ...)
treefmt

# Benchmark
cargo bench

# Check dependencies
cargo deny check
```

## Project Structure

```
rustledger/
├── crates/
│   ├── rustledger-core/         # Core types
│   ├── rustledger-parser/       # Lexer and parser
│   ├── rustledger-loader/       # File loading
│   ├── rustledger-booking/      # Booking engine
│   ├── rustledger-validate/     # Validation
│   ├── rustledger-query/        # BQL engine
│   ├── rustledger-completion/   # Shared completion logic
│   ├── rustledger-plugin/       # Plugin system
│   ├── rustledger-plugin-types/ # Shared plugin types
│   ├── rustledger-importer/     # Import framework
│   ├── rustledger-ops/          # Pure directive operations
│   ├── rustledger-returns/      # Investment returns math (XIRR)
│   ├── rustledger-budget/       # Fava-compatible budget model
│   ├── rustledger-lsp/          # LSP server
│   ├── rustledger-wasm/         # WASM target
│   ├── rustledger-ffi-component/ # Primary embedding surface (wasip2 / Component Model)
│   ├── rustledger-ffi-component-tests/ # Parity tests for the WIT component
│   ├── rustledger-ffi-wasi/     # FFI helpers reused by the component
│   ├── rustledger-surface-parity-tests/ # Every diagnostic surface against `rledger check`
│   ├── rustledger-wit-contract/ # CI: breaking WIT changes need a major package bump
│   └── rustledger/              # CLI binary
├── spec/                     # Specifications
└── tests/                    # Integration tests
```

## See Also

- [Architecture](../reference/architecture.md) - System design
- [ADRs](../reference/adr/) - Design decisions
- [Compatibility](../reference/compatibility.md) - Beancount compatibility
