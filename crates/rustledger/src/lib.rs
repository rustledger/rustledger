//! Beancount CLI tools.
//!
//! This crate provides command-line tools for working with Beancount files:
//!
//! - `rledger check` / `bean-check`: Validate a beancount file
//! - `rledger format` / `bean-format`: Format a beancount file
//! - `rledger query` / `bean-query`: Query with BQL
//! - `rledger report` / `bean-report`: Generate reports
//! - `rledger doctor` / `bean-doctor`: Debugging tools
//!
//! # Example Usage
//!
//! ```bash
//! rledger check ledger.beancount
//! rledger format ledger.beancount
//! rledger query ledger.beancount "SELECT account, SUM(position)"
//! ```
//!
//! # Related Crates
//!
//! rustledger is a workspace with several crates:
//!
//! | Crate | Description |
//! |-------|-------------|
//! | [`rustledger-core`](https://docs.rs/rustledger-core) | Core types (Amount, Position, Inventory, Directives) |
//! | [`rustledger-parser`](https://docs.rs/rustledger-parser) | Lexer and parser with error recovery |
//! | [`rustledger-loader`](https://docs.rs/rustledger-loader) | File loading, includes, options |
//! | [`rustledger-booking`](https://docs.rs/rustledger-booking) | Interpolation and booking engine |
//! | [`rustledger-validate`](https://docs.rs/rustledger-validate) | Validation with error reporting |
//! | [`rustledger-query`](https://docs.rs/rustledger-query) | BQL query engine |
//! | [`rustledger-plugin`](https://docs.rs/rustledger-plugin) | Native and WASM plugin system |
//! | [`rustledger-wasm`](https://docs.rs/rustledger-wasm) | WebAssembly library target |
//! | [`rustledger-importer`](https://docs.rs/rustledger-importer) | Import framework for bank statements |
//! | [`rustledger-lsp`](https://docs.rs/rustledger-lsp) | Language Server Protocol implementation |
//! | [`rustledger-ffi-wasi`](https://docs.rs/rustledger-ffi-wasi) | FFI via WASI for embedding |

#![forbid(unsafe_code)]
#![warn(missing_docs)]

/// The version this crate's binaries report (`rledger --version`, and
/// `ag-rledger`'s `version`).
///
/// The crate version, unless the build set `RLEDGER_BUILD_VERSION`: the
/// nightly builds (`.github/workflows/nightly.yml`) set it to
/// `<crate version>-nightly.<YYYYMMDD>+<short sha>`, so a nightly binary says
/// what it is. Releases never set it. An empty value counts as unset.
///
/// `rustledger_lsp::VERSION` is the same override for `rledger-lsp`. They are
/// two constants because `option_env!` has to be expanded in each crate for
/// cargo to rebuild that crate when the variable changes.
pub const VERSION: &str = build_version(
    option_env!("RLEDGER_BUILD_VERSION"),
    env!("CARGO_PKG_VERSION"),
);

/// The version a build reports: `build_override` when it is set and
/// non-empty, else `crate_version`. See [`VERSION`].
#[must_use]
pub const fn build_version(
    build_override: Option<&'static str>,
    crate_version: &'static str,
) -> &'static str {
    match build_override {
        Some(v) if !v.is_empty() => v,
        _ => crate_version,
    }
}

pub mod cmd;
pub mod config;
pub mod pager;
pub mod plugin_budget;
pub mod report;
