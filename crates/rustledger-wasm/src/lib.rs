//! Beancount WASM Bindings.
//!
//! This crate provides WebAssembly bindings for using Beancount from JavaScript/TypeScript.
//!
//! # Features
//!
//! - Parse Beancount files (single and multi-file with includes)
//! - Validate ledgers
//! - Run BQL queries
//! - Format directives
//! - [`ParsedLedger`] — cached single-file with editor features (completions, hover, etc.)
//! - [`Ledger`] — cached multi-file with queries and cross-file completions
//!
//! # Example (JavaScript)
//!
//! ```javascript
//! import init, { parse, validateSource, query } from '@rustledger/wasm';
//!
//! await init();
//!
//! const source = `
//! 2024-01-01 open Assets:Bank USD
//! 2024-01-15 * "Coffee"
//!   Expenses:Food  5.00 USD
//!   Assets:Bank   -5.00 USD
//! `;
//!
//! const result = parse(source);
//! if (result.errors.length === 0) {
//!     const validation = validateSource(source);
//!     console.log('Validation errors:', validation.errors);
//! }
//! ```

#![forbid(unsafe_code)]
#![warn(missing_docs)]
// Never-panic surface: WASM is the sandboxed, attacker-facing boundary and ships
// with `panic = "abort"` in release, so a stray `unwrap`/`expect` is a hard crash
// of the embedder. Deny both in production code. `not(test)` scopes it to
// non-test builds, so this crate's own `#[cfg(test)]` / `#[test]` code (incl.
// `#[cfg(all(test, feature = ...))]` modules) is exempt — it compiles with
// `cfg(test)`. (Integration tests under `tests/` are separate crates and aren't
// governed by this attribute either way.) Proven-safe production sites carry an
// audited `#[allow]` with a justification.
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]
// wasm_bindgen doesn't support const fn on exported methods
#![allow(clippy::missing_const_for_fn)]

// Internal modules
mod cache;
// `convert` is `pub` so the cross-binding equivalence test crate
// (`rustledger-wire-format-tests`, issue #1200) can call
// `directive_to_json` directly. JS consumers use the bindings in
// `api`/`parsed_ledger` instead.
pub mod convert;
mod editor;
mod helpers;
mod host_fs;
mod utils;

// Public modules
pub mod types;

// Public API modules
mod api;
mod parsed_ledger;

// Re-export public API
pub use api::{balances, format, parse, query, validate_source, version};
pub use api::{hash_sources, parse_multi_file, query_multi_file, validate_multi_file};
pub use api::{query_with_host, validate_with_host};

#[cfg(feature = "completions")]
pub use api::bql_completions;

#[cfg(feature = "plugins")]
pub use api::{list_plugins, run_plugin};

pub use api::expand_pads;
pub use parsed_ledger::{Ledger, ParsedLedger};

/// The diagnostic surfaces as plain Rust, for the cross-surface drift guard
/// (`rustledger-surface-parity-tests`), which compares them with `rledger
/// check`, the FFI component and the LSP on a shared corpus.
///
/// Each function runs the body of the export it names, minus the
/// `JsValue` conversion, which panics off `wasm32`. Not a public API.
#[doc(hidden)]
pub mod surface_probe {
    use rustledger_core::Directive;

    use crate::types::Error;

    /// The errors `validateSource` answers with.
    #[must_use]
    pub fn validate_source(source: &str) -> Vec<Error> {
        crate::api::validate_source_result(source).errors
    }

    /// The errors `validateMultiFile` answers with.
    ///
    /// # Errors
    ///
    /// What `validateMultiFile` throws: `entry_point` is not in `files`.
    pub fn validate_multi_file(
        files: impl IntoIterator<Item = (String, String)>,
        entry_point: &str,
    ) -> Result<Vec<Error>, String> {
        crate::api::validate_file_map(files.into_iter().collect(), entry_point).map(|r| r.errors)
    }

    /// `new ParsedLedger(source)`: its `getErrors` and its booked directives,
    /// then the same from the ledger restored from its own cache.
    ///
    /// # Panics
    ///
    /// When the ledger does not survive its cache round trip.
    #[must_use]
    pub fn parsed_ledger(source: &str) -> [(Vec<Error>, Vec<Directive>); 2] {
        let parsed = crate::ParsedLedger::new(source);
        let bytes = parsed
            .serialize()
            .unwrap_or_else(|_| panic!("ParsedLedger.serialize failed"));
        let restored = crate::ParsedLedger::from_cache(&bytes, source)
            .unwrap_or_else(|_| panic!("ParsedLedger.fromCache failed"));
        [&parsed, &restored].map(|l| (l.all_errors(), l.booked_directives().to_vec()))
    }

    /// `Ledger.fromFiles(files, entryPoint)`: its `getErrors` and its booked
    /// directives, then the same from the ledger restored from its own cache.
    ///
    /// # Errors
    ///
    /// What `Ledger.fromFiles` throws: `entry_point` is not in `files`.
    ///
    /// # Panics
    ///
    /// When the ledger does not survive its cache round trip.
    pub fn ledger(
        files: impl IntoIterator<Item = (String, String)>,
        entry_point: &str,
    ) -> Result<[(Vec<Error>, Vec<Directive>); 2], String> {
        let ledger = crate::Ledger::from_file_map(files.into_iter().collect(), entry_point)?;
        let bytes = ledger
            .serialize()
            .unwrap_or_else(|_| panic!("Ledger.serialize failed"));
        let restored =
            crate::Ledger::from_cache(&bytes).unwrap_or_else(|_| panic!("Ledger.fromCache failed"));
        Ok([&ledger, &restored].map(|l| (l.error_list().to_vec(), l.directives().to_vec())))
    }

    /// What `new ParsedLedger(source).getCurrencies()` answers with.
    #[must_use]
    pub fn parsed_ledger_currencies(source: &str) -> Vec<String> {
        let parsed = crate::ParsedLedger::new(source);
        crate::parsed_ledger::currency_list(parsed.booked_directives())
            .into_iter()
            .map(str::to_owned)
            .collect()
    }

    /// What `Ledger.fromFiles(files, entryPoint).getCurrencies()` answers
    /// with.
    ///
    /// # Errors
    ///
    /// What `Ledger.fromFiles` throws: `entry_point` is not in `files`.
    pub fn ledger_currencies(
        files: impl IntoIterator<Item = (String, String)>,
        entry_point: &str,
    ) -> Result<Vec<String>, String> {
        let ledger = crate::Ledger::from_file_map(files.into_iter().collect(), entry_point)?;
        Ok(crate::parsed_ledger::currency_list(ledger.directives())
            .into_iter()
            .map(str::to_owned)
            .collect())
    }

    /// The markdown `new ParsedLedger(source).getHoverInfo(line, character)`
    /// answers with, if any.
    #[must_use]
    pub fn hover(source: &str, line: u32, character: u32) -> Option<String> {
        let parsed = crate::ParsedLedger::new(source);
        parsed.hover_contents(line, character)
    }
}

use wasm_bindgen::prelude::*;

// =============================================================================
// TypeScript Type Definitions
// =============================================================================
//
// **DTO types** come from the ts-rs-generated bundle at
// `crates/rustledger-wasm/bindings/index.d.ts` (ADR-0004 Phase 2 / #1224).
// We embed the bundle via `include_str!` so wasm-bindgen's
// `pkg/*.d.ts` AND the hand-importable `bindings/index.d.ts` are the
// same types -- no duplication, no drift.
//
// **Runtime classes and standalone function signatures** live in the
// second `typescript_custom_section` below. These can't go in the
// bundle (they're wasm-bindgen-managed, not serde DTOs). They
// reference the bundle types by their generated names (`DirectiveJson`,
// `LedgerJson`, etc.). If you rename a DTO via `#[ts(rename = ...)]`
// in `src/types.rs`, update the references here too.
//
// Run `scripts/regen-bindings.sh` after touching any DTO; the
// `bindings-fresh` CI job fails if the bundle, JSON Schema, or
// Python types drift.

#[wasm_bindgen(typescript_custom_section)]
const TS_TYPES_DTOS: &'static str = include_str!("../bindings/index.d.ts");

#[wasm_bindgen(typescript_custom_section)]
const TS_TYPES: &'static str = r#"
/**
 * A parsed and validated ledger that caches the parse result.
 * Use this class when you need to perform multiple operations on the same
 * source without re-parsing each time.
 */
export class ParsedLedger {
    constructor(source: string);
    free(): void;

    /** Check if the ledger is valid (no parse or validation errors). */
    isValid(): boolean;

    /** Get all errors (parse + validation). */
    getErrors(): BeancountError[];

    /** Get parse errors only. */
    getParseErrors(): BeancountError[];

    /** Get validation errors only. */
    getValidationErrors(): BeancountError[];

    /** Get the parsed directives. */
    getDirectives(): DirectiveJson[];

    /**
     * Every currency the ledger declares or uses, sorted: commodity
     * declarations, account constraints, posting units, costs and prices,
     * balances, price directives, and currency or amount metadata and custom
     * values. The list `rledger report commodities` prints.
     */
    getCurrencies(): string[];

    /** Get the ledger options. */
    getOptions(): LedgerOptions;

    /** Get the number of directives. */
    directiveCount(): number;

    /**
     * Run a BQL query on this ledger. Refuses (no columns, the load's errors)
     * when the source failed to parse or a transaction failed to book; otherwise
     * answers, `errors` leading with the load's other errors (a plugin's, an
     * unresolved include's) and option diagnostics. Validation errors are in
     * getErrors().
     */
    query(queryStr: string): QueryResult;

    /** Get account balances (shorthand for query("BALANCES")). */
    balances(): QueryResult;

    /** Format the ledger source. */
    format(): FormatResult;

    /** Expand pad directives. */
    expandPads(): PadResult;

    /** Run a native plugin on this ledger. */
    runPlugin(pluginName: string): PluginResult;

    // =========================================================================
    // Editor Integration (LSP-like features)
    // =========================================================================

    /** Get completions at the given position. */
    getCompletions(line: number, character: number): EditorCompletionResult;

    /** Get hover information at the given position. */
    getHoverInfo(line: number, character: number): EditorHoverInfo | null;

    /** Get the definition location for the symbol at the given position. */
    getDefinition(line: number, character: number): EditorLocation | null;

    /** Get all document symbols for the outline view. */
    getDocumentSymbols(): EditorDocumentSymbol[];

    /** Find all references to the symbol at the given position. */
    getReferences(line: number, character: number): EditorReferencesResult | null;

    /** Serialize this ledger to a compact binary blob for caching. */
    serialize(): Uint8Array;

    /**
     * Restore a ParsedLedger from cached bytes.
     * The source must be the same text used when the cache was created.
     * Throws if the bytes are invalid or from a different library version.
     */
    static fromCache(bytes: Uint8Array, source: string): ParsedLedger;
}

/**
 * A fully processed multi-file ledger for queries and validation.
 * Use this class for ledgers spanning multiple files with include directives.
 * For single-file ledgers with editor features, use ParsedLedger instead.
 */
export class Ledger {
    free(): void;

    /** Create from multiple files with include resolution. */
    static fromFiles(files: FileMap, entryPoint: string): Ledger;

    /** Check if the ledger is valid (no errors). */
    isValid(): boolean;

    /** Get all errors. */
    getErrors(): BeancountError[];

    /** Get the parsed directives. */
    getDirectives(): DirectiveJson[];

    /**
     * Every currency the ledger declares or uses, sorted: commodity
     * declarations, account constraints, posting units, costs and prices,
     * balances, price directives, and currency or amount metadata and custom
     * values. The list `rledger report commodities` prints.
     */
    getCurrencies(): string[];

    /** Get the ledger options. */
    getOptions(): LedgerOptions;

    /** Get the number of directives. */
    directiveCount(): number;

    /**
     * Run a BQL query on this ledger. Refuses (no columns, the ledger's errors)
     * when a file failed to parse, could not be read or decrypted, or a
     * transaction failed to book; otherwise answers, `errors` leading with the
     * ledger's other errors (a missing include, a plugin's, a failed assertion).
     */
    query(queryStr: string): QueryResult;

    /** Get account balances (shorthand for query("BALANCES")). */
    balances(): QueryResult;

    /** Expand pad directives. */
    expandPads(): PadResult;

    /** Run a native plugin on this ledger. */
    runPlugin(pluginName: string): PluginResult;

    /** Get completions using cross-file data. Pass the source of the file being edited. */
    getCompletions(source: string, line: number, character: number): EditorCompletionResult;

    /** Serialize this ledger to a compact binary blob for caching. */
    serialize(): Uint8Array;

    /**
     * Restore a Ledger from cached bytes.
     * Throws if the bytes are invalid or from a different library version.
     */
    static fromCache(bytes: Uint8Array): Ledger;
}

// =============================================================================
// Multi-File API (for WASM environments without filesystem access)
// =============================================================================

/** Map of file paths to their contents. */
export type FileMap = Record<string, string>;

/**
 * Parse multiple Beancount files with include resolution.
 *
 * @param files - Object mapping file paths to their contents
 * @param entryPoint - The main file to start loading from (must exist in files)
 * @returns ParseResult with the combined ledger from all files
 *
 * @example
 * const result = parseMultiFile({
 *   "main.beancount": 'include "accounts.beancount"',
 *   "accounts.beancount": "2024-01-01 open Assets:Bank USD"
 * }, "main.beancount");
 */
export function parseMultiFile(files: FileMap, entryPoint: string): ParseResult;

/**
 * Validate multiple Beancount files with include resolution.
 *
 * @param files - Object mapping file paths to their contents
 * @param entryPoint - The main file to start loading from (must exist in files)
 * @returns ValidationResult indicating whether the combined ledger is valid
 */
export function validateMultiFile(files: FileMap, entryPoint: string): ValidationResult;

/**
 * Run a BQL query on multiple Beancount files.
 *
 * @param files - Object mapping file paths to their contents
 * @param entryPoint - The main file to start loading from (must exist in files)
 * @param query - The BQL query string to execute
 * @returns QueryResult with columns, rows, and any errors
 */
export function queryMultiFile(files: FileMap, entryPoint: string, query: string): QueryResult;

/**
 * Compute a SHA-256 fingerprint of one or more source strings.
 *
 * Returns a lowercase hex string. Store alongside serialized ledger bytes
 * and compare on next load; if the fingerprint changed, discard the cache.
 *
 * @param sources - Array of source strings
 * @returns Lowercase hex SHA-256 hash
 */
export function hashSources(sources: string[]): string;
"#;

// =============================================================================
// Initialization
// =============================================================================

/// Initialize the WASM module.
///
/// This sets up panic hooks for better error messages in the browser console.
/// Call this once before using any other functions.
#[wasm_bindgen(start)]
pub fn init() {
    // Set up panic hook for better error messages
    console_error_panic_hook::set_once();
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use rustledger_parser::parse as parse_beancount;
    use rustledger_validate::{ValidationOptions, ValidationSession};

    /// Test helper mirroring the deleted public `validate()`. Chains
    /// Early + Late + finalize through a single session against the
    /// same input.
    fn validate_ledger(
        directives: &[rustledger_core::Directive],
    ) -> Vec<rustledger_validate::ValidationError> {
        let today = rustledger_core::naive_date(2999, 12, 31).unwrap();
        let session = ValidationSession::new(ValidationOptions::default());
        let (session, mut errors) = session.run_early(directives, today);
        let (session, late_errs) = session.run_late(directives, today);
        errors.extend(late_errs);
        errors.extend(session.finalize());
        errors
    }

    #[test]
    fn test_parse_simple() {
        let source = r#"
2024-01-01 open Assets:Bank USD

2024-01-15 * "Coffee Shop" "Morning coffee"
  Expenses:Food:Coffee  5.00 USD
  Assets:Bank          -5.00 USD
"#;

        let result = parse_beancount(source);
        assert!(result.errors.is_empty());
        assert_eq!(result.directives.len(), 2);
    }

    #[test]
    fn test_version() {
        let v = version();
        assert!(!v.is_empty());
    }

    /// A cost and a price in different currencies, both written, is the parse
    /// error, for a purchase and a sale alike, as in beancount. WASM books
    /// what parsed, as `rledger check` does (#2949), so the sale also has the
    /// booking note that says it was not booked (#2571).
    #[test]
    fn test_load_and_book_reports_a_cost_price_currency_mismatch() {
        use helpers::load_and_book;

        let head = "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
                    2024-01-01 open Income:Gains\n";
        let buy = "2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL {100 USD} @ 90 EUR\n  \
                   Assets:Cash  -1000 USD\n";
        let sale = "2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL {100 USD}\n  Assets:Cash\n\
                    2024-02-01 * \"sell\"\n  Assets:Stock  -5 HOOL {100 USD} @ 90 EUR\n  \
                    Assets:Cash  450 EUR\n  Income:Gains\n";
        for (label, body, expected) in [("buy", buy, 1), ("sale", sale, 2)] {
            let load = load_and_book(&format!("{head}{body}"));
            let messages: Vec<String> = load
                .reported_errors()
                .into_iter()
                .map(|e| e.message)
                .filter(|m| {
                    m.contains(rustledger_parser::COST_PRICE_CURRENCY_MISMATCH)
                        || m.contains("not booked: its price currency")
                })
                .collect();
            assert_eq!(messages.len(), expected, "{label}: {messages:?}");
        }
    }

    #[test]
    fn test_load_and_book() {
        use helpers::load_and_book;

        // Valid ledger
        let source = r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD
"#;
        let load = load_and_book(source);
        assert!(load.errors.is_empty());
        assert_eq!(load.directives.len(), 3);

        // Invalid ledger (unopened account)
        let source = r#"
2024-01-01 open Assets:Bank USD

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD
"#;
        let load = load_and_book(source);
        assert!(load.errors.is_empty()); // Parse succeeds
        let validation_errors = validate_ledger(&load.directives);
        assert!(
            !validation_errors.is_empty(),
            "should detect Expenses:Food not opened"
        );
    }

    // =========================================================================
    // Multi-file API tests
    // =========================================================================

    #[test]
    fn test_multi_file_include_resolution() {
        use rustledger_loader::{Loader, VirtualFileSystem};
        use std::path::Path;

        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
include "accounts.beancount"

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD
"#,
        );
        vfs.add_file(
            "accounts.beancount",
            r"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD
",
        );

        let mut loader = Loader::new().with_filesystem(Box::new(vfs));
        let result = loader.load(Path::new("main.beancount")).unwrap();

        assert!(result.errors.is_empty(), "should have no errors");
        // 2 opens + 1 transaction = 3 directives
        assert_eq!(result.directives.len(), 3);
    }

    #[test]
    fn test_multi_file_nested_includes() {
        use rustledger_loader::{Loader, VirtualFileSystem};
        use std::path::Path;

        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("main.beancount", r#"include "accounts/index.beancount""#);
        vfs.add_file(
            "accounts/index.beancount",
            r#"
include "assets.beancount"
include "expenses.beancount"
"#,
        );
        vfs.add_file(
            "accounts/assets.beancount",
            "2024-01-01 open Assets:Bank USD",
        );
        vfs.add_file(
            "accounts/expenses.beancount",
            "2024-01-01 open Expenses:Food USD",
        );

        let mut loader = Loader::new().with_filesystem(Box::new(vfs));
        let result = loader.load(Path::new("main.beancount")).unwrap();

        assert!(result.errors.is_empty(), "should have no errors");
        assert_eq!(result.directives.len(), 2); // 2 open directives
    }

    #[test]
    fn test_multi_file_validation() {
        use rustledger_booking::BookingEngine;
        use rustledger_core::Directive;
        use rustledger_loader::{Loader, VirtualFileSystem};
        use std::path::Path;

        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
include "accounts.beancount"

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank
"#,
        );
        vfs.add_file(
            "accounts.beancount",
            r"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD
",
        );

        let mut loader = Loader::new().with_filesystem(Box::new(vfs));
        let result = loader.load(Path::new("main.beancount")).unwrap();

        assert!(result.errors.is_empty());

        // Extract directives and book transactions
        let mut directives: Vec<_> = result.directives.into_iter().map(|s| s.value).collect();
        let mut engine = BookingEngine::new();
        engine.register_account_methods(directives.iter());
        for directive in &mut directives {
            if let Directive::Transaction(txn) = directive
                && let Ok(result) = engine.book_and_interpolate(txn)
            {
                // This test replicates the loader's booking loop by hand;
                // production wasm books via `helpers::load_and_book`, which
                // goes through `rustledger_loader` and needs no change here.
                // Skip the write-back on overflow so the loop matches what the
                // loader does with a transaction that fails to apply (#1863).
                if engine.apply(&result.transaction).is_ok() {
                    *txn = result.transaction;
                }
            }
        }
        // Sort by date for proper validation
        directives.sort_by_key(rustledger_core::Directive::date);
        let validation_errors = validate_ledger(&directives);
        assert!(
            validation_errors.is_empty(),
            "ledger should be valid, but got: {validation_errors:?}"
        );
    }

    /// Test `ParsedLedger` multi-file construction via `process()` pipeline.
    #[test]
    fn test_parsed_ledger_multi_file_via_process() {
        use rustledger_core::Directive;
        use rustledger_loader::{FileSystem, LoadOptions, Loader, VirtualFileSystem, process};
        use std::path::Path;

        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
include "accounts.beancount"

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank
"#,
        );
        vfs.add_file(
            "accounts.beancount",
            r"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD
",
        );

        assert!(vfs.exists(Path::new("main.beancount")));

        let mut loader = Loader::new().with_filesystem(Box::new(vfs));
        let raw = loader.load(Path::new("main.beancount")).unwrap();

        let options = LoadOptions {
            validate: true,
            ..Default::default()
        };

        let ledger = process(raw, &options).unwrap();
        let directives: Vec<_> = ledger.directives.into_iter().map(|s| s.value).collect();

        // Should have 2 opens + 1 transaction = 3 directives
        assert_eq!(directives.len(), 3);

        // Should be sorted by date
        let dates: Vec<_> = directives
            .iter()
            .map(rustledger_core::Directive::date)
            .collect();
        assert!(dates.windows(2).all(|w| w[0] <= w[1]));

        // Transaction should have interpolated bank amount
        let txn = directives
            .iter()
            .find_map(|d| match d {
                Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .expect("should have transaction");

        let bank = txn
            .postings
            .iter()
            .find(|p| p.account.as_str().contains("Bank"))
            .expect("should have bank posting");
        assert!(
            bank.units
                .as_ref()
                .and_then(rustledger_core::IncompleteAmount::number)
                .is_some(),
            "bank amount should be interpolated"
        );

        // No errors
        assert!(ledger.errors.is_empty(), "errors: {:?}", ledger.errors);
    }

    /// Regression test for #659: total cost `{{ }}` syntax must produce per-unit cost.
    #[test]
    fn test_total_cost_produces_per_unit_cost() {
        use helpers::load_and_book;
        use rustledger_core::Directive;
        use std::str::FromStr;

        let source = r#"
2020-01-01 open Assets:Investments:PROP PROP
2020-01-01 open Assets:Bank AUD

2020-01-16 * "Buy PROP"
  Assets:Investments:PROP  273.2200 PROP {{150.00 AUD}}
  Assets:Bank              -150.00 AUD
"#;
        let load = load_and_book(source);
        assert!(load.errors.is_empty(), "errors: {:?}", load.errors);

        // Find the transaction and check that the booked cost carries
        // a per-unit value derived from the source `{{...}}` total.
        let txn = load
            .directives
            .iter()
            .find_map(|d| match d {
                Directive::Transaction(txn) => Some(txn),
                _ => None,
            })
            .expect("should have at least one transaction");

        let prop_posting = txn
            .postings
            .iter()
            .find(|p| {
                p.units
                    .as_ref()
                    .is_some_and(|u| u.currency() == Some("PROP"))
            })
            .expect("should have PROP posting");

        let cost = prop_posting.cost.as_deref().expect("should have cost");
        let per_unit = cost
            .number
            .as_ref()
            .and_then(rustledger_core::CostNumber::per_unit)
            .expect("total cost {{}} should be booked into a CostNumber that exposes per_unit()");

        // 150.00 / 273.2200 ≈ 0.5490
        let expected = rustledger_core::Decimal::from_str("0.5490").unwrap();
        let diff = (per_unit - expected).abs();
        assert!(
            diff < rustledger_core::Decimal::from_str("0.001").unwrap(),
            "per-unit cost should be ~0.5490, got {per_unit}"
        );
    }

    // =========================================================================
    // Pipeline parity tests: verify WASM produces same results as CLI
    // =========================================================================

    /// Helper: process source through CLI pipeline and return directives.
    fn cli_process(source: &str) -> Vec<rustledger_core::Directive> {
        use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
        use std::path::Path;

        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("test.beancount", source);
        let mut loader = Loader::new().with_filesystem(Box::new(vfs));
        let raw = loader.load(Path::new("test.beancount")).unwrap();
        let options = LoadOptions {
            validate: false,
            ..Default::default()
        };
        let ledger = process(raw, &options).unwrap();
        ledger.directives.into_iter().map(|s| s.value).collect()
    }

    /// Drift guard (#2901): a same-date `note` written above a `pad` puts the
    /// pad's accounts after the note's in beancount's entry order, though the
    /// booking order puts the pad first. Every surface that reports it
    /// answers as bean-check 3.2.3 does, `(1 CCC, 1 DDD, ...)`; see
    /// [`assert_pad_surfaces_agree`].
    #[test]
    fn test_pad_at_cost_ties_agree_across_surfaces() {
        assert_pad_surfaces_agree(
            "2023-12-31 note Assets:A:C \"n\"\n2023-12-31 pad Assets:Z Assets:A:D\n\
            2024-01-01 open Assets:A\n2024-01-01 open Assets:A:C\n2024-01-01 open Assets:A:D\n\
            2024-01-01 open Assets:Z\n2024-01-01 open Assets:Cash\n2024-01-01 open Equity:O\n\
            2024-02-01 * \"lot\"\n  Assets:A  10 STK {10 USD}\n  Assets:Cash  -100 USD\n\
            2024-02-02 * \"g\"\n  Assets:A:C  1 CCC\n  Assets:A:D  1 DDD\n  Equity:O  -1 CCC\n\
            \x20 Equity:O  -1 DDD\n2024-02-03 pad Assets:A Equity:O\n\
            2024-02-10 balance Assets:A 11 STK\n",
            &["Attempt to pad an entry with cost for balance: \
               (1 CCC, 1 DDD, 10 STK {10 USD, 2024-02-01})"],
        );
    }

    /// Drift guard (#2901): an `open` `auto_accounts` makes has the line the
    /// plugin numbers it with, the account's place among every account the
    /// ledger names, and comes ahead of a written `open` on the same line.
    /// Every surface answers as bean-check 3.2.3 does,
    /// `(1 B1X, 1 CCC, 1 B2X, 1 DDD, ...)`: `Assets:A:B1` is numbered 1, the
    /// written `Assets:A:C` is on line 1, `Assets:A:B2` is numbered 2 and
    /// `Assets:A:D` 4.
    #[test]
    fn test_pad_at_cost_ties_with_a_plugins_open_agree_across_surfaces() {
        assert_pad_surfaces_agree(
            "2024-02-02 open Assets:A:C\nplugin \"beancount.plugins.auto_accounts\"\n\
            2024-01-01 open Assets:A\n2024-01-01 open Assets:Cash\n2024-01-01 open Equity:O\n\
            2024-02-01 * \"lot\"\n  Assets:A  10 STK {10 USD}\n  Assets:Cash  -100 USD\n\
            2024-02-02 * \"g\"\n  Assets:A:C  1 CCC\n  Assets:A:D  1 DDD\n\
            \x20 Assets:A:B1  1 B1X\n  Assets:A:B2  1 B2X\n  Equity:O  -1 CCC\n\
            \x20 Equity:O  -1 DDD\n  Equity:O  -1 B1X\n  Equity:O  -1 B2X\n\
            2024-02-03 pad Assets:A Equity:O\n2024-02-10 balance Assets:A 11 STK\n",
            &["Attempt to pad an entry with cost for balance: \
               (1 B1X, 1 CCC, 1 B2X, 1 DDD, 10 STK {10 USD, 2024-02-01})"],
        );
    }

    /// Drift guard (#2936): a tie between files breaks in beancount's
    /// breadth-first parse order on every surface that loads includes:
    /// `rledger check`, the multi-file `Ledger` (its errors and
    /// `expandPads`, before and after a cache round trip) and ffi-wasi's
    /// validating `load_file_with_fs` (the WIT component's `validate-file`).
    /// `main` includes `x` then `y`, and `x` includes `z`; each opens an
    /// account on line 2. bean-check 3.2.3 prints `(1 XXX, 1 YYY, 1 ZZZ,
    /// ...)`; the loader's depth-first file ids would give `XXX, ZZZ, YYY`.
    #[test]
    fn test_pad_at_cost_cross_file_ties_agree_across_surfaces() {
        use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
        use std::path::Path;

        let main = "include \"x.beancount\"\ninclude \"y.beancount\"\n\
            2024-01-01 open Assets:A\n2024-01-01 open Assets:Cash\n2024-01-01 open Equity:O\n\
            2024-02-01 * \"lot\"\n  Assets:A  10 STK {10 USD}\n  Assets:Cash  -100 USD\n\
            2024-02-02 * \"g\"\n  Assets:A:X  1 XXX\n  Assets:A:Y  1 YYY\n  Assets:A:Z  1 ZZZ\n\
            \x20 Equity:O  -1 XXX\n  Equity:O  -1 YYY\n  Equity:O  -1 ZZZ\n\
            2024-02-03 pad Assets:A Equity:O\n2024-02-10 balance Assets:A 11 STK\n";
        let files = [
            ("main.beancount", main),
            (
                "x.beancount",
                "include \"z.beancount\"\n2024-01-01 open Assets:A:X\n",
            ),
            ("y.beancount", "; y\n2024-01-01 open Assets:A:Y\n"),
            ("z.beancount", "; z\n2024-01-01 open Assets:A:Z\n"),
        ];
        let vfs = || {
            let mut vfs = VirtualFileSystem::new();
            for (name, text) in files {
                vfs.add_file(name, text);
            }
            vfs
        };
        let expected = vec![
            "Attempt to pad an entry with cost for balance: \
             (1 XXX, 1 YYY, 1 ZZZ, 10 STK {10 USD, 2024-02-01})"
                .to_string(),
        ];
        let at_cost = |messages: Vec<String>| -> Vec<String> {
            messages
                .into_iter()
                .filter(|m| m.starts_with("Attempt to pad an entry with cost"))
                .collect()
        };

        // `rledger check`.
        let raw = Loader::new()
            .with_filesystem(Box::new(vfs()))
            .load(Path::new("main.beancount"))
            .expect("loads");
        let ledger = process(
            raw,
            &LoadOptions {
                validate: true,
                ..Default::default()
            },
        )
        .expect("processes");
        assert_eq!(
            at_cost(ledger.errors.iter().map(|e| e.message.clone()).collect()),
            expected,
            "rledger check"
        );

        // The multi-file `Ledger`, before and after a cache round trip.
        let map: std::collections::HashMap<String, String> = files
            .iter()
            .map(|(name, text)| ((*name).to_string(), (*text).to_string()))
            .collect();
        let Ok(multi) = parsed_ledger::Ledger::from_file_map(map, "main.beancount") else {
            panic!("the multi-file ledger loads");
        };
        let Ok(bytes) = multi.serialize() else {
            panic!("the ledger serializes");
        };
        let Ok(restored) = parsed_ledger::Ledger::from_cache(&bytes) else {
            panic!("the ledger restores");
        };
        for (name, ledger) in [("Ledger", &multi), ("restored Ledger", &restored)] {
            assert_eq!(at_cost(ledger.error_messages()), expected, "{name} errors");
            assert_eq!(
                at_cost(
                    ledger
                        .pad_result()
                        .errors
                        .iter()
                        .map(|e| e.message.clone())
                        .collect()
                ),
                expected,
                "{name} expandPads"
            );
        }

        // ffi-wasi's validating file load, a native-only dependency.
        #[cfg(not(target_arch = "wasm32"))]
        {
            let Ok(load) = rustledger_ffi_wasi::helpers::load_file_with_fs(
                Path::new("main.beancount"),
                false,
                Some(Box::new(vfs())),
                true,
            ) else {
                panic!("ffi-wasi loads the file");
            };
            assert_eq!(
                at_cost(
                    load.validation_errors
                        .iter()
                        .map(|e| e.message.clone())
                        .collect()
                ),
                expected,
                "ffi-wasi load_file_with_fs"
            );
        }
    }

    /// Drift guard (#3038): the options beancount merges across files come
    /// out in its breadth-first parse order, each currency once, on every
    /// surface that loads includes: `rledger` (the loader), the multi-file
    /// `Ledger` (before and after a cache round trip) and ffi-wasi's
    /// `load_file_with_fs` (the WIT component's options). `main` names `MMM`
    /// and includes `x` then `y`; `x` names `XXX` and includes `z` (`ZZZ`,
    /// `MMM`); `y` names `YYY`. bean-check 3.2.3 gives
    /// `[MMM, XXX, YYY, ZZZ]`; depth first it was `[MMM, XXX, ZZZ, MMM,
    /// YYY]`. `main` fixes `USD` at 2 places and `y` at 3: the top-level
    /// file's wins.
    #[test]
    fn test_options_merged_across_files_agree_across_surfaces() {
        use rustledger_loader::{Loader, VirtualFileSystem};
        use std::path::Path;

        let files = [
            (
                "main.beancount",
                "option \"operating_currency\" \"MMM\"\noption \"display_precision\" \"USD:0.01\"\n\
                 include \"x.beancount\"\ninclude \"y.beancount\"\n",
            ),
            (
                "x.beancount",
                "option \"operating_currency\" \"XXX\"\ninclude \"z.beancount\"\n",
            ),
            (
                "z.beancount",
                "option \"operating_currency\" \"ZZZ\"\noption \"operating_currency\" \"MMM\"\n",
            ),
            (
                "y.beancount",
                "option \"operating_currency\" \"YYY\"\noption \"display_precision\" \"USD:0.001\"\n",
            ),
        ];
        let vfs = || {
            let mut vfs = VirtualFileSystem::new();
            for (name, text) in files {
                vfs.add_file(name, text);
            }
            vfs
        };
        let expected = ["MMM", "XXX", "YYY", "ZZZ"];

        // The loader every `rledger` command reads.
        let raw = Loader::new()
            .with_filesystem(Box::new(vfs()))
            .load(Path::new("main.beancount"))
            .expect("loads");
        assert_eq!(raw.options.operating_currency, expected, "loader");
        assert_eq!(raw.display_context.get_precision("USD"), Some(2), "loader");

        // The multi-file `Ledger`, before and after a cache round trip.
        let map: std::collections::HashMap<String, String> = files
            .iter()
            .map(|(name, text)| ((*name).to_string(), (*text).to_string()))
            .collect();
        let Ok(multi) = parsed_ledger::Ledger::from_file_map(map, "main.beancount") else {
            panic!("the multi-file ledger loads");
        };
        let Ok(bytes) = multi.serialize() else {
            panic!("the ledger serializes");
        };
        let Ok(restored) = parsed_ledger::Ledger::from_cache(&bytes) else {
            panic!("the ledger restores");
        };
        for (name, ledger) in [("Ledger", &multi), ("restored Ledger", &restored)] {
            assert_eq!(
                ledger.ledger_options().operating_currencies,
                expected,
                "{name}"
            );
        }

        // ffi-wasi's file load, a native-only dependency.
        #[cfg(not(target_arch = "wasm32"))]
        {
            let Ok(load) = rustledger_ffi_wasi::helpers::load_file_with_fs(
                Path::new("main.beancount"),
                false,
                Some(Box::new(vfs())),
                true,
            ) else {
                panic!("ffi-wasi loads the file");
            };
            assert_eq!(load.options.operating_currency, expected, "ffi-wasi");
            assert_eq!(
                load.options.display_precision.get("USD"),
                Some(&2),
                "ffi-wasi"
            );
        }
    }

    /// Drift guard: a plugin declared in more than one file runs once, at
    /// its first place in beancount's breadth-first file order
    /// (`rustledger_loader::plugins_in_run_order`), on every surface that
    /// loads includes: `rledger check`, the multi-file `Ledger` (before and
    /// after a cache round trip) and ffi-wasi's file load (the WIT
    /// component's `load-file`), which also reports the plugins it ran.
    /// `main` and two nested includes declare `implicit_prices` (a `price`
    /// per run) and `check_commodity` (an error per run); `z` declares
    /// `implicit_prices` again with another config, which is another
    /// plugin and runs. So two `price`s and one error, where each plugin
    /// running once per declaration gave four and three.
    #[test]
    fn test_repeated_plugins_run_once_across_surfaces() {
        use rustledger_core::Directive;
        use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
        use std::path::Path;

        const IP: &str = "plugin \"beancount.plugins.implicit_prices\"\n";
        const CC: &str = "plugin \"beancount.plugins.check_commodity\"\n";
        let main = format!(
            "{IP}{CC}include \"x.beancount\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
             2024-01-01 commodity USD\n\
             2024-02-01 * \"buy\"\n  Assets:Stock  1 HOOL @ 10 USD\n  Assets:Cash\n"
        );
        let x = format!("include \"z.beancount\"\n{CC}{IP}");
        let z = format!("{IP}plugin \"beancount.plugins.implicit_prices\" \"other\"\n{CC}");
        let files = [
            ("main.beancount", main.as_str()),
            ("x.beancount", x.as_str()),
            ("z.beancount", z.as_str()),
        ];
        let vfs = || {
            let mut vfs = VirtualFileSystem::new();
            for (name, text) in files {
                vfs.add_file(name, text);
            }
            vfs
        };
        let prices = |directives: &[Directive]| {
            directives
                .iter()
                .filter(|d| matches!(d, Directive::Price(_)))
                .count()
        };
        let missing = |messages: Vec<String>| {
            messages
                .iter()
                .filter(|m| m.starts_with("Missing Commodity directive for 'HOOL'"))
                .count()
        };

        // `rledger check`.
        let raw = Loader::new()
            .with_filesystem(Box::new(vfs()))
            .load(Path::new("main.beancount"))
            .expect("loads");
        let ledger = process(
            raw,
            &LoadOptions {
                validate: true,
                ..Default::default()
            },
        )
        .expect("processes");
        let booked: Vec<Directive> = ledger.directives.iter().map(|d| d.value.clone()).collect();
        assert_eq!(prices(&booked), 2, "rledger check prices");
        assert_eq!(
            missing(ledger.errors.iter().map(|e| e.message.clone()).collect()),
            1,
            "rledger check errors"
        );

        // The multi-file `Ledger`, before and after a cache round trip.
        let map: std::collections::HashMap<String, String> = files
            .iter()
            .map(|(name, text)| ((*name).to_string(), (*text).to_string()))
            .collect();
        let Ok(multi) = parsed_ledger::Ledger::from_file_map(map, "main.beancount") else {
            panic!("the multi-file ledger loads");
        };
        let Ok(bytes) = multi.serialize() else {
            panic!("the ledger serializes");
        };
        let Ok(restored) = parsed_ledger::Ledger::from_cache(&bytes) else {
            panic!("the ledger restores");
        };
        for (name, ledger) in [("Ledger", &multi), ("restored Ledger", &restored)] {
            assert_eq!(prices(ledger.directives()), 2, "{name} prices");
            assert_eq!(missing(ledger.error_messages()), 1, "{name} errors");
        }

        // ffi-wasi's file load, a native-only dependency.
        #[cfg(not(target_arch = "wasm32"))]
        {
            let Ok(load) = rustledger_ffi_wasi::helpers::load_file_with_fs(
                Path::new("main.beancount"),
                false,
                Some(Box::new(vfs())),
                true,
            ) else {
                panic!("ffi-wasi loads the file");
            };
            assert_eq!(prices(&load.directives), 2, "ffi-wasi prices");
            assert_eq!(
                missing(
                    load.errors
                        .iter()
                        .chain(&load.validation_errors)
                        .map(|e| e.message.clone())
                        .collect()
                ),
                1,
                "ffi-wasi errors"
            );
            let plugins: Vec<(&str, Option<&str>)> = load
                .plugins
                .iter()
                .map(|p| (p.name.as_str(), p.config.as_deref()))
                .collect();
            assert_eq!(
                plugins,
                [
                    ("beancount.plugins.implicit_prices", None),
                    ("beancount.plugins.check_commodity", None),
                    ("beancount.plugins.implicit_prices", Some("other")),
                ],
                "ffi-wasi reports the plugins it ran"
            );
        }
    }

    /// Every surface that reports `source`'s "Attempt to pad an entry with
    /// cost" answers `expected`: `rledger check`, the WASM `ParsedLedger`'s
    /// validation and `expandPads`, and the multi-file `Ledger`'s errors and
    /// `expandPads`, before and after a cache round trip. The padding itself
    /// is the same through `balance_view` and the WASM expansions (and
    /// ffi-wasi's `expand_pads` on a native build).
    fn assert_pad_surfaces_agree(source: &str, expected: &[&str]) {
        use rustledger_core::Directive;
        use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
        use std::path::Path;

        let expected: Vec<String> = expected.iter().map(ToString::to_string).collect();
        let at_cost = |messages: Vec<String>| -> Vec<String> {
            messages
                .into_iter()
                .filter(|m| m.starts_with("Attempt to pad an entry with cost"))
                .collect()
        };
        let padding = |directives: &[Directive]| -> Vec<String> {
            directives
                .iter()
                .filter_map(|d| match d {
                    Directive::Transaction(t) if rustledger_booking::is_synthesized_pad(t) => {
                        // Account and units: where a posting is located is
                        // each surface's own business (#2825).
                        Some(
                            t.postings
                                .iter()
                                .map(|p| format!("{} {:?}", p.account, p.amount()))
                                .collect::<Vec<_>>()
                                .join("; "),
                        )
                    }
                    _ => None,
                })
                .collect()
        };
        let synths = |result: rustledger_booking::PadResult| -> Vec<Directive> {
            result
                .padding_transactions
                .into_iter()
                .map(Directive::Transaction)
                .collect()
        };

        // `rledger check`: the loader with validation.
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("test.beancount", source);
        let raw = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("test.beancount"))
            .expect("loads");
        let ledger = process(
            raw,
            &LoadOptions {
                validate: true,
                ..Default::default()
            },
        )
        .expect("processes");
        let check: Vec<String> = ledger
            .errors
            .iter()
            .filter(|e| e.code == "E2005")
            .map(|e| e.message.clone())
            .collect();
        assert_eq!(check, expected, "rledger check");
        let view = padding(&ledger.balance_view());

        // The WASM `ParsedLedger`: its validation and `expandPads`.
        let load = helpers::load_and_book(source);
        let wasm = helpers::pad_expansion(
            &load.directives,
            &helpers::source_positions(&load.directive_spans, &load.source_map),
            helpers::padding_from_parse(&load.parse_result),
        );
        assert_eq!(
            at_cost(wasm.errors.iter().map(|e| e.message.clone()).collect()),
            expected,
            "ParsedLedger expandPads"
        );
        assert_eq!(
            at_cost(
                helpers::run_validation(&load)
                    .into_iter()
                    .map(|e| e.message)
                    .collect(),
            ),
            expected,
            "ParsedLedger validation"
        );
        assert_eq!(padding(&synths(wasm)), view, "ParsedLedger padding");

        // The multi-file `Ledger`: its errors and `expandPads`, before and
        // after a cache round trip.
        let files: std::collections::HashMap<String, String> =
            [("test.beancount".to_string(), source.to_string())].into();
        let Ok(multi) = parsed_ledger::Ledger::from_file_map(files, "test.beancount") else {
            panic!("the multi-file ledger loads");
        };
        let Ok(bytes) = multi.serialize() else {
            panic!("the ledger serializes");
        };
        let Ok(restored) = parsed_ledger::Ledger::from_cache(&bytes) else {
            panic!("the ledger restores");
        };
        for (name, ledger) in [("Ledger", &multi), ("restored Ledger", &restored)] {
            assert_eq!(at_cost(ledger.error_messages()), expected, "{name} errors");
            let result = ledger.pad_result();
            assert_eq!(
                at_cost(result.errors.iter().map(|e| e.message.clone()).collect()),
                expected,
                "{name} expandPads"
            );
            assert_eq!(padding(&synths(result)), view, "{name} padding");
        }

        // ffi-wasi's `expand_pads`, a native-only dependency.
        #[cfg(not(target_arch = "wasm32"))]
        {
            let ffi = rustledger_ffi_wasi::helpers::load_source(source);
            let (expanded, _) = rustledger_ffi_wasi::helpers::expand_pads(
                ffi.directives,
                ffi.directive_lines,
                &0u32,
                ffi.padding,
            );
            assert_eq!(padding(&expanded), view, "ffi-wasi padding");
        }
    }

    /// Drift guard (#2901): the WASM validation reads the ledger's options
    /// as `rledger check` does. With `tolerance_multiplier` 2, 99.97 held
    /// against a balance of 100.00 is within the tolerance: bean-check 3.2.3
    /// reports the pad unused, and nothing without the pad. A default set of
    /// options pads it, and fails the balance without the pad.
    #[test]
    fn test_wasm_validation_reads_the_tolerance_multiplier_as_check_does() {
        use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
        use std::path::Path;

        let held = "option \"tolerance_multiplier\" \"2\"\n\
            2024-01-01 open Assets:A\n2024-01-01 open Equity:O\n\
            2024-01-02 * \"x\"\n  Assets:A  99.97 USD\n  Equity:O\n";
        let balance = "2024-01-10 balance Assets:A 100.00 USD\n";
        let padded = format!("{held}2024-01-03 pad Assets:A Equity:O\n{balance}");
        let unpadded = format!("{held}{balance}");
        for (source, expected) in [
            (padded.as_str(), vec!["Unused Pad entry".to_string()]),
            (unpadded.as_str(), Vec::new()),
        ] {
            let mut vfs = VirtualFileSystem::new();
            vfs.add_file("test.beancount", source);
            let raw = Loader::new()
                .with_filesystem(Box::new(vfs))
                .load(Path::new("test.beancount"))
                .expect("loads");
            let check: Vec<String> = process(
                raw,
                &LoadOptions {
                    validate: true,
                    ..Default::default()
                },
            )
            .expect("processes")
            .errors
            .iter()
            .map(|e| e.message.clone())
            .collect();
            assert_eq!(check, expected, "rledger check");
            let wasm: Vec<String> = helpers::run_validation(&helpers::load_and_book(source))
                .into_iter()
                .map(|e| e.message)
                .collect();
            assert_eq!(wasm, check, "ParsedLedger validation");
        }
    }

    /// Helper: process source through WASM pipeline and return directives.
    fn wasm_process(source: &str) -> Vec<rustledger_core::Directive> {
        let load = helpers::load_and_book(source);
        assert!(load.errors.is_empty(), "WASM errors: {:?}", load.errors);
        load.directives
    }

    /// Parity: out-of-order transactions should be sorted by date.
    #[test]
    fn test_parity_sorting() {
        use rustledger_core::Directive;

        let source = r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-03-01 * "March"
  Expenses:Food  30 USD
  Assets:Bank

2024-01-15 * "January"
  Expenses:Food  10 USD
  Assets:Bank

2024-02-15 * "February"
  Expenses:Food  20 USD
  Assets:Bank
"#;
        let cli = cli_process(source);
        let wasm = wasm_process(source);

        // Both should have same directive count
        assert_eq!(cli.len(), wasm.len(), "directive count mismatch");

        // Both should be sorted by date
        let cli_dates: Vec<_> = cli.iter().map(rustledger_core::Directive::date).collect();
        let wasm_dates: Vec<_> = wasm.iter().map(rustledger_core::Directive::date).collect();
        assert_eq!(cli_dates, wasm_dates, "date order mismatch");

        // Verify transactions are in chronological order
        let txn_dates: Vec<_> = wasm
            .iter()
            .filter_map(|d| match d {
                Directive::Transaction(t) => Some(t.date),
                _ => None,
            })
            .collect();
        assert!(
            txn_dates.windows(2).all(|w| w[0] <= w[1]),
            "transactions not sorted: {txn_dates:?}"
        );
    }

    /// Parity: total cost `{{ }}` produces identical per-unit costs.
    #[test]
    fn test_parity_total_cost() {
        fn get_cost_per_unit(
            directives: &[rustledger_core::Directive],
        ) -> rustledger_core::Decimal {
            directives
                .iter()
                .find_map(|d| match d {
                    rustledger_core::Directive::Transaction(t) => t.postings.iter().find_map(|p| {
                        p.cost.as_deref().and_then(|c| {
                            c.number
                                .as_ref()
                                .and_then(rustledger_core::CostNumber::per_unit)
                        })
                    }),
                    _ => None,
                })
                .expect("should have a cost")
        }

        let source = r#"
2020-01-01 open Assets:Investments PROP
2020-01-01 open Assets:Bank AUD

2020-01-16 * "Buy"
  Assets:Investments  273.2200 PROP {{150.00 AUD}}
  Assets:Bank         -150.00 AUD
"#;
        let cli = cli_process(source);
        let wasm = wasm_process(source);

        assert_eq!(
            get_cost_per_unit(&cli),
            get_cost_per_unit(&wasm),
            "per-unit cost differs between CLI and WASM"
        );
    }

    /// Parity: interpolation fills in missing amounts identically.
    #[test]
    fn test_parity_interpolation() {
        fn get_bank_amount(directives: &[rustledger_core::Directive]) -> rustledger_core::Decimal {
            directives
                .iter()
                .find_map(|d| match d {
                    rustledger_core::Directive::Transaction(t) => t.postings.iter().find_map(|p| {
                        if p.account.as_str().contains("Bank") {
                            p.units
                                .as_ref()
                                .and_then(rustledger_core::IncompleteAmount::number)
                        } else {
                            None
                        }
                    }),
                    _ => None,
                })
                .expect("should have bank posting with amount")
        }

        let source = r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank
"#;
        let cli = cli_process(source);
        let wasm = wasm_process(source);

        assert_eq!(
            get_bank_amount(&cli),
            get_bank_amount(&wasm),
            "interpolated amount differs"
        );
    }

    /// The WASM pad expansion (`expandPads`, and the query view it shares
    /// the padding with) follows the mode as `rledger check` and the CLI
    /// views do (#3239): in raw mode beancount's `pad` plugin does not run,
    /// so nothing is padded or reported, unless the source declares
    /// `beancount.ops.pad`.
    #[test]
    fn test_wasm_pad_expansion_follows_raw_mode() {
        let body = "2024-01-01 open Assets:A\n\
                    2024-01-01 open Equity:O\n\
                    2024-01-02 pad Assets:A Equity:O\n\
                    2024-01-03 balance Assets:A 10 USD\n\
                    2024-01-05 pad Assets:A Equity:O\n";
        let expansion = |source: &str| {
            let load = helpers::load_and_book(source);
            let pads = helpers::pad_expansion(
                &load.directives,
                &helpers::source_positions(&load.directive_spans, &load.source_map),
                helpers::padding_from_parse(&load.parse_result),
            );
            (pads.padding_transactions.len(), pads.errors.len())
        };
        let raw = "option \"plugin_processing_mode\" \"raw\"\n";
        // One padding entry, and the second pad unused.
        assert_eq!(expansion(body), (1, 1));
        assert_eq!(expansion(&format!("{raw}{body}")), (0, 0));
        assert_eq!(
            expansion(&format!("{raw}plugin \"beancount.ops.pad\"\n{body}")),
            (1, 1)
        );
    }

    /// Parity: CLI and WASM processing paths produce identical
    /// merged views for a single pad+balance source. Asserts the
    /// full directive vectors match, not just length — a length-
    /// only check would silently accept a divergence that swapped
    /// directive shapes (e.g. WASM emitting a Pad where CLI emits
    /// a Transaction) for the same total count.
    #[test]
    fn test_parity_pad_expansion() {
        use rustledger_booking::merge_with_padding;

        let source = r"
2024-01-01 open Assets:Bank USD
2024-01-01 open Equity:Opening USD

2024-01-01 pad Assets:Bank Equity:Opening
2024-01-15 balance Assets:Bank 1000 USD
";
        let cli = cli_process(source);
        let wasm = wasm_process(source);

        let cli_merged = merge_with_padding(&cli, rustledger_booking::Padding::DEFAULT);
        let wasm_merged = merge_with_padding(&wasm, rustledger_booking::Padding::DEFAULT);

        assert_eq!(
            cli_merged, wasm_merged,
            "merged directive vectors differ between CLI and WASM paths",
        );
    }

    // =========================================================================
    // Serialization / Caching roundtrip tests
    // =========================================================================

    #[test]
    fn test_parsed_ledger_serialize_roundtrip() {
        use crate::cache;
        use crate::editor::EditorCache;
        use crate::helpers::load_and_book;

        let source = r#"
option "title" "Cache Test"
option "operating_currency" "USD"

2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-01-15 * "Coffee" "Morning latte"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD

2024-01-20 * "Groceries"
  Expenses:Food  42.50 USD
  Assets:Bank   -42.50 USD
"#;

        // Build the payload the same way ParsedLedger.serialize() does
        let processed = load_and_book(source);
        let payload = cache::ParsedLedgerPayload {
            directives: processed.directives.clone(),
            directive_spans: processed.directive_spans.clone(),
            placeholders: Vec::new(),
            options: processed.options.clone(),
            parse_errors: Vec::new(),
            option_errors: Vec::new(),
            query_option_errors: Vec::new(),
            validation_errors: Vec::new(),
            query_refused: false,
        };

        let bytes = cache::serialize_parsed(&payload).expect("serialize");
        let restored = cache::deserialize_parsed(&bytes).expect("deserialize");

        assert_eq!(
            restored.directives.len(),
            processed.directives.len(),
            "directive count should match after roundtrip"
        );
        assert_eq!(
            restored.options.title.as_deref(),
            Some("Cache Test"),
            "title preserved"
        );
        assert_eq!(
            restored.options.operating_currencies,
            ["USD"],
            "operating currencies preserved"
        );

        // Verify the from_cache path works (re-parses source for editor features)
        let parse_result = rustledger_parser::parse(source);
        let editor_cache = EditorCache::new(source, &parse_result);
        assert!(
            !editor_cache.accounts.is_empty(),
            "editor cache should have accounts after re-parse"
        );
    }

    #[test]
    fn test_ledger_serialize_roundtrip() {
        use crate::cache;
        use crate::helpers::load_and_book;

        let source = r#"
option "title" "Multi Cache"
option "operating_currency" "EUR"

2024-01-01 open Assets:Bank EUR
2024-01-01 open Expenses:Rent EUR

2024-02-01 * "Rent"
  Expenses:Rent  800 EUR
  Assets:Bank   -800 EUR
"#;

        let processed = load_and_book(source);
        let payload = cache::LedgerPayload {
            directives: processed.directives.clone(),
            options: processed.options.clone(),
            account_type_names: Vec::new(),
            booking_method: "STRICT".to_string(),
            tolerance_multiplier: "0.5".to_string(),
            pads: true,
            directive_lines: Vec::new(),
            directive_file_ranks: Vec::new(),
            summary_account_names: Vec::new(),
            errors: Vec::new(),
            query_errors: Vec::new(),
            query_refused: false,
        };

        let bytes = cache::serialize_ledger(&payload).expect("serialize");
        let restored = cache::deserialize_ledger(&bytes).expect("deserialize");

        assert_eq!(
            restored.directives.len(),
            processed.directives.len(),
            "directive count should match after roundtrip"
        );
        assert_eq!(restored.options.title.as_deref(), Some("Multi Cache"));

        // Verify EditorCache can be rebuilt from restored directives
        let editor_cache = crate::editor::EditorCache::from_directives(&restored.directives);
        assert!(
            !editor_cache.accounts.is_empty(),
            "editor cache should have accounts from restored directives"
        );
    }

    #[test]
    fn test_serialize_rejects_corrupted_bytes() {
        use crate::cache;

        // Bad magic
        assert!(cache::deserialize_ledger(b"GARBAGE_DATA_HERE").is_err());
        assert!(cache::deserialize_parsed(b"GARBAGE_DATA_HERE").is_err());

        // Too short
        assert!(cache::deserialize_ledger(b"short").is_err());
    }

    #[test]
    fn test_hash_sources_api() {
        let h1 = hash_sources(vec!["source v1".to_string()]);
        let h2 = hash_sources(vec!["source v1".to_string()]);
        let h3 = hash_sources(vec!["source v2".to_string()]);

        assert_eq!(h1, h2, "same content → same hash");
        assert_ne!(h1, h3, "different content → different hash");
        assert_eq!(h1.len(), 64, "SHA-256 produces 64 hex chars");
    }
}
