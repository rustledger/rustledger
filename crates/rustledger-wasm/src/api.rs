//! Public WASM API functions.
//!
//! These functions are exposed to JavaScript via wasm-bindgen.

use std::collections::HashMap;
use std::path::Path;
use wasm_bindgen::prelude::*;

use rustledger_core::Directive;
use rustledger_loader::{FileSystem, LoadError};
use rustledger_parser::parse as parse_beancount;

use crate::convert::{directive_to_json, value_to_cell};
use crate::helpers::{
    extract_options, has_fatal, load_and_book, option_warnings_to_errors, parse_errors_to_wasm,
    run_validation, to_js, validate_option_tuples,
};
#[cfg(feature = "completions")]
use crate::types::{CompletionJson, CompletionResultJson};
use crate::types::{
    Error, FormatResult, Ledger, PadResult, ParseResult, QueryResult, ValidationResult,
};
#[cfg(feature = "plugins")]
use crate::types::{PluginInfo, PluginResult};
use crate::utils::LineLookup;

/// Convert load errors to detailed Error objects with line/column info,
/// placed through `source_map` (the load's).
///
/// This preserves parse error details that would be lost by simple `to_string()`.
///
/// Each parse error is the loader's
/// ([`rustledger_loader::parse_errors_to_ledger_errors`], behind the FFI),
/// placed with [`crate::helpers::ledger_error_to_wasm`]: the parser's
/// message as is, the file in its own field, and the span's end. The
/// single-source surfaces map the same fields with
/// [`crate::helpers::parse_error_fields`] (which says why), and
/// `parse_error_mapping_parity` in `src/helpers.rs` pins the two to agree.
/// This prefixed the message with the file's path (`main.beancount: parse
/// error: ...`), unlike `rledger check`, the FFI and the single-source
/// surfaces (#2961).
pub fn load_errors_to_errors(
    load_errors: &[LoadError],
    source_map: &rustledger_loader::SourceMap,
) -> Vec<Error> {
    let mut errors = Vec::new();

    for load_error in load_errors {
        match load_error {
            LoadError::ParseErrors { .. } => {
                errors.extend(
                    rustledger_loader::parse_errors_to_ledger_errors(load_error, source_map)
                        .into_iter()
                        .map(|e| crate::helpers::ledger_error_to_wasm(e, source_map)),
                );
            }
            other => {
                // Other errors use default string conversion. When the failure
                // came from an `include`, attach that directive's file/line so
                // hosts (dashboard Errors page, mobile notifications) are not
                // forced to show "Unknown".
                let mut err = Error::new(other.to_string()).with_phase("parse");
                if let Some(site) = other.include_site() {
                    err = err.with_file(Some(site.file.display().to_string()));
                    if source_map.get(usize::from(site.file_id)).is_some()
                        && let (Some(start), Some(end)) = (
                            source_map.locate(site.file_id, site.span.start()),
                            source_map.locate(site.file_id, site.span.end()),
                        )
                    {
                        err = err.with_span(
                            (start.line as u32, start.column as u32),
                            (end.line as u32, end.column as u32),
                        );
                    }
                }
                errors.push(err);
            }
        }
    }

    errors
}

/// Parse a Beancount source string.
///
/// Returns a `ParseResult` with the parsed ledger and any errors.
#[wasm_bindgen]
pub fn parse(source: &str) -> Result<JsValue, JsError> {
    let result = parse_beancount(source);
    let lookup = LineLookup::new(source);

    let mut errors: Vec<Error> = parse_errors_to_wasm(&result.errors, source);

    // This entry point never builds a loader `Options`, so nothing here used to
    // raise E7001/E7002 and an invalid option was invisible (#2299). Validating
    // the tuples is option-only work — no IO, no booking — so `parse` stays as
    // cheap as its name promises.
    errors.extend(validate_option_tuples(&result.options, &lookup));

    // Extract options from parsed result
    let options = extract_options(&result.options);

    let ledger = Some(Ledger {
        directives: result
            .directives
            .iter()
            .map(|spanned| directive_to_json(&spanned.value))
            .collect(),
        options,
    });

    let parse_result = ParseResult { ledger, errors };
    to_js(&parse_result)
}

/// Validate a Beancount source string.
///
/// Parses, interpolates, and validates in one step.
/// Returns a `ValidationResult` indicating whether the ledger is valid.
#[wasm_bindgen(js_name = "validateSource")]
pub fn validate_source(source: &str) -> Result<JsValue, JsError> {
    to_js(&validate_source_result(source))
}

/// What [`validate_source`] answers with, as Rust, so the cross-surface drift
/// guard (`rustledger-surface-parity-tests`) runs the export's own body.
// `pub` for `crate::surface_probe`. `api` is a private module, so this is
// crate-private anyway, and `pub(crate)` trips `clippy::redundant_pub_crate`.
pub fn validate_source_result(source: &str) -> ValidationResult {
    let load = load_and_book(source);
    // Validation runs whatever loaded, as `rledger check` does (#2937); an
    // invalid option, reported beside it, does not stop it (#2299).
    let validation_errors = run_validation(&load);
    // Without a booking failure that restates an E3002 the validation
    // reports: one cause, one error, as `rledger check` gives (#2998).
    let mut errors = load.reported_errors_beside_validation();
    errors.extend(validation_errors);

    ValidationResult {
        // Warnings do not invalidate a ledger (matching `rledger check`, which
        // exits 0 on warning-only input); only actual errors do.
        valid: !has_fatal(&errors),
        errors,
    }
}

/// Run a BQL query on a Beancount source string.
///
/// Parses the source, interpolates, then executes the query.
/// Returns a `QueryResult` with columns, rows, and any errors.
#[wasm_bindgen]
pub fn query(source: &str, query_str: &str) -> Result<JsValue, JsError> {
    use rustledger_booking::merge_with_padding_spanned;
    use rustledger_query::{Executor, parse as parse_query};

    let load = load_and_book(source);

    // Refuse only by the rule the file-based query surfaces share (#2861,
    // #2882): a parse error or a booking failure. Any other load error, a
    // plugin's error or an include the text cannot resolve, is reported beside
    // the rows, as bean-query answers over it; before #2882 every
    // severity-error refused here (`has_fatal`), a plugin's included.
    if load.query_blocked {
        let result = QueryResult {
            columns: Vec::new(),
            rows: Vec::new(),
            errors: load.reported_query_errors(),
        };
        return to_js(&result);
    }

    // Carry the load's errors and warnings through every result path so
    // callers still see them alongside (or instead of) query output.
    let warnings = load.reported_query_errors();

    // Parse the query
    let query = match parse_query(query_str) {
        Ok(q) => q,
        Err(e) => {
            let mut errors = warnings;
            errors.push(Error::new(e.to_string()));
            let result = QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                errors,
            };
            return to_js(&result);
        }
    };

    // Merge pad-synthesized transactions: query is a balance-
    // computing consumer (#1288). `merge_with_padding` preserves
    // Pad directives so `FROM #entries WHERE type = 'pad'` audits
    // continue to enumerate them, AND handles multi-pad shadowing
    // (#1300) correctly by construction via `process_pads`.
    // Spanned, with the text named `<string>`, so the source columns resolve
    // (#2825); `#balances.discrepancy` is computed only if the query reads it
    // (#2823). The same constructor as the CLI and the FFI component.
    let source_map = &load.source_map;
    let spanned = crate::helpers::spanned_directives(&load.directives, &load.directive_spans);
    let directives = merge_with_padding_spanned(
        &spanned,
        crate::helpers::padding_from_parse(&load.parse_result),
    );
    let options = &load.parse_result.options;
    let memo = std::sync::OnceLock::new();
    let mut executor = Executor::for_ledger(
        &directives,
        source_map,
        crate::helpers::lazy_query_context(
            source_map,
            &memo,
            crate::helpers::account_types_from_raw(options),
            crate::helpers::booking_method_from_raw(options),
            crate::helpers::summary_accounts_from_raw(options),
        ),
    );
    match executor.execute(&query) {
        Ok(result) => {
            let rows: Vec<Vec<_>> = result
                .rows
                .iter()
                .map(|row| row.iter().map(value_to_cell).collect())
                .collect();

            let query_result = QueryResult {
                columns: result.columns,
                rows,
                errors: warnings,
            };
            to_js(&query_result)
        }
        Err(e) => {
            let mut errors = warnings;
            errors.push(Error::new(format!("Query execution error: {e}")));
            let result = QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                errors,
            };
            to_js(&result)
        }
    }
}

/// Get version information.
///
/// Returns the version string of the rustledger-wasm package.
#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

/// Format a Beancount source string.
///
/// Parses and reformats with consistent alignment.
/// Returns a `FormatResult` with the formatted source or errors.
#[wasm_bindgen]
pub fn format(source: &str) -> Result<JsValue, JsError> {
    use rustledger_parser::format::format_source_with_parsed;

    let parse_result = parse_beancount(source);

    if !parse_result.errors.is_empty() {
        let result = FormatResult {
            formatted: None,
            errors: parse_errors_to_wasm(&parse_result.errors, source),
        };
        return to_js(&result);
    }

    // Reuse the `parse_result` we produced for the error gate above
    // instead of letting `format_source` re-parse. Byte-identical
    // output per parser-side `format_source_with_parsed_matches_format_source`.
    let formatted = format_source_with_parsed(&parse_result, source);

    let result = FormatResult {
        formatted: Some(formatted),
        errors: Vec::new(),
    };
    to_js(&result)
}

/// Process pad directives and expand them.
///
/// Returns directives with pad-generated transactions included.
#[wasm_bindgen(js_name = "expandPads")]
pub fn expand_pads(source: &str) -> Result<JsValue, JsError> {
    let load = load_and_book(source);

    // Return early only on actual errors (parse/booking); warnings must not
    // abort processing.
    if has_fatal(&load.errors) {
        let result = PadResult {
            directives: Vec::new(),
            padding_transactions: Vec::new(),
            errors: load.reported_errors(),
        };
        return to_js(&result);
    }

    // Carry non-fatal load warnings through to the result.
    let mut errors = load.reported_errors();

    // Process pads, with the kept spans as source locations, as every WASM
    // surface pads (`helpers::pad_expansion`).
    let pad_result = crate::helpers::pad_expansion(
        &load.directives,
        &crate::helpers::source_positions(&load.directive_spans, &load.source_map),
        crate::helpers::padding_from_parse(&load.parse_result),
    );
    errors.extend(
        pad_result
            .errors
            .iter()
            .map(|e| Error::new(e.message.clone())),
    );

    let result = PadResult {
        // The source stream, verbatim — `process_pads` no longer
        // echoes its input back, so read it from the directives we
        // already loaded instead of from the result.
        directives: load.directives.iter().map(directive_to_json).collect(),
        padding_transactions: pad_result
            .padding_transactions
            .iter()
            .map(|txn| directive_to_json(&Directive::Transaction(txn.clone())))
            .collect(),
        errors,
    };
    to_js(&result)
}

/// Materialize a plugin's `ops` against its input wrapper list,
/// producing the resulting flat wrapper list. Used by WASM entry
/// points that need to round-trip a plugin's output back to
/// `Vec<Directive>` for JSON serialization.
#[cfg(feature = "plugins")]
pub fn materialize_plugin_ops(
    input: &[rustledger_plugin::types::DirectiveWrapper],
    output: &rustledger_plugin::types::PluginOutput,
) -> Vec<rustledger_plugin::types::DirectiveWrapper> {
    let mut out = Vec::with_capacity(output.ops.len());
    for op in &output.ops {
        match op {
            rustledger_plugin::PluginOp::Keep(i) => {
                if let Some(w) = input.get(*i) {
                    out.push(w.clone());
                }
            }
            rustledger_plugin::PluginOp::Modify(_, w) | rustledger_plugin::PluginOp::Insert(w) => {
                out.push(w.clone());
            }
            rustledger_plugin::PluginOp::Delete(_) => {}
        }
    }
    out
}

/// Run a single named plugin against a Beancount source and return
/// the resulting directives as JSON.
#[cfg(feature = "plugins")]
#[wasm_bindgen(js_name = "runPlugin")]
pub fn run_plugin(source: &str, plugin_name: &str) -> Result<JsValue, JsError> {
    use rustledger_plugin::{
        NativePluginRegistry, PluginInput, PluginOptions, directives_to_wrappers,
        wrappers_to_directives,
    };

    let load = load_and_book(source);

    // Return early only on actual errors (parse/booking); warnings must not
    // abort processing.
    if has_fatal(&load.errors) {
        let result = PluginResult {
            directives: Vec::new(),
            errors: load.reported_errors(),
        };
        return to_js(&result);
    }

    // Carry non-fatal load warnings through every result path.
    let warnings = load.reported_errors();

    // Find and run the plugin
    let registry = NativePluginRegistry::global();
    // External API runs plugins on already-booked input — synth
    // plugins are a loader-internal concern and would re-emit Opens
    // for accounts the booking pass already opened.
    let Some(plugin) = registry.find_regular(plugin_name) else {
        let mut errors = warnings;
        errors.push(Error::new(format!("Unknown plugin: {plugin_name}")));
        let result = PluginResult {
            directives: Vec::new(),
            errors,
        };
        return to_js(&result);
    };

    // Convert directives to plugin format and run
    let wrappers = directives_to_wrappers(&load.directives);
    let input = PluginInput {
        directives: wrappers,
        options: PluginOptions::default(),
        config: None,
    };

    let input_dirs = input.directives.clone();
    let output = plugin.process(input);

    // Materialize ops back to wrappers, then convert.
    let materialized_wrappers = materialize_plugin_ops(&input_dirs, &output);
    let output_directives = match wrappers_to_directives(&materialized_wrappers) {
        Ok(dirs) => dirs,
        Err(e) => {
            let mut errors = warnings;
            errors.push(Error::new(format!("Conversion error: {e}")));
            let result = PluginResult {
                directives: Vec::new(),
                errors,
            };
            return to_js(&result);
        }
    };

    let mut errors = warnings;
    errors.extend(output.errors.iter().map(|e| match e.severity {
        rustledger_plugin::PluginErrorSeverity::Warning => Error::warning(e.message.clone()),
        rustledger_plugin::PluginErrorSeverity::Error => Error::new(e.message.clone()),
    }));
    let result = PluginResult {
        directives: output_directives.iter().map(directive_to_json).collect(),
        errors,
    };
    to_js(&result)
}

/// List available native plugins.
///
/// Returns an array of `PluginInfo` objects with name and description.
#[cfg(feature = "plugins")]
#[wasm_bindgen(js_name = "listPlugins")]
pub fn list_plugins() -> Result<JsValue, JsError> {
    use rustledger_plugin::NativePluginRegistry;

    let registry = NativePluginRegistry::global();
    let plugins: Vec<PluginInfo> = registry
        .iter()
        .map(|p| PluginInfo {
            name: p.name().to_string(),
            description: p.description().to_string(),
        })
        .collect();

    to_js(&plugins)
}

/// Calculate account balances.
///
/// Shorthand for `query(source, "BALANCES")`.
#[wasm_bindgen]
pub fn balances(source: &str) -> Result<JsValue, JsError> {
    query(source, "BALANCES")
}

/// Get BQL query completions at cursor position.
///
/// Returns context-aware completions for the BQL query language.
#[cfg(feature = "completions")]
#[wasm_bindgen(js_name = "bqlCompletions")]
pub fn bql_completions(partial_query: &str, cursor_pos: usize) -> Result<JsValue, JsError> {
    use rustledger_query::completions;

    let result = completions::complete(partial_query, cursor_pos);

    let json_result = CompletionResultJson {
        completions: result
            .completions
            .into_iter()
            .map(|c| CompletionJson {
                text: c.text,
                category: c.category.as_str().to_string(),
                description: c.description,
            })
            .collect(),
        context: format!("{:?}", result.context),
    };

    to_js(&json_result)
}

/// Parse multiple Beancount files with include resolution.
///
/// This function accepts a map of file paths to file contents and an entry point,
/// resolving `include` directives across the files. This enables multi-file ledgers
/// in WASM environments where filesystem access is not available.
///
/// On a clean parse, the returned directives are run through the same processing
/// pipeline as `validateMultiFile` / `queryMultiFile` (sort → synth-plugins →
/// book → regular-plugins, validation excluded), so they are sorted, include
/// plugin-synthesized `Open`/`Document` directives, and have booked amounts —
/// consistent with the other multi-file surfaces. If parsing produced errors, the
/// raw parsed directives are returned instead (the pipeline is not run on a
/// malformed ledger) alongside those errors.
///
/// # Arguments
///
/// * `files` - A JavaScript object mapping file paths to their contents.
///   Example: `{ "main.beancount": "include \"accounts.beancount\"", "accounts.beancount": "..." }`
/// * `entry_point` - The main file to start loading from (must exist in `files`).
///
/// # Returns
///
/// A `ParseResult` with the parsed ledger from all files and any errors.
///
/// # Example (JavaScript)
///
/// ```javascript
/// const result = parseMultiFile({
///   "main.beancount": `
///     include "accounts.beancount"
///     2024-01-15 * "Coffee"
///       Expenses:Food  5.00 USD
///       Assets:Bank
///   `,
///   "accounts.beancount": `
///     2024-01-01 open Assets:Bank USD
///     2024-01-01 open Expenses:Food USD
///   `
/// }, "main.beancount");
/// ```
#[wasm_bindgen(js_name = "parseMultiFile")]
pub fn parse_multi_file(files: JsValue, entry_point: &str) -> Result<JsValue, JsError> {
    use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};

    // Parse the JavaScript object to a HashMap
    let file_map: HashMap<String, String> = serde_wasm_bindgen::from_value(files)
        .map_err(|e| JsError::new(&format!("Invalid files object: {e}")))?;

    if file_map.is_empty() {
        return Err(JsError::new("Files map cannot be empty"));
    }

    // Create virtual filesystem with all files
    let vfs = VirtualFileSystem::from_files(file_map);

    // Check entry point exists using VFS path normalization
    if !vfs.exists(Path::new(entry_point)) {
        return Err(JsError::new(&format!(
            "Entry point '{entry_point}' not found in files map"
        )));
    }

    // Create loader with virtual filesystem
    let mut loader = Loader::new().with_filesystem(Box::new(vfs));

    // Load from entry point
    let load_result = match loader.load(Path::new(entry_point)) {
        Ok(result) => result,
        Err(e) => {
            let result = ParseResult {
                ledger: None,
                errors: vec![Error::new(format!("Load error: {e}"))],
            };
            return to_js(&result);
        }
    };

    // Collect load errors with detailed parse error info
    let mut errors = load_errors_to_errors(&load_result.errors, &load_result.source_map);

    // Extract options from loader options
    let options = crate::types::LedgerOptions {
        title: load_result.options.title.clone(),
        operating_currencies: load_result.options.operating_currency.clone(),
    };

    // Run the canonical processing pipeline (sort → synth-plugins → book →
    // regular-plugins) on a clean parse, so the directive stream matches what
    // `validateMultiFile` / `queryMultiFile` see — sorted, with synthesized
    // Opens/Documents, and booked amounts. (Previously this used a manual
    // per-transaction interpolate loop that skipped sort/synth/booking, so a JS
    // consumer got an unsorted, synth-free, merely-interpolated stream.)
    // Validation is OFF: this is the parse surface, so it surfaces parse + booking
    // errors but not balance/assertion failures.
    //
    // On parse errors we keep the raw directives we managed to parse rather than
    // book a malformed ledger (mirroring the old "interpolate only when clean").
    let directives: Vec<Directive> = if errors.is_empty() {
        let process_options = LoadOptions {
            validate: false,
            ..Default::default()
        };
        match process(load_result, &process_options) {
            Ok(ledger) => {
                errors.extend(
                    ledger
                        .errors
                        .into_iter()
                        .map(|e| crate::helpers::ledger_error_to_wasm(e, &ledger.source_map)),
                );
                ledger.directives.into_iter().map(|s| s.value).collect()
            }
            Err(e) => {
                let result = ParseResult {
                    ledger: None,
                    errors: vec![Error::new(format!("Processing error: {e}"))],
                };
                return to_js(&result);
            }
        }
    } else {
        load_result
            .directives
            .into_iter()
            .map(|s| s.value)
            .collect()
    };

    let ledger = Some(Ledger {
        directives: directives.iter().map(directive_to_json).collect(),
        options,
    });

    let result = ParseResult { ledger, errors };
    to_js(&result)
}

/// The validation pipeline, over whichever [`FileSystem`] it is handed.
///
/// One body for every backend: a file map through `validateMultiFile`, host
/// callbacks through `validateWithHost`. Include resolution, ordering, glob
/// expansion, duplicate detection and per-file error attribution belong to the
/// loader in both cases — which is the point of #2101, and would be undone by
/// giving either entry point its own copy of this.
// `pub` only for `helpers`' tests. `api` is a private module, so this is
// crate-private anyway, and `pub(crate)` trips `clippy::redundant_pub_crate`.
pub fn validate_with_filesystem(
    fs: Box<dyn rustledger_loader::FileSystem>,
    entry_point: &str,
) -> ValidationResult {
    use rustledger_loader::{LoadOptions, Loader, process};

    let mut loader = Loader::new().with_filesystem(fs);

    // Load from entry point
    let mut load_result = match loader.load(Path::new(entry_point)) {
        Ok(result) => result,
        Err(e) => {
            let result = ValidationResult {
                valid: false,
                errors: vec![Error::new(format!("Load error: {e}"))],
            };
            return result;
        }
    };

    // The option diagnostics, each at its option's file and line, as
    // `rledger check` reports them (#2925). They were missing here, so an
    // invalid option in any file of the tree validated clean while `check`
    // exits 1 on it. Read before `process` consumes the options, so a
    // processing failure still reports them, as `check` does.
    let option_errors = option_warnings_to_errors(&load_result.options.warnings);

    // Validate whatever loaded: no load error stops validation, as none stops
    // it in `rledger check` or in bean-check (#2949). This used to stop before
    // validating on any load error but a duplicate include, an include cycle
    // or an empty glob, so one syntax error, or an include of a missing file,
    // hid every other finding. `check` reports and validates past every load
    // error (a missing, unreadable or directory include, a duplicate include,
    // an include cycle, an empty glob, a confined path); only a failure to
    // load the entry point itself stops it, as the `Err` arm above stops here.
    //
    // The parse errors are rendered here one by one with their code and line,
    // rather than folded by `process` into one line-less `parse errors in
    // <path>`; every other load error stays for `process`, the canonical
    // renderer of those (`load_error_to_ledger_error`: E0001-E0007, at the
    // include's file and line), as
    // in `Ledger::from_file_map`.
    let parse_failures = load_result.take_parse_errors();
    let mut errors = load_errors_to_errors(&parse_failures, &load_result.source_map);

    // Run the shared processing pipeline:
    // sort → synth-plugins → Early validation → book → regular-plugins → Late validation → finalize
    let options = LoadOptions {
        validate: true,
        ..Default::default()
    };

    let ledger = match process(load_result, &options) {
        Ok(ledger) => ledger,
        Err(e) => {
            errors.push(Error::new(format!("Processing error: {e}")));
            errors.extend(option_errors);
            return ValidationResult {
                valid: false,
                errors,
            };
        }
    };

    errors.extend(crate::helpers::reported_ledger_errors(
        ledger.errors,
        &ledger.source_map,
    ));
    errors.extend(option_errors);

    ValidationResult {
        // Warnings do not invalidate a ledger; only actual errors do.
        valid: !has_fatal(&errors),
        errors,
    }
}

/// Validate multiple Beancount files with include resolution.
///
/// Similar to `parseMultiFile`, but also runs validation.
/// Returns a `ValidationResult` indicating whether the ledger is valid.
#[wasm_bindgen(js_name = "validateMultiFile")]
pub fn validate_multi_file(files: JsValue, entry_point: &str) -> Result<JsValue, JsError> {
    // Parse the JavaScript object to a HashMap
    let file_map: HashMap<String, String> = serde_wasm_bindgen::from_value(files)
        .map_err(|e| JsError::new(&format!("Invalid files object: {e}")))?;

    if file_map.is_empty() {
        return Err(JsError::new("Files map cannot be empty"));
    }

    to_js(&validate_file_map(file_map, entry_point).map_err(|e| JsError::new(&e))?)
}

/// What [`validate_multi_file`] answers with once the files are a map, as
/// Rust, so the cross-surface drift guard runs the export's own body.
///
/// # Errors
///
/// The message `validateMultiFile` throws when `entry_point` is not in the map.
// `pub` for `crate::surface_probe` (see `validate_source_result`).
pub fn validate_file_map(
    file_map: HashMap<String, String>,
    entry_point: &str,
) -> Result<ValidationResult, String> {
    use rustledger_loader::VirtualFileSystem;

    // Create virtual filesystem with all files
    let vfs = VirtualFileSystem::from_files(file_map);

    // Check entry point exists using VFS path normalization
    if !vfs.exists(Path::new(entry_point)) {
        return Err(format!(
            "Entry point '{entry_point}' not found in files map"
        ));
    }

    Ok(validate_with_filesystem(Box::new(vfs), entry_point))
}

/// Validate a ledger whose files the HOST supplies, one at a time.
///
/// `host` is an object with:
///
/// - `readFile(path) => string | null`: required. `null` means "no such
///   file", which the loader reports as a missing include against the file
///   that asked for it, and a query answers over. A throw means the same,
///   unless the thrown error carries a `code` other than `ENOENT`, as Node's
///   `fs` errors do (`EACCES`, `EISDIR`, ...): then the file exists but could
///   not be read, which stops a query, as it stops `rledger query` (#2861). A
///   host that can tell an unreadable file from a missing one should set
///   `code` on what it throws.
/// - `glob(pattern) => string[]` — optional. Without it, a glob `include`
///   reports "does not match any files", as a backend without glob support
///   does. Return paths spelled as the pattern is (relative for a relative
///   one), as Node's `fs.globSync` does: a path the pattern does not match by
///   the loader's rule, such as a hidden file for `*`, is left out.
/// - `realpath(path) => string` — optional, and the interesting one. The
///   loader de-duplicates by the path this returns, so a host that resolves
///   symlinks (and, on a case-insensitive filesystem, case) gets a file
///   reached two ways loaded ONCE, without the caller having to know that
///   include graphs can contain diamonds.
/// - `exists(path) => boolean` — optional. Asked whether each `document`
///   directive's file exists (a missing one is E8001, as in `rledger check`);
///   a throw means no. Without it, a file exists when `readFile` returns its
///   contents (#3621).
///
/// # Why this exists alongside `validateMultiFile`
///
/// `validateMultiFile` takes every file up front, which means the CALLER has
/// to know which files a ledger contains — so it walks `include` directives
/// itself. That is a second implementation of the loader's include handling,
/// and the MCP server's copy was wrong four separate ways before it was
/// replaced (#2100). Here the host supplies primitives that encode nothing
/// about beancount, and the walking has one implementation: this one, the
/// same `Loader` behind `rledger check` (#2101).
///
/// # Errors
///
/// When `host` is not an object carrying a callable `readFile`.
#[wasm_bindgen(js_name = "validateWithHost")]
pub fn validate_with_host(host: &JsValue, entry_point: &str) -> Result<JsValue, JsError> {
    use crate::host_fs::{HostFs, HostScope};

    // Held for the whole call; cleared on drop, including on an early return.
    let _scope = HostScope::install(host).map_err(|e| JsError::new(&e))?;
    let result = validate_with_filesystem(Box::new(HostFs), entry_point);
    to_js(&result)
}

/// Run a BQL query over a ledger whose files the HOST supplies.
///
/// Same contract as [`validate_with_host`]; see it for the shape of `host`.
///
/// # Errors
///
/// When `host` is not an object carrying a callable `readFile`.
#[wasm_bindgen(js_name = "queryWithHost")]
pub fn query_with_host(
    host: &JsValue,
    entry_point: &str,
    query_str: &str,
) -> Result<JsValue, JsError> {
    use crate::host_fs::{HostFs, HostScope};

    let _scope = HostScope::install(host).map_err(|e| JsError::new(&e))?;
    query_with_filesystem(Box::new(HostFs), entry_point, query_str)
}

/// The query pipeline, over whichever [`FileSystem`] it is handed.
///
/// Companion to [`validate_with_filesystem`]; see it for why both entry points
/// share one body rather than each carrying a copy.
fn query_with_filesystem(
    fs: Box<dyn rustledger_loader::FileSystem>,
    entry_point: &str,
    query_str: &str,
) -> Result<JsValue, JsError> {
    use rustledger_booking::merge_with_padding_spanned;
    use rustledger_loader::{LoadOptions, Loader, process};
    use rustledger_query::executor::LedgerContext;
    use rustledger_query::{Executor, parse as parse_query};
    let mut loader = Loader::new().with_filesystem(fs);

    // Load from entry point
    let mut load_result = match loader.load(Path::new(entry_point)) {
        Ok(result) => result,
        Err(e) => {
            let result = QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                errors: vec![Error::new(format!("Load error: {e}"))],
            };
            return to_js(&result);
        }
    };

    // Report every load error, but refuse on one that blocks queries (a
    // parse error; the in-memory filesystem cannot fail a read or a
    // decryption otherwise): the rule the file-based query surfaces share
    // (`LoadError::blocks_queries`, #2861). An include of a missing file, an
    // include cycle, a duplicate include or an empty glob is reported beside
    // the rows, as `bean-query` and `rledger query` report it.
    //
    // The parse errors are taken out and reported one by one, and the load
    // goes on to `process` whatever failed to parse (#2949), as in
    // `Ledger::from_file_map`, so a refusal over a parse error lists the
    // ledger's option diagnostics too (`Ledger::query_option_errors`, below),
    // as the FFI's `query-file` and every other WASM query surface list them.
    // This refused before `process`, so no `Ledger` existed and it listed none
    // (#2960). Every other load error stays for `process`, which reports it
    // with its E000x code.
    let parse_failures = load_result.take_parse_errors();
    let parse_blocks_queries = parse_failures.iter().any(LoadError::blocks_queries);
    let parse_errors = load_errors_to_errors(&parse_failures, &load_result.source_map);
    // Read before `process` consumes the options, for its error arm.
    let option_errors = option_warnings_to_errors(&load_result.options.warnings);

    // Run the shared processing pipeline WITH validation, as `rledger query`
    // does: `#balances.discrepancy` comes from the balance checker, which runs
    // only in a validating load (#2823). As in the CLI, only a booking
    // failure (an unbooked directive stream) stops the query; validation
    // diagnostics are reported alongside the rows. A failing assertion is
    // one of them, and a query about it must still answer.
    let options = LoadOptions {
        validate: true,
        ..Default::default()
    };

    let mut ledger = match process(load_result, &options) {
        Ok(ledger) => ledger,
        Err(e) => {
            let mut errors = parse_errors;
            errors.push(Error::new(format!("Processing error: {e}")));
            errors.extend(option_errors);
            let result = QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                errors,
            };
            return to_js(&result);
        }
    };

    // The rest of the same rule (`Ledger::blocks_queries`): a booking
    // failure leaves the directive stream unbooked, and a rejected
    // `booking_method` would book it with a method the ledger did not ask for
    // (#2911).
    let query_refused = parse_blocks_queries || ledger.blocks_queries();
    // The parse errors first, then the ledger's. Advisory-only codes (E1004,
    // closing an account with a balance) are not reported by `rledger query`
    // either: the same canonical predicate.
    let mut errors = parse_errors;
    errors.extend(crate::helpers::reported_ledger_errors(
        std::mem::take(&mut ledger.errors),
        &ledger.source_map,
    ));
    // Then the option diagnostics as a query lists them, through the
    // canonical (`Ledger::query_option_errors`), as the FFI's `query-file`
    // lists them: the rejected `booking_method`'s E7002 is the refusal that
    // says why the query did not answer (#2911, #2929). This surface listed
    // the refusal alone and no other option diagnostic.
    errors.extend(ledger.query_option_errors().into_iter().map(Error::from));
    if query_refused {
        let result = QueryResult {
            columns: Vec::new(),
            rows: Vec::new(),
            errors,
        };
        return to_js(&result);
    }
    // Parse the query
    let query = match parse_query(query_str) {
        Ok(q) => q,
        Err(e) => {
            let mut errors = errors;
            errors.push(Error::new(e.to_string()));
            let result = QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                errors,
            };
            return to_js(&result);
        }
    };

    // Pad-expanded and spanned, so the source columns resolve (#2825); the
    // context carries the validating load's discrepancies (#2823). The same
    // constructor as the CLI and the FFI component.
    let directives = merge_with_padding_spanned(&ledger.directives, ledger.options.padding());
    let mut executor = Executor::for_ledger(
        &directives,
        &ledger.source_map,
        LedgerContext::from_ledger(&ledger),
    );
    // `process` already carries every load error as a ledger error (E000x),
    // so the reported list is the ledger's, not the load's again.
    let load_errors = errors;
    match executor.execute(&query) {
        Ok(result) => {
            let rows: Vec<Vec<_>> = result
                .rows
                .iter()
                .map(|row| row.iter().map(value_to_cell).collect())
                .collect();

            let query_result = QueryResult {
                columns: result.columns,
                rows,
                errors: load_errors,
            };
            to_js(&query_result)
        }
        Err(e) => {
            let result = QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                errors: vec![Error::new(format!("Query execution error: {e}"))],
            };
            to_js(&result)
        }
    }
}

/// Run a BQL query on multiple Beancount files.
///
/// Similar to `query`, but accepts multiple files with include resolution.
///
/// Answers unless a file failed to parse or a transaction failed to book,
/// reporting every load error (an include of a missing file, an include
/// cycle, ...) beside the rows: the rule the file-based query surfaces share
/// (`LoadError::blocks_queries`, #2861).
///
/// Note: Glob patterns in `include` directives are not supported in multi-file mode
/// since there is no real filesystem to enumerate. Use explicit file paths instead.
#[wasm_bindgen(js_name = "queryMultiFile")]
pub fn query_multi_file(
    files: JsValue,
    entry_point: &str,
    query_str: &str,
) -> Result<JsValue, JsError> {
    use rustledger_loader::VirtualFileSystem;

    // Parse the JavaScript object to a HashMap
    let file_map: HashMap<String, String> = serde_wasm_bindgen::from_value(files)
        .map_err(|e| JsError::new(&format!("Invalid files object: {e}")))?;

    if file_map.is_empty() {
        return Err(JsError::new("Files map cannot be empty"));
    }

    // Create virtual filesystem with all files
    let vfs = VirtualFileSystem::from_files(file_map);

    // Check entry point exists using VFS path normalization
    if !vfs.exists(Path::new(entry_point)) {
        return Err(JsError::new(&format!(
            "Entry point '{entry_point}' not found in files map"
        )));
    }

    query_with_filesystem(Box::new(vfs), entry_point, query_str)
}

/// Compute a SHA-256 fingerprint of one or more source strings.
///
/// Returns the fingerprint as a lowercase hex string. Store this value
/// alongside serialized ledger bytes and compare on subsequent loads to
/// detect whether the source has changed.
///
/// Each string is separated by a NUL byte before hashing so that
/// `["ab", "c"]` produces a different fingerprint from `["a", "bc"]`.
///
/// The fingerprint is order-sensitive: `["a", "b"]` hashes differently
/// from `["b", "a"]`. Callers using an unordered collection should sort
/// by filename first for deterministic results.
#[wasm_bindgen(js_name = "hashSources")]
#[allow(clippy::needless_pass_by_value)] // wasm-bindgen requires owned Vec<String>
pub fn hash_sources(sources: Vec<String>) -> String {
    let refs: Vec<&str> = sources.iter().map(String::as_str).collect();
    crate::cache::hash_sources(&refs)
}

#[cfg(test)]
mod load_error_tests {
    use super::*;
    use rustledger_loader::VirtualFileSystem;
    use std::collections::HashMap;

    /// Drift guard (#2925): `validateMultiFile` reports the option
    /// diagnostics, at the file and line the loader gives them, which is what
    /// `rledger check` prints; an invalid option in an included file makes
    /// the ledger invalid, as `check` exits 1 on it.
    #[test]
    fn validate_reports_option_errors_located_like_check() {
        use crate::parsed_ledger::option_warning_severity_tests::{
            included_option_files, loader_located,
        };
        let result = validate_with_filesystem(
            Box::new(VirtualFileSystem::from_files(included_option_files())),
            "main.beancount",
        );
        let located: Vec<_> = result
            .errors
            .iter()
            .filter(|e| e.code.as_deref().is_some_and(|c| c.starts_with("E70")))
            .map(|e| (e.code.clone(), e.file.clone(), e.line))
            .collect();
        assert_eq!(located.len(), 3, "{:?}", result.errors);
        assert_eq!(located, loader_located(included_option_files()));
        assert!(!result.valid, "E7008 in an include is an error");
    }

    /// A missing include is reported, the rest of the ledger is validated
    /// (#2949), and the option diagnostics come with it, as `rledger check`
    /// reports all of them.
    #[test]
    fn validate_reports_option_errors_beside_a_missing_include() {
        let files = HashMap::from([(
            "main.beancount".to_string(),
            "option \"nosuch\" \"x\"\ninclude \"missing.beancount\"\n".to_string(),
        )]);
        let result = validate_with_filesystem(
            Box::new(VirtualFileSystem::from_files(files)),
            "main.beancount",
        );
        let e7001 = result
            .errors
            .iter()
            .find(|e| e.code.as_deref() == Some("E7001"))
            .unwrap_or_else(|| panic!("E7001 must be reported: {:?}", result.errors));
        assert_eq!(
            (e7001.file.as_deref(), e7001.line, e7001.column),
            (Some("main.beancount"), Some(1), Some(1))
        );
        assert!(!result.valid);
    }

    /// A diamond — `shared` reached directly and again through `mid` — that
    /// ALSO fails a balance assertion.
    ///
    /// The second error is what makes the test discriminating. Both errors
    /// being present proves the pipeline RAN; the duplicate alone would prove
    /// only that something reported it, which an abort does too. An earlier
    /// version of this test asserted just the duplicate and passed happily
    /// with the abort restored.
    fn diamond_with_a_failing_assertion() -> VirtualFileSystem {
        let mut files = HashMap::new();
        files.insert(
            "main.beancount".to_string(),
            "2020-01-01 open Assets:Cash USD\n2020-01-01 open Expenses:Food USD\n\
             include \"sub/shared.beancount\"\ninclude \"sub/mid.beancount\"\n\
             2020-06-01 balance Assets:Cash  -999999.00 USD\n"
                .to_string(),
        );
        files.insert(
            "sub/shared.beancount".to_string(),
            "2020-03-01 * \"s\"\n  Expenses:Food   100.00 USD\n  Assets:Cash    -100.00 USD\n"
                .to_string(),
        );
        files.insert(
            "sub/mid.beancount".to_string(),
            "include \"shared.beancount\"\n".to_string(),
        );
        VirtualFileSystem::from_files(files)
    }

    #[test]
    fn a_duplicate_include_is_reported_but_does_not_abort() {
        // The ledger is COMPLETE — the loader loaded the shared file once — so
        // processing must still run. Aborting instead is what made a wasm
        // query over such a ledger return no rows at all, where `rledger
        // query` prints the notice and answers.
        let result = validate_with_filesystem(
            Box::new(diamond_with_a_failing_assertion()),
            "main.beancount",
        );

        assert!(
            result
                .errors
                .iter()
                .any(|e| e.message.contains("Duplicate filename")),
            "the duplicate must be reported, as `rledger check` reports it: {:?}",
            result.errors
        );
        assert!(
            result
                .errors
                .iter()
                .any(|e| e.message.contains("Balance failed")),
            "the balance assertion must have been CHECKED, which only happens \
             if the duplicate did not abort the pipeline: {:?}",
            result.errors
        );
        assert!(!result.valid, "matching bean-check's exit 1");
    }

    #[test]
    fn missing_include_error_carries_include_file_and_line() {
        let mut files = HashMap::new();
        files.insert(
            "main.beancount".to_string(),
            "2024-01-01 open Assets:Cash\ninclude \"https://beancount.io/prices/BTCUSD\"\n"
                .to_string(),
        );
        let result = validate_with_filesystem(
            Box::new(VirtualFileSystem::from_files(files)),
            "main.beancount",
        );

        let err = result
            .errors
            .iter()
            .find(|e| e.message.contains("not found") || e.message.contains("failed to read"))
            .expect("expected a missing-include error");
        assert_eq!(
            err.file.as_deref(),
            Some("main.beancount"),
            "Filename must be the include site, not Unknown: {err:?}"
        );
        assert_eq!(
            err.line,
            Some(2),
            "Line must be the include directive, not Unknown: {err:?}"
        );
    }

    /// Both multi-file surfaces report a load error alike: `validateMultiFile`
    /// (and `validateWithHost`, the same `validate_with_filesystem`) and
    /// `Ledger.fromFiles`. A duplicate include and a missing include each
    /// get the code and the place `process` gives them, as `rledger check`
    /// prints them (E0001 at the missing include's file and line; E0004 on
    /// line 1 of the file included twice), beside a parse error rendered with its own code and line.
    /// The validate surface once rendered every load error itself, and its
    /// load errors had no code.
    #[test]
    fn validate_and_ledger_report_load_errors_alike() {
        let files: HashMap<String, String> = [
            (
                "main.beancount".to_string(),
                "include \"x.beancount\"\ninclude \"x.beancount\"\n\
                 include \"missing.beancount\"\ngarbage\n\
                 2024-01-01 open Assets:Bank\n2024-01-04 balance Assets:Bank 1 USD\n"
                    .to_string(),
            ),
            (
                "x.beancount".to_string(),
                "2024-01-01 open Equity:Opening\n".to_string(),
            ),
        ]
        .into();
        let shape = |errors: &[Error]| -> Vec<(Option<String>, Option<String>, Option<u32>)> {
            errors
                .iter()
                .map(|e| (e.code.clone(), e.file.clone(), e.line))
                .collect()
        };

        let validated = validate_with_filesystem(
            Box::new(VirtualFileSystem::from_files(files.clone())),
            "main.beancount",
        );
        let Ok(ledger) = crate::parsed_ledger::Ledger::from_file_map(files, "main.beancount")
        else {
            panic!("the ledger loads");
        };

        let validated_shape = shape(&validated.errors);
        assert_eq!(
            validated_shape,
            shape(ledger.error_list()),
            "validateMultiFile: {:?}\nLedger.fromFiles: {:?}",
            validated.errors,
            ledger.error_list()
        );
        let load = |needle: &str| {
            validated
                .errors
                .iter()
                .find(|e| e.message.contains(needle))
                .map(|e| (e.code.clone(), e.file.clone(), e.line))
        };
        let main = Some("main.beancount".to_string());
        // A duplicate on line 1 of the file included twice, as `rledger
        // check` prints it.
        assert_eq!(
            load("Duplicate filename"),
            Some((
                Some("E0004".to_string()),
                Some("x.beancount".to_string()),
                Some(1)
            )),
            "{:?}",
            validated.errors
        );
        assert_eq!(
            load("missing.beancount"),
            Some((Some("E0001".to_string()), main.clone(), Some(3))),
            "{:?}",
            validated.errors
        );
        assert!(
            validated_shape.contains(&(Some("P0012".to_string()), main, Some(4))),
            "the parse error keeps its code and line: {:?}",
            validated.errors
        );
        assert!(
            validated
                .errors
                .iter()
                .any(|e| e.message.contains("Balance failed")),
            "and the ledger is validated past them: {:?}",
            validated.errors
        );
    }
}
