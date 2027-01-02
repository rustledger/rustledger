//! Diagnostics handler for publishing parse and validation errors.

use lsp_types::{Diagnostic, DiagnosticSeverity, Position, Range};
use rustledger_booking::BookingEngine;
use rustledger_core::Directive;
use rustledger_loader::{
    ErrorSeverity, LedgerError, LoadOptions, Options as LoaderOptions, Plugin, SourceMap,
    SourceText,
};
use rustledger_parser::{ParseError, ParseResult, Span, Spanned};
use rustledger_plugin::NativePluginRegistry;
use rustledger_validate::{Severity, ValidationError, ValidationOptions, ValidationSession};

use super::utils::{LineIndex, PositionEncoding};
use crate::ledger_state::LedgerState;

/// Build `ValidationOptions` from the loaded ledger's merged loader options.
///
/// The option-derived settings — `name_*` account types **and** the tolerance
/// options (`inferred_tolerance_default`, `inferred_tolerance_multiplier`,
/// `infer_tolerance_from_cost`) — come from the loader's single source of truth,
/// [`rustledger_loader::validation_options_from_options`], so LSP diagnostics
/// stay in lockstep with `rledger check`. Issue #1648 was exactly the drift from
/// a hand-maintained copy that dropped the tolerance options.
///
/// A relative `document` path resolves against its own directive's file, as
/// in the loader (never against an `option "documents"` root, #2650).
///
/// `buffers` are the open buffers overlaid on the ledger, `(file_id, text)`:
/// a pad's entry order reads its directives' lines from their text, which
/// unsaved edits have moved off the loaded file's (#2901).
///
/// See issues #572 and #1648.
fn build_validation_options_from_loader<'a>(
    loader_options: &LoaderOptions,
    source_map: &SourceMap,
    buffers: impl IntoIterator<Item = (u16, &'a str)>,
) -> ValidationOptions {
    // `option "documents"` roots feed only E8001's hint (#2650), resolved
    // against the main file as the loader resolves them.
    let base_dir = source_map.files().first().map_or_else(
        || std::path::Path::new("."),
        rustledger_loader::SourceFile::dir,
    );
    rustledger_loader::validation_options_from_options(loader_options)
        .with_source_lines(rustledger_loader::source_lines_overlaid(
            source_map, buffers,
        ))
        .with_document_source_dirs(rustledger_loader::document_source_dirs(source_map))
        .with_document_roots(rustledger_loader::resolve_document_dirs(
            &loader_options.documents,
            Some(base_dir),
        ))
}

/// Build `ValidationOptions` for single-file validation (no loaded ledger).
///
/// Replays the file's parsed `option` directives into a loader [`LoaderOptions`]
/// and runs them through the shared
/// [`rustledger_loader::validation_options_from_options`], so a standalone buffer
/// honors the same options as `check` — the `name_*` account-type overrides and
/// the tolerance options (`inferred_tolerance_default`, …) alike — instead of a
/// hand-maintained subset (issue #1648).
///
/// Relative `document` paths resolve against `base_dir`, the buffer's own
/// directory, as the loader resolves them against their file (#2650); when
/// `None` (a buffer without an on-disk path), they cannot be resolved and
/// are reported missing; the process CWD is never used.
///
/// `plugins` are the buffer's `plugin` declarations: a built-in one
/// (`beancount.ops.balance`, ...) says what the built-in checks do, as for
/// `check` (#3239).
///
/// See issues #572 and #1648.
fn build_validation_options_from_file(
    file_options: &[(String, String, Span)],
    plugins: &[(String, Option<String>, Span)],
    base_dir: Option<&std::path::Path>,
) -> ValidationOptions {
    // Replay the file's parsed `option` directives into a loader `Options` (the
    // same type the multi-file path uses), then run them through the shared
    // converter — so a standalone buffer honors the same options as `check`,
    // including `inferred_tolerance_default` and the `name_*` account-type
    // overrides, instead of a hand-maintained subset (issue #1648).
    let options = loader_options_from_buffer(file_options, plugins);

    let vo = rustledger_loader::validation_options_from_options(&options).with_document_roots(
        rustledger_loader::resolve_document_dirs(&options.documents, base_dir),
    );
    match base_dir {
        Some(dir) => vo.with_document_base(dir),
        None => vo,
    }
}

/// A standalone buffer's loader options: its `option` directives replayed
/// through [`LoaderOptions::set`], and its `plugin` declarations recorded
/// ([`LoaderOptions::declare_plugins`]; one buffer, so in the order a load
/// runs them). Both the buffer's validation and its plugin pass read these.
fn loader_options_from_buffer(
    file_options: &[(String, String, Span)],
    plugins: &[(String, Option<String>, Span)],
) -> LoaderOptions {
    let mut options = LoaderOptions::new();
    for (key, value, _span) in file_options {
        options.set(key, value);
    }
    options.declare_plugins(
        plugins
            .iter()
            .map(|(name, config, _)| (name.as_str(), config.as_deref())),
    );
    options
}

/// Convert parse errors to LSP diagnostics.
pub fn parse_errors_to_diagnostics(
    result: &ParseResult,
    source: &str,
    encoding: PositionEncoding,
) -> Vec<Diagnostic> {
    let line_index = LineIndex::new(source, encoding);
    result
        .errors
        .iter()
        .map(|e| parse_error_to_diagnostic(e, &line_index))
        .collect()
}

/// Convert a single parse error to an LSP diagnostic.
pub fn parse_error_to_diagnostic(error: &ParseError, line_index: &LineIndex) -> Diagnostic {
    let (start_line, start_col) = line_index.offset_to_position(error.span.start());
    let (end_line, end_col) = line_index.offset_to_position(error.span.end());

    Diagnostic {
        range: Range {
            start: Position::new(start_line, start_col),
            end: Position::new(end_line, end_col),
        },
        severity: Some(DiagnosticSeverity::ERROR),
        code: Some(lsp_types::NumberOrString::String(format!(
            "P{:04}",
            error.kind_code()
        ))),
        source: Some("rustledger".to_string()),
        message: error.message(),
        related_information: None,
        tags: None,
        code_description: None,
        data: None,
    }
}

/// Plugin context for running plugins during LSP validation.
///
/// Contains the data needed by [`rustledger_loader::run_plugins`] to execute
/// plugins on directives. Built from either a loaded `Ledger` (multi-file)
/// or from parsed file data (single-file).
pub struct PluginContext<'a> {
    /// Plugin declarations from the file.
    pub plugins: &'a [Plugin],
    /// Parsed file options (operating currencies, documents, etc.).
    pub file_options: &'a LoaderOptions,
    /// Source map for location tracking.
    pub source_map: &'a SourceMap,
}

/// Convert a `ParseResult`'s plugin declarations into loader `Plugin` structs,
/// tagged with `file_id`. The `python:` prefix forces the Python runtime.
fn parse_result_to_plugins(
    plugins: &[(String, Option<String>, Span)],
    file_id: usize,
) -> Vec<Plugin> {
    plugins
        .iter()
        .map(|(name, config, span)| {
            let (actual_name, force_python) = name
                .strip_prefix("python:")
                .map_or((name.clone(), false), |stripped| {
                    (stripped.to_string(), true)
                });
            Plugin {
                name: actual_name,
                config: config.clone(),
                span: *span,
                file_id,
                force_python,
            }
        })
        .collect()
}

/// LSP severity for a loader diagnostic (an option diagnostic, a plugin
/// error or a load error), from the one rule every surface shares.
///
/// `rledger check` and the LSP each had their own idea of which `E70xx` codes
/// were fatal, and they disagreed (#2291). The rule lives on `OptionWarning`
/// and reaches here through the loader's `option_warnings_to_errors`; a
/// plugin error's is the plugin's own. This only translates it into the
/// LSP's vocabulary.
fn ledger_error_severity(error: &LedgerError) -> DiagnosticSeverity {
    match error.severity {
        ErrorSeverity::Error => DiagnosticSeverity::ERROR,
        ErrorSeverity::Warning => DiagnosticSeverity::WARNING,
    }
}

/// The source-map file id of the file a loader diagnostic is located in, or
/// `None` for one with no location (or a location the map does not name,
/// such as a plugin's placeholder `<auto_accounts>`).
///
/// The location is the loader's, the one `rledger check` prints: an
/// option's (`OptionWarning::site`, through `option_warnings_to_errors`), a
/// plugin error's (`plugin_error_to_ledger_error`, #2957), or a load error's
/// `include` line (`process`, located by `SourceMap::locate`, #2959). So a
/// diagnostic in an included file is published on that file, not the main
/// one.
fn ledger_error_file_id(error: &LedgerError, source_map: &SourceMap) -> Option<u16> {
    let location = error.location.as_ref()?;
    let file = source_map.get_by_path(&location.file)?;
    u16::try_from(file.id).ok()
}

/// The byte length of the directive on a line: up to a `;` comment outside
/// a string, without trailing whitespace.
fn directive_line_extent(text: &str) -> usize {
    let mut in_string = false;
    let mut escaped = false;
    let mut end = text.len();
    for (i, c) in text.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if in_string => escaped = true,
            '"' => in_string = !in_string,
            ';' if !in_string => {
                end = i;
                break;
            }
            _ => {}
        }
    }
    text[..end].trim_end().len()
}

/// A loader diagnostic located by file and line (an option diagnostic from
/// `option_warnings_to_errors`, a plugin error, or a load error) as an LSP
/// diagnostic, at the severity [`ledger_error_severity`] gives it.
///
/// With `source`, the text of the file the diagnostic's location is in, the
/// range covers the directive on its line (the `option` #2925, the entry a
/// plugin named #2957, the `include` #2959), without a trailing `; comment`,
/// as `rledger check` reports its file and line. Without one, or with no
/// location, it is the top of the file, where these were all published
/// before they had a location.
///
/// Known limitation: the line comes from the loaded ledger, and `source` is
/// the live buffer. An unsaved edit that adds or removes lines above the
/// directive moves the range off it until the ledger reloads, as it does for
/// every other diagnostic the loaded ledger locates.
fn ledger_error_to_diagnostic(
    error: &LedgerError,
    source: Option<&str>,
    encoding: PositionEncoding,
) -> Diagnostic {
    let range = error
        .location
        .as_ref()
        .zip(source)
        .and_then(|(location, source)| {
            let index = LineIndex::new(source, encoding);
            let line = u32::try_from(location.line.checked_sub(1)?).ok()?;
            let start = index.line_start_byte(line)?;
            let text = index.line_text(line)?;
            let (sl, sc) = index.offset_to_position(start);
            let (el, ec) = index.offset_to_position(start + directive_line_extent(text));
            Some(Range {
                start: Position::new(sl, sc),
                end: Position::new(el, ec),
            })
        })
        .unwrap_or_default();
    Diagnostic {
        range,
        // Not always an error: `rledger check` calls E7003 and E7009
        // warnings, and publishing them as errors put a red squiggle on a
        // file the CLI exits 0 on (#2291).
        severity: Some(ledger_error_severity(error)),
        code: Some(lsp_types::NumberOrString::String(error.code.clone())),
        source: Some("rustledger".to_string()),
        message: error.message.clone(),
        related_information: None,
        tags: None,
        code_description: None,
        data: None,
    }
}

/// The loader diagnostics among `errors` that belong in the ledger file
/// `here`, whose text is `source`: those located in it
/// ([`ledger_error_file_id`]) on their lines, plus, in the main file (id 0),
/// those with no location at its top. Each error belongs in exactly one
/// file, so publishing every file with this publishes each error once.
fn ledger_errors_in_file<'e>(
    errors: impl IntoIterator<Item = &'e LedgerError>,
    source_map: &SourceMap,
    here: u16,
    source: &str,
    encoding: PositionEncoding,
) -> Vec<Diagnostic> {
    errors
        .into_iter()
        .filter_map(|error| {
            let file_id = ledger_error_file_id(error, source_map);
            (file_id.unwrap_or(0) == here).then(|| {
                ledger_error_to_diagnostic(error, file_id.is_some().then_some(source), encoding)
            })
        })
        .collect()
}

/// Run validation on parsed directives and convert errors to LSP diagnostics.
///
/// The `rledger check` pipeline is:
/// sort → synth-plugins → Early validation → book → regular-plugins → Late validation → finalize.
///
/// This function runs the same phases in the same order, `sort → synth →
/// Early → book → regular → Late`, on the entry set `check` gives each:
/// synth plugins and Early validation see every transaction as written,
/// regular plugins and Late only those booking accepted (#2510, #2626). It
/// is not `rustledger_loader::process` itself, which is the canonical
/// behavior.
///
/// The input is raw directives for every file: open buffers from their fresh
/// parse, every other file from [`LedgerState::raw_directives`], the
/// loader's output before sorting, booking or plugins. Feeding the other
/// files from the processed ledger instead ran their plugins a second time
/// (an inserting plugin's entries appeared twice) and booked their
/// transactions twice (#2654). `finalize` does not run here, as the next
/// paragraph explains.
///
/// Reviewed 2026-07 (duplication sweep, "finalize consumers" family):
/// keeping this separate pipeline is deliberate — the overlay model swaps
/// per-buffer directive sets that `process()` (which starts from a raw
/// `LoadResult`) cannot ingest, and `finalize`'s only current step that
/// touches directive VALUES (`normalize_prices`, `@@`→`@`) runs AFTER
/// Late validation in the loader too, so its absence here does not
/// change diagnostics. If `finalize` ever gains a step that feeds
/// validation, this function must mirror it — grep for this comment.
///
/// Running plugins after booking (rather than before) keeps
/// plugin-transformed directives (e.g., `effective_date` splitting
/// transactions across dates) visible to Late validation (#793).
///
/// # Arguments
/// * `directives` - Owned directive list to validate. The caller is
///   responsible for constructing it (e.g., cloning from `LedgerState`
///   directives, or moving from an overlay produced by the
///   crate-internal `build_live_directive_overlay` helper). Taking
///   ownership here lets callers that already produced an owned Vec
///   (the overlay path) avoid a second clone on every diagnostics run.
/// * `source` - Source text of the current file
/// * `validation_options` - Validation options (including custom account type names)
/// * `current_file_id` - Optional: File ID of the current file (to filter errors)
/// * `plugin_ctx` - Optional plugin context for running plugins before validation
///
/// When `current_file_id` is set, errors are filtered to those whose
/// `file_id` matches (or is `None`, for global errors like duplicate
/// account opens across files).
pub fn validation_errors_to_diagnostics(
    booked_directives: Vec<Spanned<Directive>>,
    source: &str,
    validation_options: ValidationOptions,
    current_file_id: Option<u16>,
    plugin_ctx: Option<&PluginContext<'_>>,
    encoding: PositionEncoding,
) -> Vec<Diagnostic> {
    // Run the file-independent booking + validation ONCE, then map the result
    // to this one file. `validation_errors_to_diagnostics` is the single-file
    // entry point; the multi-file path ([`ledger_diagnostics_multi`]) shares
    // one `run_ledger_validation` across every file instead of re-running it
    // per file (#1799).
    let validation = run_ledger_validation(booked_directives, validation_options, plugin_ctx);
    map_validation_to_diagnostics(&validation, source, current_file_id, plugin_ctx, encoding)
}

/// The file-INDEPENDENT, expensive half of LSP validation, computed once per
/// ledger snapshot: sort into booking order, the synth plugin pass, Early
/// validation, booking + interpolation of every transaction, then the
/// regular plugin pass and Late validation without the transactions booking
/// refused. The resulting errors span every file (each tagged with its
/// `file_id`); per-file diagnostics are derived from this by
/// [`map_validation_to_diagnostics`].
///
/// Splitting this out is the fix for #1799: the cross-file diagnostics path
/// used to call [`all_diagnostics`] once per ledger file, each re-running this
/// whole-ledger book+validate just to keep one file's errors — O(files) full
/// validations per keystroke, which starved the single-threaded LSP main loop
/// and made completions time out on large multi-file ledgers.
pub(crate) struct LedgerValidation {
    /// Validation errors across ALL files (unfiltered; each carries `file_id`).
    errors: Vec<ValidationError>,
    /// Booking failures across ALL files, labeled and worded as
    /// `rledger check` words them (#2510).
    booking_errors: Vec<BookingDiagnostic>,
    /// Loader plugin errors across ALL files, each with the file id of its
    /// location ([`ledger_error_file_id`]): the file and line `rledger check`
    /// reports it at (#2957). One with no location, or a placeholder one,
    /// has `None` and is shown in the main file.
    plugin_errors: Vec<(Option<u16>, LedgerError)>,
}

/// A booking failure, ready to show.
///
/// Not a [`ValidationError`]: that type's code is an [`ErrorCode`], and a
/// failure no validation code describes is labeled `BOOK`. `rledger check`
/// labels every failure with the same code (#2510, #2631).
///
/// [`ErrorCode`]: rustledger_validate::ErrorCode
struct BookingDiagnostic {
    /// [`ErrorCode::booking_failure_code_str`]: a validation code or `BOOK`.
    ///
    /// [`ErrorCode::booking_failure_code_str`]: rustledger_validate::ErrorCode::booking_failure_code_str
    code: &'static str,
    /// [`BookingError::diagnostic_message`], the words `check` uses.
    ///
    /// [`BookingError::diagnostic_message`]: rustledger_booking::BookingError::diagnostic_message
    message: String,
    /// The posting the failure names, else the transaction.
    span: Span,
    file_id: u16,
}

// Per-thread count of `run_ledger_validation` invocations, for the #1799
// regression test that asserts ONE whole-ledger validation regardless of file
// count. Thread-local (not a global atomic) so parallel tests don't pollute
// each other's count — `run_ledger_validation` runs synchronously on the
// caller's thread.
#[cfg(test)]
thread_local! {
    pub(crate) static LEDGER_VALIDATION_RUNS: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

/// Sort into the order `rledger check` books in: the loader's own key,
/// shared so the two cannot drift (#2655). Its file and position tiebreak
/// matters here: the overlay appends open buffers last, so sorting on date
/// and type alone booked a same-date buy in an included file before a sale
/// in the main file that `check` books first.
fn sort_into_booking_order(directives: &mut [Spanned<Directive>]) {
    directives.sort_by_cached_key(rustledger_loader::canonical_sort_key);
}

// Per-thread copy of the directives the last `run_ledger_validation` handed
// Late validation (after both plugin passes), for the #2654 regression test
// that counts a plugin-inserted entry. Thread-local for the same reason as
// `LEDGER_VALIDATION_RUNS`.
#[cfg(test)]
thread_local! {
    pub(crate) static LAST_LATE_DIRECTIVES: std::cell::RefCell<Vec<Spanned<Directive>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn run_ledger_validation(
    mut booked_directives: Vec<Spanned<Directive>>,
    validation_options: ValidationOptions,
    plugin_ctx: Option<&PluginContext<'_>>,
) -> LedgerValidation {
    #[cfg(test)]
    LEDGER_VALIDATION_RUNS.with(|c| c.set(c.get() + 1));

    sort_into_booking_order(&mut booked_directives);

    // The phases run in `rledger check`'s order, on the entry set `check`
    // gives each one: synth plugins and Early validation before booking, on
    // every transaction as written; regular plugins and Late validation after
    // it, without the transactions booking refused. `check` sets a refused
    // transaction aside before its regular plugins run, so the LSP running
    // them over one gave plugin diagnostics `check` never does (#2626), and
    // Early validation after booking missed an E1001 for a posting booking
    // interpolates to zero and prunes.
    let load_options = lsp_load_options();
    let mut plugin_errors = Vec::new();
    // Synth pass first (document discovery). `auto_accounts` runs in the
    // regular pass, where it is declared; Early reads its opens from the
    // loader's provisional view below, as `rledger check` does.
    let mut plugins_ok = match plugin_ctx {
        Some(ctx) => run_plugin_pass(
            &mut booked_directives,
            ctx,
            &load_options,
            &mut plugin_errors,
            rustledger_loader::PluginPass::PreBookingSynth,
        ),
        None => true,
    };
    // What the synth pass inserted (opens, documents) back in booking order.
    sort_into_booking_order(&mut booked_directives);

    // Early validation (account lifecycle, structure) on the directives as
    // written. See `rustledger_validate::Phase` for the architecture
    // rationale.
    let today = jiff::ZonedDateTime::now().date();
    let session = ValidationSession::new(validation_options.clone());
    let early_view = plugin_ctx.and_then(|ctx| {
        rustledger_loader::early_validation_view(
            &booked_directives,
            ctx.plugins,
            ctx.file_options,
            &load_options,
            ctx.source_map,
        )
    });
    let (mut session, mut errors) =
        session.run_early_spanned(early_view.as_deref().unwrap_or(&booked_directives), today);

    // Run booking/interpolation on transactions before validation.
    // This fills in missing amounts (auto-balancing) so validation sees the complete picture.
    //
    // The engine is built from the validator's own options. First the
    // tolerance knobs: since #2034 interpolation quantizes a solved amount against the transaction's balance tolerance, so an
    // engine left on beancount's defaults would round a ledger that sets
    // `tolerance_multiplier` / `infer_tolerance_from_cost` /
    // `inferred_tolerance_default` differently from `rledger check` — the
    // same class of drift `build_validation_options_from_*` exists to stop.
    // These are the very options the validator below is handed, so booking
    // and validation cannot disagree about the tolerance either.
    //
    // And the default booking method, the file's `option "booking_method"`,
    // which `build_validation_options_from_*` already resolved for the
    // validator, so the editor books as `rledger check` does.
    // A hardcoded STRICT booked a global-NONE ledger's sale at a new cost as a
    // failed reduction, a diagnostic `check` does not give (#2386).
    let mut booking_engine = BookingEngine::with_method(validation_options.default_booking_method)
        .with_tolerance_policy(rustledger_booking::TolerancePolicy {
            multiplier: validation_options.tolerance_multiplier,
            infer_from_cost: validation_options.infer_tolerance_from_cost,
            defaults: validation_options.inferred_tolerance_default.clone(),
        })
        // And the experimental `use_total_cost_lot_matching` (beancount#1055),
        // which `validation_options_from_options` carries for exactly this: a
        // total-only sale books here as `rledger check` books it.
        .with_total_cost_lot_matching(validation_options.total_cost_lot_matching)
        // Mark the postings booking interpolates for the regular plugins, as
        // the loader does (#2653), when they will run; their pass removes
        // the marks before Late validation.
        .with_interpolated_marks(plugin_ctx.is_some() && plugins_ok);
    booking_engine.register_account_methods(booked_directives.iter().map(|s| &s.value));
    // Booking failures, surfaced as diagnostics below.
    //
    // `rledger check` reports these itself (`run_booking` pushes the error
    // and drops the transaction before Late validation). The LSP used to drop
    // the error on the floor and let validation re-derive something from the
    // un-interpolated transaction, which produced a DIFFERENT and misleading
    // message for the same file — "does not balance: residual 1e29 USD" where
    // `check` said the posting amount could not be computed (#1863). The
    // balance validator now declines to judge a transaction with unfilled
    // postings, so without this the transaction would go silent instead.
    //
    // Code, message and position come from the same helpers the loader's
    // booking pass uses, so a failure reads the same here as in `check`
    // (#2510). Each entry keeps the bare failure text beside it for the
    // de-duplication against validator restatements below.
    let mut booking_errors: Vec<(BookingDiagnostic, String)> = Vec::new();
    // Which directives are transactions booking refused, by index, so the
    // regular plugins and Late validation can leave them out below.
    let mut failed = vec![false; booked_directives.len()];
    for (index, spanned) in booked_directives.iter_mut().enumerate() {
        let (span, file_id) = (spanned.span, spanned.file_id);
        let Directive::Transaction(txn) = &mut spanned.value else {
            continue;
        };
        let outcome = booking_engine.book_and_interpolate(txn).and_then(|result| {
            booking_engine.apply(&result.transaction)?;
            Ok(result)
        });
        match outcome {
            Ok(result) => *txn = result.transaction,
            // Leave the transaction as written; it is set aside below.
            Err(e) => {
                failed[index] = true;
                // Early validation, which always runs here, reported this
                // refusal as E3002 on the posting beancount names; one
                // diagnostic for one cause, as `check` gives (#2998). Not
                // looked up, as the loader does (`restated_e3002`): the
                // validator reports that E3002 whenever this holds, pinned
                // by rustledger-validate's
                // `e3002_agrees_with_ambiguous_elision_wherever_booking_defers_to_it`.
                if e.restates_ambiguous_elision(txn) {
                    continue;
                }
                booking_errors.push((
                    BookingDiagnostic {
                        code: rustledger_validate::ErrorCode::booking_failure_code_str(&e),
                        message: e.diagnostic_message(txn),
                        span: e.posting_span(txn).unwrap_or(span),
                        file_id,
                    },
                    e.to_string(),
                ));
            }
        }
    }

    // Regular plugins and Late validation (currency constraints, balance
    // residuals, inventories, balance assertions) skip the transactions
    // booking refused, as `rledger check` does: it drops a failed
    // transaction before its regular plugins and Late. Validating one here judged amounts booking never
    // resolved: a bare-price posting whose price could not be computed drew
    // three E3001 "does not balance" diagnostics beside its `BOOK` (#2510),
    // and its units still moved the balance an assertion checks.
    //
    // The session reports the account errors early held for each refused
    // transaction, which late never sees, and only for those: a
    // transaction a regular plugin deleted or replaced is not reported
    // (#2686).
    if failed.contains(&true) {
        for (refused, _) in booked_directives
            .iter()
            .zip(&failed)
            .filter(|(_, failed)| **failed)
        {
            session.note_refused_by_booking(refused);
        }
        let mut index = 0;
        booked_directives.retain(|_| {
            index += 1;
            !failed[index - 1]
        });
    }
    // Regular plugins (effective_date, etc.) transform directives before
    // Late validation, as in `check`.
    if let Some(ctx) = plugin_ctx
        && plugins_ok
    {
        plugins_ok = run_plugin_pass(
            &mut booked_directives,
            ctx,
            &load_options,
            &mut plugin_errors,
            rustledger_loader::PluginPass::PostBooking,
        );
    }
    // Each plugin error with the file its location names, so it is published
    // where `check` reports it (#2957).
    //
    // Its line is the one the loader's `build_wrappers` gave the plugin, from
    // `ctx.source_map`. In a loaded ledger that is the ledger's map, the text
    // of each file as last loaded from disk, not the live buffer, so in a
    // buffer with unsaved edits that add or remove lines the line drifts off
    // its entry until the ledger next reloads. Load errors' `include` lines
    // (`LedgerState::load_errors`) come from the same loaded text and drift
    // the same way (see `ledger_error_to_diagnostic`).
    let plugin_errors_out = match plugin_ctx {
        Some(ctx) if plugins_ok => plugin_errors
            .into_iter()
            .map(|err| (ledger_error_file_id(&err, ctx.source_map), err))
            .collect(),
        _ => Vec::new(),
    };
    #[cfg(test)]
    LAST_LATE_DIRECTIVES.with(|c| c.borrow_mut().clone_from(&booked_directives));
    let (session, late_errs) = session.run_late_spanned(&booked_directives, today);
    errors.extend(late_errs);
    errors.extend(session.finalize());
    // Advisory-only diagnostics (E1004, closing an account with a balance)
    // are not shown, as `rledger check` and bean-check do not report them;
    // `rledger lint closed-nonempty` does (#2937).
    errors.retain(|e| !e.code.is_advisory_only());
    // A validator could re-derive a booking failure word for word (an
    // inventory overflow is reported both by `apply` here and by
    // `update_inventories`); with failed transactions out of Late that no
    // longer happens, but keep one if it ever does.
    //
    // Matching on the rendered message is deliberate: it is the only signal
    // precise enough to tell a restatement from a genuinely different finding
    // (the two carry different spans, and several postings of one transaction
    // legitimately share a code and date). If the wordings ever diverge the
    // duplicate simply reappears — noise, never a lost diagnostic.
    let seen: std::collections::HashSet<(&'static str, &str)> = errors
        .iter()
        .map(|e| (e.code.code(), e.message.as_str()))
        .collect();
    let booking_errors = booking_errors
        .into_iter()
        .filter(|(d, bare)| !seen.contains(&(d.code, bare.as_str())))
        .map(|(d, _)| d)
        .collect();

    LedgerValidation {
        errors,
        booking_errors,
        plugin_errors: plugin_errors_out,
    }
}

/// Run one plugin pass over `directives`; `false` (after logging) when the
/// pass failed outright, in which case its errors are not shown.
fn run_plugin_pass(
    directives: &mut Vec<Spanned<Directive>>,
    ctx: &PluginContext<'_>,
    load_options: &LoadOptions,
    plugin_errors: &mut Vec<rustledger_loader::LedgerError>,
    pass: rustledger_loader::PluginPass,
) -> bool {
    match rustledger_loader::run_plugins(
        directives,
        ctx.plugins,
        ctx.file_options,
        load_options,
        ctx.source_map,
        plugin_errors,
        pass,
    ) {
        Ok(()) => true,
        Err(e) => {
            tracing::warn!("Plugin execution failed in LSP: {e}");
            false
        }
    }
}

/// The loader options every LSP plugin and load path uses.
///
/// `native_plugins_only` is what makes E8006 ("skipped in LSP") true. Without
/// it, whether the LSP ran WASM and Python plugins depended on Cargo feature
/// unification: built alone it could not, built with the CLI (a plain
/// workspace `cargo build`, or the flake's package) it ran them on every
/// reload, with no way to give them a time budget (#2486).
pub(crate) fn lsp_load_options() -> LoadOptions {
    LoadOptions {
        native_plugins_only: true,
        ..LoadOptions::default()
    }
}

/// Map a shared [`LedgerValidation`] to the diagnostics for ONE file: the
/// validation errors whose `file_id` matches (plus global `None`-file errors),
/// mapped to positions in this file's `source`, plus this file's non-native
/// plugin info notes and the loader plugin errors located in it (those with
/// no location in the main file).
pub(crate) fn map_validation_to_diagnostics(
    validation: &LedgerValidation,
    source: &str,
    current_file_id: Option<u16>,
    plugin_ctx: Option<&PluginContext<'_>>,
    encoding: PositionEncoding,
) -> Vec<Diagnostic> {
    let line_index = LineIndex::new(source, encoding);
    let mut extra_diagnostics = Vec::new();

    if let Some(ctx) = plugin_ctx {
        // Emit info diagnostics for non-native plugins. The LSP loads with
        // `native_plugins_only` (see `lsp_load_options`), so Python/WASM
        // plugins are never run here, whatever runtimes this binary was
        // compiled with. Warn users so they understand why the LSP may
        // disagree with `rledger check`.
        let registry = NativePluginRegistry::global();
        for plugin in ctx.plugins {
            // Only show the diagnostic for plugins declared in the current file.
            if let Some(fid) = current_file_id
                && plugin.file_id != fid as usize
            {
                continue;
            }
            // Only a real WASM or Python reference is "skipped". `python:`
            // names are forced onto the Python runtime even when the short
            // name is native. A name that is neither native nor WASM/Python
            // shaped (a typo of a native plugin) gets no E8006: the loader
            // reports it as E8001 "Plugin not found" instead (#2486).
            // A plugin's pass is not known here, so it is native if it is
            // native in either; same lookup as resolution. `auto` is native
            // when each of its parts is, each in its own pass.
            let is_native =
                rustledger_plugin::plugin_parts(&plugin.name, plugin.force_python).all(|name| {
                    [
                        rustledger_plugin::PluginPass::Synth,
                        rustledger_plugin::PluginPass::Regular,
                    ]
                    .into_iter()
                    .any(|pass| {
                        rustledger_plugin::find_native_plugin(
                            name,
                            plugin.force_python,
                            pass,
                            registry,
                        )
                        .is_some()
                    })
                });
            // Beancount's built-ins (`beancount.ops.pad`, ...) are rledger's own
            // checks, which the LSP runs as `check` does (#3239).
            let builtin = !plugin.force_python
                && rustledger_core::BuiltinPlugin::from_module(&plugin.name).is_some();
            if is_native || builtin {
                continue;
            }
            let kind = match rustledger_plugin::classify_external_plugin(
                &plugin.name,
                plugin.force_python,
            ) {
                rustledger_plugin::ExternalPluginKind::Wasm => "WASM",
                rustledger_plugin::ExternalPluginKind::Python => "Python",
                rustledger_plugin::ExternalPluginKind::Unknown => continue,
            };
            let (start_line, start_col) = line_index.offset_to_position(plugin.span.start());
            let (end_line, end_col) = line_index.offset_to_position(plugin.span.end());
            extra_diagnostics.push(Diagnostic {
                range: Range {
                    start: Position::new(start_line, start_col),
                    end: Position::new(end_line, end_col),
                },
                severity: Some(DiagnosticSeverity::INFORMATION),
                code: Some(lsp_types::NumberOrString::String("E8006".to_string())),
                source: Some("rustledger".to_string()),
                message: format!(
                    "Plugin \"{}{}\" is a {kind} plugin — skipped in LSP, validation may differ from `rledger check`",
                    // As written: `python:auto_accounts`, not the bare native
                    // name, which would read as the native plugin skipped.
                    if plugin.force_python { "python:" } else { "" },
                    plugin.name
                ),
                related_information: None,
                tags: None,
                code_description: None,
                data: None,
            });
        }

        // Plugin errors, each on the file and line `rledger check` reports
        // it at (#2957); one with no location (or a placeholder one) at the
        // top of the main file. Each lands in exactly one file, so none is
        // published twice across documents. Without a `current_file_id` (a
        // buffer validated alone) every error is this buffer's.
        for (file_id, error) in &validation.plugin_errors {
            if current_file_id.is_none_or(|here| file_id.unwrap_or(0) == here) {
                let located = file_id.is_some().then_some(source);
                extra_diagnostics.push(ledger_error_to_diagnostic(error, located, encoding));
            }
        }
    }

    // Filter errors to only those in the current file (if file_id filtering is enabled).
    // Also include errors with file_id == None, as these are global errors (e.g., duplicate
    // account opens across files) that should be shown to the user.
    let mut result: Vec<Diagnostic> = extra_diagnostics;
    result.extend(
        validation
            .errors
            .iter()
            .filter(|e| {
                current_file_id.is_none_or(|fid| e.file_id == Some(fid) || e.file_id.is_none())
            })
            .map(|e| validation_error_to_diagnostic(e, source, &line_index)),
    );
    result.extend(
        validation
            .booking_errors
            .iter()
            .filter(|e| current_file_id.is_none_or(|fid| e.file_id == fid))
            .map(|e| {
                let (start, end) = span_to_range(e.span, source, &line_index);
                Diagnostic {
                    range: Range { start, end },
                    severity: Some(DiagnosticSeverity::ERROR),
                    code: Some(lsp_types::NumberOrString::String(e.code.to_string())),
                    source: Some("rustledger".to_string()),
                    message: e.message.clone(),
                    related_information: None,
                    tags: None,
                    code_description: None,
                    data: None,
                }
            }),
    );
    result
}

/// The LSP range of a source span, trimmed of trailing whitespace.
///
/// A directive's span runs up to the start of the *next* directive, so it
/// swallows any trailing blank lines and would draw the squiggle across
/// unrelated lines (e.g. an unbalanced-transaction diagnostic bleeding into
/// the following directive). Trimming ends the range at the directive's last
/// non-blank character.
fn span_to_range(span: Span, source: &str, line_index: &LineIndex) -> (Position, Position) {
    let (sl, sc) = line_index.offset_to_position(span.start());
    let clamped_end = span.end().min(source.len());
    let end = source
        .get(span.start()..clamped_end)
        .map_or(clamped_end, |s| span.start() + s.trim_end().len());
    let (el, ec) = line_index.offset_to_position(end);
    (Position::new(sl, sc), Position::new(el, ec))
}

/// Convert a single validation error to an LSP diagnostic.
///
/// `pub(crate)`: an LSP-internal helper, not part of the crate's public API,
/// so its signature (which takes `source` to trim over-long directive spans)
/// can evolve without a breaking change.
pub(crate) fn validation_error_to_diagnostic(
    error: &ValidationError,
    source: &str,
    line_index: &LineIndex,
) -> Diagnostic {
    // Get position from span if available, otherwise use start of file
    let ((start, end), has_location) = error.span.map_or_else(
        // No span available - put at start of file and note in message
        || ((Position::new(0, 0), Position::new(0, 0)), false),
        |span| (span_to_range(span, source, line_index), true),
    );

    // Map severity to LSP severity
    let severity = match error.code.severity() {
        Severity::Error => DiagnosticSeverity::ERROR,
        Severity::Warning => DiagnosticSeverity::WARNING,
        Severity::Info => DiagnosticSeverity::INFORMATION,
    };

    // Build message with context if available
    let mut message = if let Some(ctx) = &error.context {
        format!("{} ({})\n  context: {}", error.message, error.date, ctx)
    } else {
        format!("{} ({})", error.message, error.date)
    };

    // A suggested fix (e.g. E8001's documents-folder hint, #2650).
    if let Some(hint) = &error.hint {
        message.push_str("\n  hint: ");
        message.push_str(hint);
    }

    // Add note if location is unknown
    if !has_location {
        message.push_str("\n  (source location unknown)");
    }

    Diagnostic {
        range: Range { start, end },
        severity: Some(severity),
        code: Some(lsp_types::NumberOrString::String(
            error.code.code().to_string(),
        )),
        source: Some("rustledger".to_string()),
        message,
        related_information: None,
        tags: None,
        code_description: None,
        data: None,
    }
}

/// Maximum file size (in bytes) for which validation will be run.
/// For larger files, only parse errors are reported to keep the LSP responsive.
/// 500KB is a generous limit - most beancount files are much smaller.
const MAX_VALIDATION_FILE_SIZE: usize = 500 * 1024;

/// Returns true iff [`all_diagnostics`] will actually invoke the
/// validator (rather than emit only parse-error diagnostics or nothing).
///
/// Called by [`all_diagnostics`] to gate the validator AND by
/// [`super::code_lens::handle_code_lens`] to gate the verdict source
/// fed into the balance lens. Both call sites are structurally
/// locked-step: changes to the predicate flow into the validator
/// pipeline AND the lens's "cache trustable?" check together, with no
/// duplicated-condition drift.
///
/// `pub(crate)` because the two callers above are the only legitimate
/// consumers. External callers (FFI, hypothetical future crates) that
/// imported this predicate would tie themselves to an internal
/// contract whose semantics may shift as the validator's skip
/// conditions evolve.
///
/// The codeLens path needs this to distinguish "validator ran and
/// found no errors at this line" (render `✓`) from "validator declined
/// to run" (render neutrally, never `✓`). Without it a balance lens
/// would silently mislabel an unvalidated assertion as passing — the
/// inverse of the dead-link UX that #1264 closed.
///
/// Only the size cap stops it. A parse error does not: the entries that did
/// parse are validated, as `rledger check` (the validating loader's
/// `process`) and bean-check validate them (#2949). This used to decline on
/// any parse error, so one syntax error hid every other finding.
#[must_use]
pub(crate) fn validation_would_run(source: &str) -> bool {
    source.len() <= MAX_VALIDATION_FILE_SIZE
}

/// Build the effective directive list for validation by overlaying one or
/// more fresh in-memory parses onto a potentially-stale ledger snapshot.
///
/// # Why this exists (issues #685 and #760)
///
/// The LSP's `LedgerState` is loaded from disk at startup and refreshed only
/// by file-watcher events, which fire on save. In-memory buffer edits do not
/// touch it. Without an overlay, `all_diagnostics` would validate the
/// current file against the stale on-disk directives and produce two bad
/// behaviors:
///
/// 1. A new error the user introduces in the buffer is not reported until
///    after the next save.
/// 2. After the user saves (at which point the file-watcher pushes the bad
///    content into `LedgerState`) and then fixes the error in the buffer,
///    the error is still reported against the now-stale `LedgerState` until
///    the user saves again.
///
/// #685 fixed the single-file case by overlaying just the file being
/// edited. #760 generalized the helper to accept overlays for multiple
/// files at once so that a multi-file ledger with several open buffers
/// gets a coherent view: the validator sees the in-memory buffer state
/// for every open file, plus the on-disk state for every file in the
/// ledger that is not currently open. That matters when a balance
/// assertion in file A depends on a transaction in file B and both have
/// unsaved changes.
///
/// For each `(file_id, fresh)` pair in `fresh_overlays`, stale directives
/// with that `file_id` are dropped from `full_directives` and replaced by
/// `fresh`, remapped to the same `file_id` so the per-file filter in
/// [`validation_errors_to_diagnostics`] still works.
///
/// Returns `None` when there is nothing to overlay (no ledger state, or
/// no fresh overlays). Callers should fall back to the original
/// `full_directives` in that case.
fn build_live_directive_overlay(
    fresh_overlays: &[(u16, &[Spanned<Directive>])],
    full_directives: Option<&[Spanned<Directive>]>,
) -> Option<Vec<Spanned<Directive>>> {
    let full = full_directives?;
    if fresh_overlays.is_empty() {
        return None;
    }

    // Collect the file_ids being replaced so the filter below is O(1) per
    // directive instead of O(n) over a slice scan. For typical small
    // overlay sets (1-5 open buffers) the HashSet overhead is negligible
    // but the code reads more clearly than a `contains` on a slice.
    let replaced: std::collections::HashSet<u16> =
        fresh_overlays.iter().map(|(fid, _)| *fid).collect();

    let mut merged: Vec<Spanned<Directive>> = full
        .iter()
        .filter(|d| !replaced.contains(&d.file_id))
        .cloned()
        .collect();

    for (fid, fresh) in fresh_overlays {
        for d in *fresh {
            // The per-file parse produces directives with file_id=0 by
            // default. Anything else would mean a caller pre-tagged them,
            // which would silently get overwritten here and likely indicate
            // a bug upstream. Assert in debug builds so we catch it early.
            debug_assert!(
                d.file_id == 0 || d.file_id == *fid,
                "fresh directive for file_id={fid} was pre-tagged with \
                 unexpected file_id={} (caller bug?)",
                d.file_id
            );
            let mut d = d.clone();
            d.file_id = *fid;
            // Its postings too, as the loader tags them: validation keys a
            // posting by `(posting.file_id, posting.span)`, so a posting left
            // at file 0 could stand for the main file's posting at the same
            // byte span and hide that one's E1001.
            if let Directive::Transaction(txn) = &mut d.value {
                for posting in &mut txn.postings {
                    posting.file_id = *fid;
                }
            }
            merged.push(d);
        }
    }

    Some(merged)
}

/// Resolve the `document` paths of a ledger's directives, its open buffers'
/// fresh parses among them, next to the files they are in, as the loader
/// resolves a file's as it reads it (`rustledger_loader::resolve_document_path`,
/// #3482): a buffer's entries then name the same file `rledger check` does,
/// for the validator and the plugins alike. The loaded files' paths are
/// already resolved and absolute, and stay as they are.
fn resolve_buffer_document_paths(directives: &mut [Spanned<Directive>], source_map: &SourceMap) {
    rustledger_loader::resolve_document_paths(
        directives,
        &rustledger_loader::DiskFileSystem,
        |fid| {
            source_map
                .get(usize::from(fid))
                .map(rustledger_loader::SourceFile::dir)
        },
    );
}

/// Get all diagnostics (parse errors + validation errors) for a parse result.
///
/// Validation is skipped for files larger than `MAX_VALIDATION_FILE_SIZE` to
/// avoid blocking the LSP main loop on very large files.
///
/// # Arguments
/// * `result` - Parse result for the current file
/// * `source` - Source text of the current file
/// * `ledger_state` - Optional: Full ledger state for multi-file validation
/// * `current_file_id` - Optional: File ID of the current file (to filter errors)
/// * `current_file_path` - Optional: Path to the current file. In single-file
///   mode (no `ledger_state`), this file's parent directory is used as the
///   base for resolving relative `option "documents"` paths. Pass `None` in
///   tests that don't touch `document` directives.
/// * `other_buffer_overlays` - Fresh parses for every **other** open buffer
///   that is part of the ledger, keyed by file_id. Pass `&[]` in single-file
///   mode or for tests that don't care about cross-buffer consistency.
///   See `build_live_directive_overlay` for why this exists (#760).
///
/// When `ledger_state` is provided, validation considers all files in the ledger,
/// providing accurate diagnostics for balance assertions that depend on transactions
/// in other files. Fresh overlays for the current file (from `result`) and for
/// every entry in `other_buffer_overlays` replace the on-disk snapshot of
/// those files in the validation input, so in-memory edits are seen before
/// the buffer is saved.
///
/// The ledger is used only for a buffer that is one of its files, that is,
/// with a `current_file_id`. A buffer outside it (a scratch file opened
/// while a ledger is loaded) is validated as a single-file ledger of its own
/// text alone, whatever else is open. Its `include`s are not followed, so it
/// agrees with `rledger check <that file>` only for a file that includes
/// nothing, since `check` loads what it includes.
/// `ledger_state` and `other_buffer_overlays` are ignored for it (#2955).
/// Validating the ledger for it instead mapped every other file's errors, by
/// their byte offsets, onto the scratch buffer's lines, and ran the scratch
/// buffer's `plugin` lines in place of the main file's.
pub fn all_diagnostics(
    result: &ParseResult,
    source: &str,
    ledger_state: Option<&LedgerState>,
    current_file_id: Option<u16>,
    current_file_path: Option<&std::path::Path>,
    other_buffer_overlays: &[(u16, &[Spanned<Directive>])],
    encoding: PositionEncoding,
) -> Vec<Diagnostic> {
    // A buffer outside the ledger validates alone (#2955, see above).
    let (ledger_state, other_buffer_overlays) = if current_file_id.is_some() {
        (ledger_state, other_buffer_overlays)
    } else {
        (None, &[][..])
    };
    let mut diagnostics = parse_errors_to_diagnostics(result, source, encoding);

    // [`validation_would_run`] is the single source of truth for whether
    // the validator runs (under the size cap; a parse error does not stop it,
    // #2949). It's
    // re-used by `handle_code_lens` to render the balance lens neutrally
    // when validation was skipped, instead of mistaking an empty
    // diagnostic vec for "validator approved." Calling it here keeps
    // the two sites structurally locked-step instead of relying on a
    // humans-must-remember comment.
    if validation_would_run(source) {
        // Get full directives from ledger state if available, then
        // apply a live overlay of every fresh in-memory parse we have.
        //
        // See `build_live_directive_overlay` for why the overlay is
        // necessary (#685 / #760: without it, diagnostics lag behind
        // in-memory buffer edits because the ledger state is only
        // refreshed on file-watcher save events).
        //
        // We build the overlay list inline from the current file's
        // fresh parse plus any other open buffers the caller handed
        // in. The current file is always first so that a caller
        // passing duplicate entries in `other_buffer_overlays`
        // (shouldn't happen, but is harmless) doesn't shadow it.
        // Raw, not processed: this function runs the plugins and booking
        // itself (#2654).
        let full_directives_raw = ledger_state.and_then(LedgerState::raw_directives);

        // The buffer's directives as the loader loads them: a directive
        // beancount's grammar discards is none of the ledger's
        // (`rustledger_parser::directives_beancount_drops`, the loader's
        // rule), so it books or opens nothing and nothing checks it, as in
        // `check`. Its parse error is still published.
        let dropped = rustledger_parser::directives_beancount_drops(source, result);
        let buffer_directives: std::borrow::Cow<'_, [Spanned<Directive>]> = if dropped.is_empty() {
            std::borrow::Cow::Borrowed(&result.directives)
        } else {
            std::borrow::Cow::Owned(
                result
                    .directives
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| dropped.binary_search(i).is_err())
                    .map(|(_, d)| d.clone())
                    .collect(),
            )
        };

        // Build the list of overlays to apply to the ledger snapshot.
        // Always include the current file's fresh parse first, then
        // append any other open buffers the caller handed in (#760).
        let mut overlay_entries: Vec<(u16, &[Spanned<Directive>])> =
            Vec::with_capacity(1 + other_buffer_overlays.len());
        if let Some(fid) = current_file_id {
            overlay_entries.push((fid, &buffer_directives));
        }
        overlay_entries.extend_from_slice(other_buffer_overlays);
        let overlay = build_live_directive_overlay(&overlay_entries, full_directives_raw);

        // Construct the owned directive list for validation. Moving
        // the overlay in by value saves a second clone on the
        // multi-file overlay path (the overlay is already an owned
        // Vec; handing it to `validation_errors_to_diagnostics` by
        // value avoids the `.to_vec()` that used to happen inside
        // that function). Other paths still pay one clone, same as
        // before. See #758 for the single-file version of this
        // optimization.
        let mut booked_directives: Vec<Spanned<Directive>> = if let Some(owned) = overlay {
            owned
        } else if let Some(full) = full_directives_raw
            && current_file_id.is_some()
        {
            full.to_vec()
        } else {
            buffer_directives.to_vec()
        };
        // The buffers' `document` paths resolved next to their files, as the
        // loader resolved the unopened files' (#3482).
        if let Some(ledger) = ledger_state.and_then(LedgerState::ledger) {
            resolve_buffer_document_paths(&mut booked_directives, &ledger.source_map);
        } else if let Some(dir) = current_file_path
            .and_then(std::path::Path::parent)
            .filter(|dir| !dir.as_os_str().is_empty())
        {
            rustledger_loader::resolve_document_paths(
                &mut booked_directives,
                &rustledger_loader::DiskFileSystem,
                |_| Some(dir),
            );
        }

        // Build validation options with custom account type names.
        // Use ledger-wide options when a ledger is loaded (handles multi-file
        // ledgers where name_* options may be in included files); fall back
        // to per-file options for single-file validation.
        let mut validation_options = if let Some(ls) = ledger_state
            && let Some(ledger) = ls.ledger()
        {
            // The current buffer's lines from its text (#2901). Another open
            // buffer's lines still come from its file as loaded: this path
            // has only its directives, not its text.
            build_validation_options_from_loader(
                &ledger.options,
                &ledger.source_map,
                current_file_id.map(|fid| (fid, source)),
            )
        } else {
            // Single-file: resolve relative document paths against the
            // current file's parent directory so they don't end up being
            // interpreted relative to the LSP process CWD.
            let base_dir = current_file_path.and_then(|p| p.parent());
            // The buffer's own text, as file 0, for its lines and for the
            // balance check's error-recovery read (#2954), as the loaded
            // path reads them from the ledger's files.
            build_validation_options_from_file(&result.options, &result.plugins, base_dir)
                .with_source_lines(rustledger_loader::source_lines_of_text(source))
        };
        // Where the current buffer's parse errors are, from its fresh parse:
        // the balance check asks beancount's verdict on a transaction
        // holding one (casc3). As file 0 when it stands alone.
        let buffer_file_id = if ledger_state.and_then(LedgerState::ledger).is_some() {
            current_file_id
        } else {
            Some(0)
        };
        if let Some(fid) = buffer_file_id {
            validation_options.source_lines = validation_options.source_lines.map(|lines| {
                lines.with_file_parse_errors(
                    fid,
                    result.errors.iter().map(|e| e.span.start()).collect(),
                )
            });
        }

        // Build plugin context for running plugins before validation.
        // Multi-file: merge ledger plugins with fresh buffer plugins (so
        // unsaved edits to plugin directives take effect immediately).
        // Single-file: build entirely from ParseResult's plugin declarations.
        //
        let merged_plugins: Vec<Plugin>;
        let single_file_options: LoaderOptions;
        let single_file_source_map: SourceMap;

        let plugin_ctx = if let Some(ls) = ledger_state
            && let Some(ledger) = ls.ledger()
        {
            // Merge: keep ledger plugins from OTHER files, replace current
            // file's plugins with the fresh parse (mirrors directive overlay).
            let current_fid = current_file_id.unwrap_or(0) as usize;
            merged_plugins = ledger
                .plugins
                .iter()
                .filter(|p| p.file_id != current_fid)
                .cloned()
                .chain(parse_result_to_plugins(&result.plugins, current_fid))
                .collect();

            // Not only for `plugin` lines: `option "documents"` runs document
            // discovery, an implicit synth plugin, as `check` runs it
            // (`rustledger_loader::run_plugins`). Without a `plugin` line it
            // was skipped, so a ledger's discovered documents and their
            // warnings were missing.
            if merged_plugins.is_empty() && ledger.options.documents.is_empty() {
                None
            } else {
                Some(PluginContext {
                    plugins: &merged_plugins,
                    file_options: &ledger.options,
                    source_map: &ledger.source_map,
                })
            }
        } else {
            // Single-file mode: build plugin list from ParseResult
            merged_plugins = parse_result_to_plugins(&result.plugins, 0);
            single_file_options = loader_options_from_buffer(&result.options, &result.plugins);
            // As for a loaded ledger above: `option "documents"` alone runs
            // document discovery too.
            if merged_plugins.is_empty() && single_file_options.documents.is_empty() {
                None
            } else {
                // Build a SourceMap with the current buffer so run_plugins()
                // can attach filename/line info to wrappers and reconstruct
                // spans when converting back. Its path is the buffer's own,
                // as the loader's is the file's: document discovery resolves
                // relative `option "documents"` directories against it and
                // places the documents it finds in it, as `check` does. A
                // buffer with no path on disk gets an absolute stand-in, so
                // the resolution does not produce an empty path.
                single_file_source_map = {
                    let mut sm = SourceMap::new();
                    sm.add_file(
                        current_file_path.filter(|p| p.is_absolute()).map_or_else(
                            || std::path::PathBuf::from("/tmp/rustledger-lsp-buffer.beancount"),
                            std::path::Path::to_path_buf,
                        ),
                        SourceText::from(source),
                    );
                    sm
                };
                Some(PluginContext {
                    plugins: &merged_plugins,
                    file_options: &single_file_options,
                    source_map: &single_file_source_map,
                })
            }
        };

        let validation_diagnostics = validation_errors_to_diagnostics(
            booked_directives,
            source,
            validation_options,
            current_file_id,
            plugin_ctx.as_ref(),
            encoding,
        );
        diagnostics.extend(validation_diagnostics);
    } else {
        // The size cap is the only reason validation is skipped, and this
        // log is the only signal a human gets when a giant file silently
        // stops validating.
        tracing::debug!(
            "Skipping validation for large file ({} bytes > {} limit)",
            source.len(),
            MAX_VALIDATION_FILE_SIZE
        );
    }

    // Emit option warnings (E7001–E7011), at the severity
    // `OptionWarning::is_error` gives them, on the line of the `option` that
    // raised them (#2925).
    //
    // For a file of the loaded ledger, use its warnings: each one in the file
    // its option is in, an included file's on that file, and one with no
    // location in the main file, so none is published twice. Otherwise (no
    // ledger yet, or a buffer the ledger does not include), validate this
    // buffer's own options from its parse, so diagnostics still appear and
    // the ledger's are never drawn on an unrelated buffer's lines.
    //
    // The ledger's load errors (#2959) go with them, by the same rule: an
    // include failure on its `include` line, the rest in the main file.
    if let Some(here) = current_file_id
        && let Some(ls) = ledger_state
        && let Some(ledger) = ls.ledger()
    {
        let option_errors = rustledger_loader::option_warnings_to_errors(&ledger.options.warnings);
        diagnostics.extend(ledger_errors_in_file(
            option_errors.iter().chain(ls.load_errors()),
            &ledger.source_map,
            here,
            source,
            encoding,
        ));
    } else {
        // Single-file fallback: validate parsed options to generate warnings,
        // each at its option's line in this buffer.
        let line_index = LineIndex::new(source, encoding);
        let mut opts = LoaderOptions::default();
        for (key, value, span) in &result.options {
            let site = rustledger_loader::OptionSite {
                file: current_file_path
                    .map(|p| p.display().to_string())
                    .unwrap_or_default(),
                line: line_index.offset_to_position(span.start()).0 as usize + 1,
            };
            opts.set_scoped_at(key, value, true, Some(site));
        }
        // `Options::set` no longer checks that `documents` roots exist:
        // it has no base dir, so it could only ask about the LSP process's
        // CWD, which is wherever the editor happened to launch us (#1999).
        // Resolve against the open buffer's directory instead, the same
        // base dir the validation options above already use.
        let mut doc_warnings = rustledger_loader::document_root_warnings(
            &opts.documents,
            current_file_path.and_then(|p| p.parent()),
            &rustledger_loader::DiskFileSystem,
        );
        opts.locate(&mut doc_warnings);
        opts.warnings.extend(doc_warnings);
        // E7010, once every option is set, as the loader raises it (#2408).
        let rooted = opts.rooted_leaf_warnings();
        opts.warnings.extend(rooted);
        for error in rustledger_loader::option_warnings_to_errors(&opts.warnings) {
            diagnostics.push(ledger_error_to_diagnostic(&error, Some(source), encoding));
        }
    }

    // Import review diagnostics: scan for transactions with import-confidence
    // metadata and emit hints/warnings based on confidence level.
    diagnostics.extend(super::import::import_diagnostics(
        &result.directives,
        source,
        encoding,
    ));

    diagnostics
}

/// A file to emit diagnostics for in the multi-file path.
pub(crate) struct FileDiagTarget<'a> {
    /// The file's id in the ledger source map.
    pub file_id: u16,
    /// The file's source text (for parse-error + validation-error position
    /// mapping).
    pub source: &'a str,
    /// A fresh parse of `source` (for parse-error and import diagnostics, and
    /// the per-file validation gate).
    pub parse: &'a ParseResult,
}

/// The plugins of a view (see [`ledger_diagnostics_multi`]): `stored`, with
/// every file in `view` declaring its parse's plugins instead of its stored
/// ones, in the order the loader would collect them for those texts.
///
/// That order is by `file_id`, each file's plugins in declaration order: the
/// loader gives a file its id and pushes its plugins in the same step, before
/// it follows that file's includes, so both follow one pre-order walk and the
/// loader's list is sorted by `file_id` (pinned by the loader's
/// `test_load_plugins_are_collected_in_file_id_order`). The order matters,
/// as plugins run in it: two `rename_accounts` chaining `A -> B` and
/// `B -> C` leave `A` as `C` only in that order. So the result is a stable
/// sort by `file_id`, which depends on the view's contents alone, not on the
/// order its files are listed in (#2949).
///
/// These are declarations, every one kept: `run_plugins` runs them as
/// `check` does, each distinct (name, config) from the first file declaring
/// it, in beancount's breadth-first file order
/// (`rustledger_loader::plugins_in_run_order`).
/// The list is kept whole because a buffer can remove the first of two
/// declarations, and the other must then run in its own place.
///
/// The `file_id`s are the stored load's, so the set and order of the files
/// are those of the last load: this is the order `check` runs the view's
/// plugins in for the files that load found, in the order it found them. A
/// view whose buffer added, removed or reordered an `include` line keeps the
/// old file order until the ledger is next loaded, where `check` on that text
/// would follow the new one.
fn view_plugins(stored: &[Plugin], view: &[(u16, &ParseResult)]) -> Vec<Plugin> {
    let in_view = |fid: usize| view.iter().any(|(f, _)| usize::from(*f) == fid);
    let mut merged: Vec<Plugin> = stored
        .iter()
        .filter(|p| !in_view(p.file_id))
        .cloned()
        .collect();
    let mut seen: std::collections::HashSet<u16> = std::collections::HashSet::new();
    for (fid, parsed) in view {
        if seen.insert(*fid) {
            merged.extend(parse_result_to_plugins(&parsed.plugins, usize::from(*fid)));
        }
    }
    // Stable: a file's plugins keep their declaration order.
    merged.sort_by_key(|p| p.file_id);
    merged
}

/// Compute diagnostics for MANY ledger files from a SINGLE whole-ledger
/// book + validate — the fix for #1799.
///
/// The old cross-file path called [`all_diagnostics`] once per ledger file,
/// and each call re-ran the entire book + plugin + validate pipeline over the
/// whole ledger just to keep one file's errors (O(files) full validations per
/// keystroke). Because `didChange` is handled synchronously on the LSP main
/// loop, that blocked completion requests and made them time out on large
/// multi-file ledgers.
///
/// Here the file-independent work — building the overlaid directive set, the
/// validation options, the plugin set, and running booking + both plugin
/// passes + Early/Late validation — is done **once** via
/// [`run_ledger_validation`]. Each target's diagnostics are then derived
/// cheaply: parse errors, the shared validation errors filtered to that file
/// and mapped against its own source, the per-file plugin notes, plus (in the
/// main file) option warnings, and per-file import-review hints. The result is
/// aligned 1:1 with `targets`.
///
/// `view` is the parse to validate each overlaid file with, applied to the
/// ledger snapshot so unsaved edits are reflected; which parse belongs in it
/// for which file is the caller's rule (`MainLoopState::publish_diagnostics`).
/// A file in `view` contributes BOTH its directives and its plugin
/// declarations, which replace the ledger's for that file; every other file
/// keeps what the ledger loaded. The plugins then run in the order the loader
/// would collect them for those texts (see [`view_plugins`]), not in the
/// order `view` lists its files, so the result depends on the view's contents
/// alone: not on which of its files is being published, nor on the order the
/// open buffers are visited in (#2949).
///
/// Requires a loaded ledger; falls back to parse-only diagnostics otherwise
/// (the caller only uses this path for multi-file ledgers).
pub(crate) fn ledger_diagnostics_multi(
    ledger_state: &LedgerState,
    view: &[(u16, &ParseResult)],
    targets: &[FileDiagTarget<'_>],
    encoding: PositionEncoding,
) -> Vec<Vec<Diagnostic>> {
    let Some(ledger) = ledger_state.ledger() else {
        return targets
            .iter()
            .map(|t| parse_errors_to_diagnostics(t.parse, t.source, encoding))
            .collect();
    };

    // Plugin set for the shared validation and the per-file plugin NOTES
    // (E8006): the ledger's stored plugins, with each file in the view
    // declaring the plugins of ITS parse instead. Which parse that is per file
    // (and so whether a broken buffer's recovered plugin lines, such as an
    // unterminated `plugin "auto_acc` swallowing the next line, ever reach
    // another file, #1813) is the caller's rule, the same one as for the
    // directives. See `MainLoopState::publish_diagnostics`.
    let merged_plugins = view_plugins(&ledger.plugins, view);
    let overlay: Vec<(u16, &[Spanned<Directive>])> = view
        .iter()
        .map(|(fid, parsed)| (*fid, parsed.directives.as_slice()))
        .collect();
    // `option "documents"` alone runs document discovery, as in
    // `all_diagnostics`.
    let plugin_ctx = if merged_plugins.is_empty() && ledger.options.documents.is_empty() {
        None
    } else {
        Some(PluginContext {
            plugins: &merged_plugins,
            file_options: &ledger.options,
            source_map: &ledger.source_map,
        })
    };

    // ---- ONE whole-ledger book + validate, but ONLY if some target will use
    // it. When every target fails `validation_would_run` (all exceed the
    // size cap), the whole-ledger book + plugin +
    // validate would be thrown away, so skip it entirely rather than block the
    // main loop on discarded work (Copilot review). The expensive directive
    // overlay is built inside this branch too. ----
    let any_target_validates = targets.iter().any(|t| validation_would_run(t.source));
    let validation = if any_target_validates {
        // Raw, not processed, as in `all_diagnostics` (#2654).
        let full_directives_raw = ledger_state.raw_directives();
        let mut booked_directives: Vec<Spanned<Directive>> =
            if let Some(owned) = build_live_directive_overlay(&overlay, full_directives_raw) {
                owned
            } else if let Some(full) = full_directives_raw {
                full.to_vec()
            } else {
                Vec::new()
            };
        resolve_buffer_document_paths(&mut booked_directives, &ledger.source_map);
        // Each overlaid buffer that is a target has its lines read from its
        // text (#2901).
        let buffers = targets
            .iter()
            .filter(|t| overlay.iter().any(|(fid, _)| *fid == t.file_id))
            .map(|t| (t.file_id, t.source));
        let validation_options =
            build_validation_options_from_loader(&ledger.options, &ledger.source_map, buffers);
        run_ledger_validation(booked_directives, validation_options, plugin_ctx.as_ref())
    } else {
        LedgerValidation {
            errors: Vec::new(),
            booking_errors: Vec::new(),
            plugin_errors: Vec::new(),
        }
    };

    // The option diagnostics, mapped once for every target.
    let option_errors = rustledger_loader::option_warnings_to_errors(&ledger.options.warnings);

    // ---- Map each target from the shared validation ----
    targets
        .iter()
        .map(|t| {
            let mut diags = parse_errors_to_diagnostics(t.parse, t.source, encoding);
            if validation_would_run(t.source) {
                diags.extend(map_validation_to_diagnostics(
                    &validation,
                    t.source,
                    Some(t.file_id),
                    plugin_ctx.as_ref(),
                    encoding,
                ));
            } else {
                // Parity with `all_diagnostics`: the only human signal that a
                // too-large file silently skipped validation.
                tracing::debug!(
                    "Skipping validation for large file ({} bytes > {} limit)",
                    t.source.len(),
                    MAX_VALIDATION_FILE_SIZE
                );
            }
            // Option warnings (E7001–E7011), each in the file its option is
            // in and on its line (#2925), and load errors, each include
            // failure on its `include` line (#2959); one with no location
            // goes in the main file. Each lands in exactly one target, so
            // none is published twice across open documents.
            diags.extend(ledger_errors_in_file(
                option_errors.iter().chain(ledger_state.load_errors()),
                &ledger.source_map,
                t.file_id,
                t.source,
                encoding,
            ));
            // Per-file import-review diagnostics.
            diags.extend(super::import::import_diagnostics(
                &t.parse.directives,
                t.source,
                encoding,
            ));
            diags
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustledger_parser::parse;

    /// #3494: an error is located by the path its file was opened by
    /// (`SourceFile::display_path`), which for a file reached through a
    /// symlink is not the file's identity; the LSP still finds the file it is
    /// in, so the diagnostic is published there rather than dropped.
    #[test]
    fn test_ledger_error_file_id_finds_a_file_by_its_opened_path() {
        let mut map = SourceMap::new();
        map.add_file("/l/main.beancount".into(), "".into());
        let linked = map.add_opened_file(
            "/real/inc.beancount".into(),
            "/l/inc.beancount".into(),
            "x\n".into(),
        );
        let at = |file: &str| {
            LedgerError::error("E1001", "x").with_location(rustledger_loader::ErrorLocation {
                file: file.into(),
                line: 1,
                column: 1,
            })
        };
        let linked = u16::try_from(linked).unwrap();
        assert_eq!(
            ledger_error_file_id(&at("/l/inc.beancount"), &map),
            Some(linked)
        );
        assert_eq!(
            ledger_error_file_id(&at("/real/inc.beancount"), &map),
            Some(linked)
        );
        assert_eq!(
            ledger_error_file_id(&at("/elsewhere.beancount"), &map),
            None
        );
    }

    /// A view's plugins: each file in the view declares its parse's plugins
    /// in place of its stored ones; files outside the view keep theirs; and
    /// all are in the loader's order, by `file_id` and then declaration,
    /// whatever order the view lists its files in, including a view file
    /// that had none stored and sits between two that did.
    #[test]
    fn test_view_plugins_replaces_each_view_files_plugins_in_place() {
        let stored = parse_result_to_plugins(&parse("plugin \"a\"\nplugin \"b\"\n").plugins, 0)
            .into_iter()
            .chain(parse_result_to_plugins(&parse("plugin \"x\"\n").plugins, 1))
            .collect::<Vec<_>>();
        let main = parse("plugin \"m\"\n");
        let c = parse("plugin \"c\"\n");
        let between = parse("plugin \"y1\"\nplugin \"y2\"\n");
        let late = parse("plugin \"z\"\n");
        let stored_gap = parse_result_to_plugins(&parse("plugin \"a\"\n").plugins, 0)
            .into_iter()
            .chain(parse_result_to_plugins(&parse("plugin \"x\"\n").plugins, 2))
            .collect::<Vec<_>>();
        let gap_names = |view: &[(u16, &ParseResult)]| {
            view_plugins(&stored_gap, view)
                .into_iter()
                .map(|p| (p.name, p.file_id))
                .collect::<Vec<_>>()
        };
        let expected: [(String, usize); 5] = [
            ("m".into(), 0),
            ("y1".into(), 1),
            ("y2".into(), 1),
            ("x".into(), 2),
            ("z".into(), 3),
        ];
        assert_eq!(
            gap_names(&[(3, &late), (1, &between), (0, &main)]),
            expected
        );
        assert_eq!(
            gap_names(&[(0, &main), (1, &between), (3, &late)]),
            expected
        );
        let names = |plugins: Vec<Plugin>| {
            plugins
                .into_iter()
                .map(|p| (p.name, p.file_id))
                .collect::<Vec<_>>()
        };

        assert_eq!(
            names(view_plugins(&stored, &[])),
            [("a".into(), 0), ("b".into(), 0), ("x".into(), 1)]
        );
        assert_eq!(
            names(view_plugins(&stored, &[(2, &c), (0, &main)])),
            [("m".into(), 0), ("x".into(), 1), ("c".into(), 2)]
        );
    }

    /// #1648: the multi-file path must apply the ledger's `inferred_tolerance_default`,
    /// not just `name_*` — otherwise the LSP reports residual errors `check` does not.
    #[test]
    fn from_loader_carries_inferred_tolerance_default() {
        let mut opts = LoaderOptions::new();
        opts.set("inferred_tolerance_default", "CLP:0.5");
        let vo = build_validation_options_from_loader(&opts, &SourceMap::new(), []);
        assert_eq!(
            vo.inferred_tolerance_default.get("CLP"),
            Some(&rust_decimal::Decimal::new(5, 1))
        );
    }

    /// Both LSP builders carry the file-level `option "booking_method"` (via the
    /// shared converter), so booking-sensitive diagnostics align with `check`.
    #[test]
    fn builders_carry_booking_method() {
        use rustledger_core::BookingMethod;

        let mut opts = LoaderOptions::new();
        opts.set("booking_method", "FIFO");
        let vo = build_validation_options_from_loader(&opts, &SourceMap::new(), []);
        assert_eq!(vo.default_booking_method, BookingMethod::Fifo);

        let file_options = vec![("booking_method".to_string(), "FIFO".to_string(), Span::ZERO)];
        let vo = build_validation_options_from_file(&file_options, &[], None);
        assert_eq!(vo.default_booking_method, BookingMethod::Fifo);
    }

    /// #1648 single-file path: a standalone buffer's tolerance option applies too
    /// (the user reported copying it into sub-files made no difference).
    #[test]
    fn from_file_carries_inferred_tolerance_default() {
        let file_options = vec![(
            "inferred_tolerance_default".to_string(),
            "CLP:0.5".to_string(),
            Span::ZERO,
        )];
        let vo = build_validation_options_from_file(&file_options, &[], None);
        assert_eq!(
            vo.inferred_tolerance_default.get("CLP"),
            Some(&rust_decimal::Decimal::new(5, 1))
        );
    }

    /// #2686: the LSP records the transactions booking refused, so their
    /// account errors are still reported beside the booking error: late never
    /// sees them, and the validator now reports held errors only for the
    /// transactions it was told were refused.
    #[test]
    fn a_refused_transaction_keeps_its_account_error() {
        let source = "2024-01-01 open Assets:Stock\n\
                      2024-01-01 open Assets:Cash\n\
                      2024-01-02 * \"buy\"\n  Assets:Stock  1 HOOL {10 USD}\n  Assets:Cash  -10 USD\n\
                      2024-01-03 * \"sell unmatched lot\"\n  Assets:Stock  -1 HOOL {20 USD}\n  \
                      Assets:Cash  20 USD\n  Expenses:NeverOpened  -10 USD\n";
        let result = parse(source);
        assert!(result.errors.is_empty());
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let never_opened = diagnostics
            .iter()
            .filter(|d| get_code(d) == "E1001" && d.message.contains("Expenses:NeverOpened"))
            .count();
        assert_eq!(never_opened, 1, "{diagnostics:?}");
    }

    /// An `open` beancount's grammar discards (a second currency list) opens
    /// nothing in the editor either, as in `rledger check`: the posting to its
    /// account is `E1001`, and the syntax error still stands on the broken
    /// line itself (bean-check 3.2.3: lines 1 and 4).
    #[test]
    fn a_discarded_open_keeps_its_syntax_error_and_opens_nothing() {
        let source = "2024-01-01 open Expenses:Tech NZD NZD GBP\n\
                      2024-01-01 open Assets:Cash\n\
                      2024-01-02 * \"x\"\n  Expenses:Tech  1 NZD\n  Assets:Cash\n";
        let result = parse(source);
        assert!(!result.errors.is_empty());
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let on = |code: &str| -> Vec<u32> {
            diagnostics
                .iter()
                .filter(|d| get_code(d) == code)
                .map(|d| d.range.start.line)
                .collect()
        };
        assert_eq!(on("P0012"), [0], "{diagnostics:?}");
        assert_eq!(on("E1001"), [2], "{diagnostics:?}");
    }

    /// #2650: a standalone buffer's E8001 resolves next to the buffer and
    /// carries the documents-folder hint into the diagnostic's message.
    #[test]
    fn single_file_document_diagnostic_carries_the_documents_hint() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("documents")).unwrap();
        std::fs::write(dir.path().join("documents/stmt.pdf"), "x").unwrap();
        let source = "option \"documents\" \"documents\"\n\
                      2020-01-01 open Assets:Bank\n\
                      2024-01-01 document Assets:Bank \"stmt.pdf\"\n";
        let result = parse(source);
        let vo =
            build_validation_options_from_file(&result.options, &result.plugins, Some(dir.path()));
        let today = rustledger_core::naive_date(2999, 12, 31).unwrap();
        let session = ValidationSession::new(vo);
        let (session, mut errors) = session.run_early_spanned(&result.directives, today);
        let (session, late) = session.run_late_spanned(&result.directives, today);
        errors.extend(late);
        errors.extend(session.finalize());
        let error = errors
            .iter()
            .find(|e| e.code.code() == "E8001")
            .expect("stmt.pdf is not next to the buffer");
        let line_index = LineIndex::new(source, PositionEncoding::Utf8);
        let diagnostic = validation_error_to_diagnostic(error, source, &line_index);
        assert!(
            diagnostic
                .message
                .contains("hint: a file with that name is in documents/stmt.pdf"),
            "{}",
            diagnostic.message
        );
    }

    /// Helper to extract the code string from a diagnostic.
    fn get_code(d: &Diagnostic) -> String {
        match d.code.as_ref().unwrap() {
            lsp_types::NumberOrString::String(s) => s.clone(),
            lsp_types::NumberOrString::Number(n) => panic!("Unexpected number code: {n}"),
        }
    }

    #[test]
    fn test_line_index_offset_to_position() {
        let source = "line1\nline2\nline3";
        let line_index = LineIndex::new(source, PositionEncoding::Utf8);

        assert_eq!(line_index.offset_to_position(0), (0, 0));
        assert_eq!(line_index.offset_to_position(5), (0, 5));
        assert_eq!(line_index.offset_to_position(6), (1, 0));
        assert_eq!(line_index.offset_to_position(12), (2, 0));
    }

    #[test]
    fn test_validation_errors_shown_as_diagnostics() {
        // Minimal test case from issue #475
        let source = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Typo

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -3000 USD

2024-01-16 balance Assets:Bank:Checking 2000 USD
"#;

        let result = parse(source);
        assert!(result.errors.is_empty(), "Should have no parse errors");

        // Single-file validation (no ledger state)
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );

        // Should have at least these validation errors:
        // - E1001: Account Income:Typo was never opened
        // - E3001: Transaction(s) do not balance
        // - E2001: Balance assertion failed
        // Note: We check for presence rather than exact count to avoid brittleness
        // if the validator adds new checks in the future.
        assert!(
            !diagnostics.is_empty(),
            "Should have at least one validation error"
        );

        // Check expected error codes are present
        let codes: Vec<_> = diagnostics.iter().map(get_code).collect();

        assert!(
            codes.iter().any(|c| c == "E1001"),
            "Should have E1001 (account not opened)"
        );
        assert!(
            codes.iter().any(|c| c == "E3001"),
            "Should have E3001 (unbalanced transaction)"
        );
        assert!(
            codes.iter().any(|c| c == "E2001"),
            "Should have E2001 (balance assertion failed)"
        );

        // Check that severity matches the expected severity for each error code
        // (rather than asserting all are ERROR, which would break if warnings are added)
        for diag in &diagnostics {
            let code = get_code(diag);
            let expected_severity = match code.as_str() {
                "E1001" | "E2001" | "E3001" => Some(DiagnosticSeverity::ERROR),
                // Add other known codes here as needed
                _ => continue, // Don't assert on unknown codes
            };
            assert_eq!(
                diag.severity, expected_severity,
                "Diagnostic {} should have correct severity",
                code
            );
        }
    }

    #[test]
    fn test_auto_filled_postings_do_not_trigger_false_positive() {
        // Regression test for issue #475 follow-up comment:
        // A valid file with auto-filled postings should NOT have E3001 errors.
        // The second posting has no amount, which should be auto-filled to -5000 USD.
        let source = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary

2024-01-16 balance Assets:Bank:Checking 5000 USD
"#;

        let result = parse(source);
        assert!(result.errors.is_empty(), "Should have no parse errors");

        // Single-file validation (no ledger state)
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );

        // Filter to only ERROR severity diagnostics (allow warnings/info)
        let error_diagnostics: Vec<&Diagnostic> = diagnostics
            .iter()
            .filter(|d| matches!(d.severity, Some(DiagnosticSeverity::ERROR)))
            .collect();

        let error_codes: Vec<_> = error_diagnostics.iter().map(|d| get_code(d)).collect();

        // Specifically, there should be NO E3001 (unbalanced transaction) error
        // because the booking step should auto-fill the missing amount
        assert!(
            !error_codes.iter().any(|c| c == "E3001"),
            "Should NOT have E3001 - the transaction is balanced after booking fills in the missing amount. Got codes: {:?}",
            error_codes
        );

        // The file should have no ERROR-severity diagnostics (but may have warnings/info)
        assert!(
            error_diagnostics.is_empty(),
            "Valid file should have no ERROR diagnostics, but got: {:?}",
            error_codes
        );
    }

    /// The editor books a currency-less units number the way `rledger check`
    /// does (#2465): from the account's running balance, which this pass
    /// builds itself by booking in `booking_sort_key` order. The issue's
    /// ledger must therefore get no booking diagnostic here either, or the
    /// editor would flag a file `check` accepts.
    #[test]
    fn currency_less_posting_books_from_the_balance_as_check_does() {
        let source = r"2026-01-01 open Assets:Foo
2026-01-01 open Assets:Bar
2026-01-01 open Equity:Opening

2026-10-01 !
    Assets:Foo    42.50
    Assets:Bar

2026-01-02 *
    Assets:Foo       100.00 USD
    Equity:Opening
";
        let result = parse(source);
        assert!(
            result.errors.is_empty(),
            "parse errors: {:?}",
            result.errors
        );

        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let errors: Vec<String> = diagnostics
            .iter()
            .filter(|d| matches!(d.severity, Some(DiagnosticSeverity::ERROR)))
            .map(|d| format!("{}: {}", get_code(d), d.message))
            .collect();
        assert!(errors.is_empty(), "check accepts this ledger: {errors:?}");
    }

    #[test]
    fn test_unbalanced_diagnostic_range_does_not_overshoot() {
        // The unbalanced transaction (lines 3-5) is followed by a blank line
        // and an unrelated `open`. Its diagnostic range must end at the last
        // posting, not bleed across the blank line into the next directive.
        // Note: real newlines (no `\`-continuation, which would strip the
        // postings' leading indentation and break parsing).
        let source = "\
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-02-01 * \"x\"
  Assets:Bank 10 USD
  Expenses:Food -9 USD

2024-03-01 open Equity:X USD
";
        let result = parse(source);
        assert!(result.errors.is_empty(), "no parse errors");
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let bal = diagnostics
            .iter()
            .find(|d| get_code(d) == "E3001")
            .expect("expected an E3001 unbalanced-transaction diagnostic");
        assert_eq!(bal.range.start.line, 3, "starts at the transaction header");
        // Last posting is line 5 (0-based); the blank line 6 and the next
        // directive on line 7 must NOT be covered.
        assert!(
            bal.range.end.line <= 5,
            "range overshot past the last posting: end line {}",
            bal.range.end.line
        );
    }

    #[test]
    fn test_multi_file_balance_assertion_issue_470() {
        // Regression test for issue #470:
        // Balance assertions should pass when transactions exist in other files.
        //
        // Scenario from the issue:
        // - bank.bean has a balance assertion expecting 4950 USD
        // - The 50 USD deduction comes from credit_card.bean
        // - When validated in isolation, bank.bean shows "expected 4950, actual 5000"
        // - When validated with full ledger, the balance should be correct

        // bank.bean content (the file we're "viewing" in the LSP)
        let bank_source = r#"2024-01-01 open Assets:Bank:Checking USD

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary

2024-01-16 balance Assets:Bank:Checking 5000 USD
; After paying off credit card:
2024-01-21 balance Assets:Bank:Checking 4950 USD
"#;

        // credit_card.bean content (included file with the 50 USD payment)
        let credit_card_source = r#"2024-01-01 open Liabilities:Credit-Card

2024-01-20 * "Pay off credit card"
  Assets:Bank:Checking -50 USD
  Liabilities:Credit-Card
"#;

        // main.bean content (root file with account opens)
        let main_source = r#"2024-01-01 open Income:Salary USD
2024-01-01 open Expenses:Food USD
"#;

        // Parse all files
        let bank_result = parse(bank_source);
        let credit_card_result = parse(credit_card_source);
        let main_result = parse(main_source);

        assert!(bank_result.errors.is_empty(), "bank.bean should parse");
        assert!(
            credit_card_result.errors.is_empty(),
            "credit_card.bean should parse"
        );
        assert!(main_result.errors.is_empty(), "main.bean should parse");

        // Combine all directives (simulating what the loader does)
        // Assign file_ids: main=0, bank=1, credit_card=2
        let mut all_directives: Vec<Spanned<Directive>> = Vec::new();

        for mut d in main_result.directives {
            d.file_id = 0;
            all_directives.push(d);
        }
        for mut d in bank_result.directives.clone() {
            d.file_id = 1;
            all_directives.push(d);
        }
        for mut d in credit_card_result.directives {
            d.file_id = 2;
            all_directives.push(d);
        }

        // Test 1: Validate bank.bean in ISOLATION (old broken behavior)
        // This should show E2001 for the second balance assertion
        let isolated_diagnostics = validation_errors_to_diagnostics(
            bank_result.directives.clone(),
            bank_source,
            ValidationOptions::default(),
            None,
            None,
            PositionEncoding::Utf16,
        );

        let isolated_codes: Vec<_> = isolated_diagnostics.iter().map(get_code).collect();

        // In isolation, the second balance (4950 USD) should fail because
        // it doesn't see the -50 USD transaction from credit_card.bean
        assert!(
            isolated_codes.iter().any(|c| c == "E2001"),
            "Isolated validation should show E2001 (balance assertion failed). Got: {:?}",
            isolated_codes
        );

        // Test 2: Validate bank.bean with FULL LEDGER (fixed behavior)
        // This should NOT show E2001 because it sees the transaction from credit_card.bean
        let full_ledger_diagnostics = validation_errors_to_diagnostics(
            all_directives.clone(),
            bank_source,
            ValidationOptions::default(),
            Some(1), // file_id=1 for bank.bean
            None,
            PositionEncoding::Utf16,
        );

        let full_ledger_codes: Vec<_> = full_ledger_diagnostics.iter().map(get_code).collect();

        // With full ledger, there should be NO E2001 errors for bank.bean
        // because the -50 USD from credit_card.bean is now visible
        assert!(
            !full_ledger_codes.iter().any(|c| c == "E2001"),
            "Full ledger validation should NOT show E2001 - balance is correct when all files are considered. Got: {:?}",
            full_ledger_codes
        );

        // Verify no ERROR-level diagnostics at all for bank.bean with full ledger
        let error_diagnostics: Vec<_> = full_ledger_diagnostics
            .iter()
            .filter(|d| matches!(d.severity, Some(DiagnosticSeverity::ERROR)))
            .collect();

        assert!(
            error_diagnostics.is_empty(),
            "bank.bean should have no errors when validated with full ledger. Got: {:?}",
            full_ledger_codes
        );
    }

    /// Regression test for issue #572: Unicode account names with `name_*` options.
    /// <https://github.com/rustledger/rustledger/issues/572>
    ///
    /// Per the beancount v3 spec, account name segments must use only ASCII letters,
    /// digits, and hyphens. Unicode characters in account names produce parse errors,
    /// even when custom `name_*` options are set. This is a breaking change from the
    /// previous behavior where Unicode was accepted.
    #[test]
    fn test_unicode_account_names_issue_572() {
        // File with Russian account type names — Unicode account names are
        // fully supported (Cyrillic, CJK, etc.). See issue #816.
        let source = r#"option "name_assets" "Активы"
option "name_liabilities" "Обязательства"
option "name_income" "Доходы"
option "name_expenses" "Расходы"
option "name_equity" "Капитал"

1900-01-01 open Капитал:Retained-Earnings
1900-01-01 open Капитал:Opening-Balances
2024-01-01 open Активы:Банк:Checking USD
2024-01-01 open Доходы:Зарплата
"#;

        let result = parse(source);
        assert!(
            result.errors.is_empty(),
            "Unicode account names should parse without errors: {:?}",
            result
                .errors
                .iter()
                .map(|e| e.message())
                .collect::<Vec<_>>()
        );

        // No parse errors means no diagnostics from this layer.
        let diagnostics = parse_errors_to_diagnostics(&result, source, PositionEncoding::Utf16);
        assert!(
            diagnostics.is_empty(),
            "Valid Unicode accounts should produce no diagnostics"
        );
    }

    /// Regression test for issue #685.
    ///
    /// When the LSP is started against a journal file, `ledger_state` is
    /// loaded from disk at startup and refreshed only by file-watcher events
    /// on save. In-memory buffer edits don't touch it, so without a live
    /// overlay the validation pass sees stale directives and diagnostics lag
    /// behind the buffer until the next save.
    ///
    /// This test exercises `build_live_directive_overlay` directly, plus the
    /// downstream `validation_errors_to_diagnostics` path, to confirm both of
    /// the bad behaviors that motivated the bug are fixed:
    ///
    /// 1. A new error introduced in the buffer is reported before any save.
    /// 2. After the buffer is fixed, the error is cleared, even if the
    ///    stale `full_directives` still hold the broken version.
    #[test]
    fn test_live_overlay_reflects_buffer_edits_issue_685() {
        // Helper for reading an LSP diagnostic's string code.

        // The on-disk version of the file is balanced.
        let on_disk_source = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5000 USD
"#;

        // The buffer version has been edited to be unbalanced (5000 vs 5001).
        let buffer_unbalanced_source = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5001 USD
"#;

        // And a later state where the user has fixed the imbalance back to
        // its original value while `ledger_state` still holds the broken
        // saved version (simulating: user saved while broken, then fixed in
        // the buffer).
        let buffer_fixed_source = on_disk_source;
        let on_disk_stale_broken_source = buffer_unbalanced_source;

        // ===== Scenario 1: buffer is edited, ledger_state still clean =====

        let fresh_unbalanced = parse(buffer_unbalanced_source);
        assert!(
            fresh_unbalanced.errors.is_empty(),
            "buffer should parse cleanly"
        );

        // Simulate what `LedgerState::load` would have given us: parsed
        // directives from the on-disk content, with a specific file_id.
        // file_id=1 matches how multi-file tests in this module assign IDs.
        let on_disk_clean = parse(on_disk_source);
        let stale_full_directives: Vec<Spanned<Directive>> = on_disk_clean
            .directives
            .iter()
            .map(|d| {
                let mut d = d.clone();
                d.file_id = 1;
                d
            })
            .collect();

        // Without the overlay: validation would use the stale clean
        // directives and report no error, which is the bug.
        let no_overlay = validation_errors_to_diagnostics(
            stale_full_directives.clone(),
            buffer_unbalanced_source,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let no_overlay_codes: Vec<_> = no_overlay.iter().map(get_code).collect();
        assert!(
            !no_overlay_codes.iter().any(|c| c == "E3001"),
            "Bug reproduction: without overlay, stale ledger_state hides \
             the buffer's new imbalance. Got: {no_overlay_codes:?}"
        );

        // With the overlay: fresh directives replace stale ones for this
        // file, and the new imbalance is reported.
        let overlay = build_live_directive_overlay(
            &[(1, fresh_unbalanced.directives.as_slice())],
            Some(&stale_full_directives),
        )
        .expect("overlay must be built when both full_directives and overlays are present");

        let with_overlay = validation_errors_to_diagnostics(
            overlay,
            buffer_unbalanced_source,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let with_overlay_codes: Vec<_> = with_overlay.iter().map(get_code).collect();
        assert!(
            with_overlay_codes.iter().any(|c| c == "E3001"),
            "Fix verification: with overlay, buffer's imbalance should be \
             reported as E3001. Got: {with_overlay_codes:?}"
        );

        // ===== Scenario 2: buffer is fixed, ledger_state still broken =====

        let fresh_fixed = parse(buffer_fixed_source);
        assert!(
            fresh_fixed.errors.is_empty(),
            "fixed buffer should parse cleanly"
        );

        // Simulate: user saved the broken version at some point, so
        // `ledger_state` now holds the broken directives.
        let stale_broken = parse(on_disk_stale_broken_source);
        let stale_broken_full: Vec<Spanned<Directive>> = stale_broken
            .directives
            .iter()
            .map(|d| {
                let mut d = d.clone();
                d.file_id = 1;
                d
            })
            .collect();

        // Without the overlay: validation uses the stale broken ledger and
        // the old error persists even though the buffer is fixed.
        let no_overlay_persist = validation_errors_to_diagnostics(
            stale_broken_full.clone(),
            buffer_fixed_source,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let no_overlay_persist_codes: Vec<_> = no_overlay_persist.iter().map(get_code).collect();
        assert!(
            no_overlay_persist_codes.iter().any(|c| c == "E3001"),
            "Bug reproduction: without overlay, stale broken ledger_state \
             makes a now-fixed buffer still appear broken. \
             Got: {no_overlay_persist_codes:?}"
        );

        // With the overlay: fresh fixed directives replace the stale broken
        // ones, and the error is cleared.
        let overlay_fixed = build_live_directive_overlay(
            &[(1, fresh_fixed.directives.as_slice())],
            Some(&stale_broken_full),
        )
        .expect("overlay must be built when both full_directives and overlays are present");

        let with_overlay_fixed = validation_errors_to_diagnostics(
            overlay_fixed,
            buffer_fixed_source,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let with_overlay_fixed_codes: Vec<_> = with_overlay_fixed.iter().map(get_code).collect();
        assert!(
            !with_overlay_fixed_codes.iter().any(|c| c == "E3001"),
            "Fix verification: with overlay, fixed buffer should clear the \
             stale error. Got: {with_overlay_fixed_codes:?}"
        );
    }

    #[test]
    fn test_live_overlay_returns_none_when_nothing_to_overlay() {
        let parsed = parse("2024-01-01 open Assets:Bank:Checking USD\n");

        // No ledger state at all: nothing to overlay onto.
        let result = build_live_directive_overlay(&[(1, parsed.directives.as_slice())], None);
        assert!(
            result.is_none(),
            "no full_directives: overlay should be None (caller falls back \
             to the single-file validation path)"
        );

        // Ledger state present but no fresh overlays: nothing to apply.
        let other_parsed = parse("2024-01-01 open Income:Salary\n");
        let other_dirs: Vec<Spanned<Directive>> = other_parsed
            .directives
            .iter()
            .map(|d| {
                let mut d = d.clone();
                d.file_id = 2;
                d
            })
            .collect();
        let result = build_live_directive_overlay(&[], Some(&other_dirs));
        assert!(
            result.is_none(),
            "full_directives present but no overlays: overlay should be None \
             (caller falls back to full_directives as-is)"
        );
    }

    /// Regression test for issue #760: multi-file live overlay.
    ///
    /// The #685 fix only overlays the file currently being validated. In a
    /// multi-file ledger with several open buffers, edits in files other
    /// than the one being validated were still ignored by the validator. A
    /// balance assertion in file A that depends on an edited transaction in
    /// file B would be validated against B's on-disk version, producing a
    /// diagnostic that disagrees with what the user sees on screen.
    ///
    /// This test directly exercises `build_live_directive_overlay` with
    /// two overlays at once and verifies that both files' stale entries
    /// are replaced atomically, so validation sees a coherent snapshot of
    /// every open buffer in the ledger.
    #[test]
    fn test_multi_buffer_overlay_replaces_multiple_files_issue_760() {
        // Bank file: has a balance assertion (4950) that depends on the
        // credit-card file's transaction amount (-50). If the credit-card
        // file's transaction is edited in the buffer to -75, the assertion
        // should start failing with an expected of 4925, not 4950.
        let bank_on_disk = r#"2024-01-01 open Assets:Bank:Checking USD

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary

2024-01-21 balance Assets:Bank:Checking 4950 USD
"#;

        // Credit card file: currently on disk has -50 USD, so the bank
        // balance assertion holds.
        let credit_card_on_disk = r#"2024-01-01 open Liabilities:Credit-Card

2024-01-20 * "Pay off credit card"
  Assets:Bank:Checking -50 USD
  Liabilities:Credit-Card
"#;

        // User edits the credit-card file in-buffer to -75 USD without
        // saving. Nothing else changes.
        let credit_card_buffer = r#"2024-01-01 open Liabilities:Credit-Card

2024-01-20 * "Pay off credit card"
  Assets:Bank:Checking -75 USD
  Liabilities:Credit-Card
"#;

        // Main file: root with account opens.
        let main_on_disk = r#"2024-01-01 open Income:Salary USD
2024-01-01 open Expenses:Food USD
"#;

        let main_parsed = parse(main_on_disk);
        let bank_parsed = parse(bank_on_disk);
        let credit_card_parsed_disk = parse(credit_card_on_disk);
        let credit_card_parsed_buffer = parse(credit_card_buffer);
        assert!(main_parsed.errors.is_empty());
        assert!(bank_parsed.errors.is_empty());
        assert!(credit_card_parsed_disk.errors.is_empty());
        assert!(credit_card_parsed_buffer.errors.is_empty());

        // Simulate the ledger snapshot the LSP would have at startup:
        // main=0, bank=1, credit_card=2, all loaded from disk.
        let mut stale_full: Vec<Spanned<Directive>> = Vec::new();
        for mut d in main_parsed.directives.clone() {
            d.file_id = 0;
            stale_full.push(d);
        }
        for mut d in bank_parsed.directives.clone() {
            d.file_id = 1;
            stale_full.push(d);
        }
        for mut d in credit_card_parsed_disk.directives {
            d.file_id = 2;
            stale_full.push(d);
        }

        // Baseline sanity check: with both files as they are on disk, the
        // bank balance assertion holds (4950 expected, 4950 actual). No
        // E2001 diagnostic for bank.
        let baseline = validation_errors_to_diagnostics(
            stale_full.clone(),
            bank_on_disk,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let baseline_codes: Vec<_> = baseline.iter().map(get_code).collect();
        assert!(
            !baseline_codes.iter().any(|c| c == "E2001"),
            "baseline: bank balance should hold with disk state. Got: {baseline_codes:?}"
        );

        // The bug we're fixing: user edits credit_card.bean in a second
        // buffer, but bank.bean is the one being validated. Without an
        // overlay for credit_card, the bank balance assertion is validated
        // against the stale credit_card directives and appears to hold,
        // even though the user's actual edited state makes it wrong
        // (4950 expected, 4925 actual after the -75 edit).
        //
        // Scenario 1: overlay only bank (simulating #685's fix). Bank's
        // balance assertion still appears to hold because credit_card is
        // stale.
        let single_buffer_overlay = build_live_directive_overlay(
            &[(1, bank_parsed.directives.as_slice())],
            Some(&stale_full),
        )
        .expect("overlay should be built");

        let single_overlay_diagnostics = validation_errors_to_diagnostics(
            single_buffer_overlay,
            bank_on_disk,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let single_codes: Vec<_> = single_overlay_diagnostics.iter().map(get_code).collect();
        assert!(
            !single_codes.iter().any(|c| c == "E2001"),
            "Bug reproduction: with only the current file overlaid, the \
             credit_card buffer edit is invisible and the bank balance \
             appears to still hold. Got: {single_codes:?}"
        );

        // Scenario 2: overlay both buffers (the #760 fix). Now validation
        // sees the edited credit_card content, the balance assertion in
        // bank is checked against the actual in-buffer state of the whole
        // ledger, and E2001 is reported as expected.
        let multi_buffer_overlay = build_live_directive_overlay(
            &[
                (1, bank_parsed.directives.as_slice()),
                (2, credit_card_parsed_buffer.directives.as_slice()),
            ],
            Some(&stale_full),
        )
        .expect("overlay should be built");

        let multi_overlay_diagnostics = validation_errors_to_diagnostics(
            multi_buffer_overlay,
            bank_on_disk,
            ValidationOptions::default(),
            Some(1),
            None,
            PositionEncoding::Utf16,
        );
        let multi_codes: Vec<_> = multi_overlay_diagnostics.iter().map(get_code).collect();
        assert!(
            multi_codes.iter().any(|c| c == "E2001"),
            "Fix verification: with both files overlaid, bank balance \
             assertion (4950) should fail because credit_card was edited to \
             -75 in the buffer, making actual 4925. Got: {multi_codes:?}"
        );
    }

    /// End-to-end regression test for #685 through `all_diagnostics`.
    ///
    /// The other #685 regression test exercises
    /// `build_live_directive_overlay` and `validation_errors_to_diagnostics`
    /// directly, which pins the helper logic but does not pin the wiring
    /// inside `all_diagnostics`. A future refactor that moves or renames
    /// the overlay call (or adds a new caller that forgets it) could break
    /// the fix without tripping the direct tests. This test uses a real
    /// `LedgerState` backed by a tempdir file so the full
    /// `all_diagnostics` code path runs, catching integration-level
    /// regressions.
    #[test]
    fn test_all_diagnostics_applies_live_overlay_issue_685() {
        use std::fs;

        let on_disk = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5000 USD
"#;
        let buffer_unbalanced = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5001 USD
"#;

        // Write the balanced version to disk and build a real LedgerState
        // from it. This is the state the LSP would have at startup, before
        // any in-memory edits.
        let tempdir = tempfile::tempdir().expect("tempdir");
        let journal_path = tempdir.path().join("ledger.beancount");
        fs::write(&journal_path, on_disk).expect("write journal");

        let mut ledger_state = LedgerState::new();
        ledger_state
            .load(&journal_path)
            .expect("LedgerState::load should succeed on well-formed journal");

        // Find the file_id the loader assigned to this file. Mirrors the
        // logic in `main_loop::publish_diagnostics` at the call site.
        let canonical = journal_path.canonicalize().expect("canonicalize");
        let file_id = ledger_state
            .ledger()
            .expect("ledger loaded")
            .source_map
            .files()
            .iter()
            .find_map(|f| {
                f.path
                    .canonicalize()
                    .ok()
                    .filter(|p| *p == canonical)
                    .map(|_| f.id as u16)
            })
            .expect("file_id for loaded file");

        // Simulate a `didChange` with the unbalanced buffer content.
        // `all_diagnostics` parses the fresh text and should report E3001
        // because the overlay brings the buffer edits into the validation
        // directive list.
        let result = parse(buffer_unbalanced);
        assert!(
            result.errors.is_empty(),
            "buffer content should parse cleanly"
        );

        let diagnostics = all_diagnostics(
            &result,
            buffer_unbalanced,
            Some(&ledger_state),
            Some(file_id),
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let codes: Vec<_> = diagnostics.iter().map(get_code).collect();

        assert!(
            codes.iter().any(|c| c == "E3001"),
            "all_diagnostics should report the buffer's new imbalance (E3001) \
             even though LedgerState still holds the balanced on-disk \
             version. Got: {codes:?}"
        );

        // And the inverse: re-parsing the now-balanced buffer should clear
        // diagnostics, regardless of LedgerState's contents. (LedgerState
        // here still holds the balanced on-disk version, so this path is
        // symmetric with the unbalanced case — we're mainly asserting the
        // happy path still works after the overlay merge.)
        let result_clean = parse(on_disk);
        assert!(result_clean.errors.is_empty());
        let clean_diagnostics = all_diagnostics(
            &result_clean,
            on_disk,
            Some(&ledger_state),
            Some(file_id),
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let clean_error_count = clean_diagnostics
            .iter()
            .filter(|d| matches!(d.severity, Some(DiagnosticSeverity::ERROR)))
            .count();
        assert_eq!(
            clean_error_count,
            0,
            "balanced buffer should produce no ERROR diagnostics. Got: {:?}",
            clean_diagnostics.iter().map(get_code).collect::<Vec<_>>()
        );
    }

    /// #2936: the editor's diagnostics break a tie between files in
    /// beancount's breadth-first parse order, as `rledger check` does: the
    /// ranks come from the loaded ledger's source map
    /// (`rustledger_loader::source_lines_overlaid`). `main` includes `x`
    /// then `y`, and `x` includes `z`; each opens an account on line 2.
    /// bean-check 3.2.3 prints `(1 XXX, 1 YYY, 1 ZZZ, ...)`; the loader's
    /// depth-first file ids would give `XXX, ZZZ, YYY`.
    #[test]
    fn test_all_diagnostics_pad_ties_across_files_go_breadth_first() {
        let main_content = "include \"x.beancount\"\ninclude \"y.beancount\"\n\
            2024-01-01 open Assets:A\n2024-01-01 open Assets:Cash\n2024-01-01 open Equity:O\n\
            2024-02-01 * \"lot\"\n  Assets:A  10 STK {10 USD}\n  Assets:Cash  -100 USD\n\
            2024-02-02 * \"g\"\n  Assets:A:X  1 XXX\n  Assets:A:Y  1 YYY\n  Assets:A:Z  1 ZZZ\n\
            \x20 Equity:O  -1 XXX\n  Equity:O  -1 YYY\n  Equity:O  -1 ZZZ\n\
            2024-02-03 pad Assets:A Equity:O\n2024-02-10 balance Assets:A 11 STK\n";
        let tempdir = tempfile::tempdir().expect("tempdir");
        for (name, text) in [
            ("main.beancount", main_content),
            (
                "x.beancount",
                "include \"z.beancount\"\n2024-01-01 open Assets:A:X\n",
            ),
            ("y.beancount", "; y\n2024-01-01 open Assets:A:Y\n"),
            ("z.beancount", "; z\n2024-01-01 open Assets:A:Z\n"),
        ] {
            std::fs::write(tempdir.path().join(name), text).expect("write");
        }
        let mut ledger_state = LedgerState::new();
        ledger_state
            .load(&tempdir.path().join("main.beancount"))
            .expect("LedgerState::load should succeed");

        let main_result = parse(main_content);
        let diagnostics = all_diagnostics(
            &main_result,
            main_content,
            Some(&ledger_state),
            Some(0),
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let messages: Vec<&str> = diagnostics
            .iter()
            .filter(|d| get_code(d) == "E2005")
            .map(|d| d.message.as_str())
            .collect();
        assert_eq!(
            messages,
            ["Attempt to pad an entry with cost for balance: \
              (1 XXX, 1 YYY, 1 ZZZ, 10 STK {10 USD, 2024-02-01}) (2024-02-10)\n  \
              context: account: Assets:A"]
        );
    }

    /// #3038: the editor's ledger merges the options beancount merges
    /// across files in its breadth-first parse order, as `rledger` does:
    /// `LedgerState` loads through the loader, which merges them once.
    /// `main` includes `x` then `y`, and `x` includes `z`; bean-check 3.2.3
    /// gives `[MMM, XXX, YYY, ZZZ]`, depth first it was `[MMM, XXX, ZZZ,
    /// MMM, YYY]`. The top-level file's `USD` precision wins over `y`'s.
    #[test]
    fn test_ledger_state_merges_options_across_files_breadth_first() {
        let tempdir = tempfile::tempdir().expect("tempdir");
        for (name, text) in [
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
        ] {
            std::fs::write(tempdir.path().join(name), text).expect("write");
        }
        let mut ledger_state = LedgerState::new();
        ledger_state
            .load(&tempdir.path().join("main.beancount"))
            .expect("LedgerState::load should succeed");
        let ledger = ledger_state.ledger().expect("a loaded ledger");
        assert_eq!(
            ledger.options.operating_currency,
            ["MMM", "XXX", "YYY", "ZZZ"]
        );
        assert_eq!(ledger.options.display_precision.get("USD"), Some(&2));
    }

    /// End-to-end regression test for #760 through `all_diagnostics`.
    ///
    /// The direct helper test `test_multi_buffer_overlay_replaces_multiple_files_issue_760`
    /// exercises `build_live_directive_overlay` + `validation_errors_to_diagnostics`,
    /// but doesn't pin the integration point in `all_diagnostics` that
    /// consumes `other_buffer_overlays` and feeds them into the helper.
    /// This test uses a real `LedgerState` backed by a tempdir with two
    /// files (a main journal and an included credit-card file), verifies
    /// the baseline (no overlays → no error), then passes a fresh parse
    /// of an edited credit-card buffer as an `other_buffer_overlays` entry
    /// and confirms the edit is visible to validation of the main file.
    #[test]
    fn test_all_diagnostics_multi_buffer_overlay_issue_760() {
        use std::fs;

        // Main journal: opens, a paycheck, a balance assertion that depends
        // on the credit-card file, and an include directive.
        let main_content = r#"2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Income:Salary USD
2024-01-01 open Liabilities:Credit-Card USD

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary

2024-01-21 balance Assets:Bank:Checking 4950 USD

include "credit_card.beancount"
"#;

        // Credit-card file on disk: -50 USD, which makes the main balance
        // assertion (4950) hold.
        let credit_card_disk = r#"2024-01-20 * "Pay off credit card"
  Assets:Bank:Checking -50 USD
  Liabilities:Credit-Card
"#;

        // Credit-card file after the user edits the buffer to -75 USD
        // without saving. The main balance assertion should now fail
        // (expected 4950, actual 4925), but only if validation sees the
        // buffer edit.
        let credit_card_buffer = r#"2024-01-20 * "Pay off credit card"
  Assets:Bank:Checking -75 USD
  Liabilities:Credit-Card
"#;

        let tempdir = tempfile::tempdir().expect("tempdir");
        let main_path = tempdir.path().join("main.beancount");
        let credit_card_path = tempdir.path().join("credit_card.beancount");
        fs::write(&main_path, main_content).expect("write main");
        fs::write(&credit_card_path, credit_card_disk).expect("write credit_card");

        let mut ledger_state = LedgerState::new();
        ledger_state
            .load(&main_path)
            .expect("LedgerState::load should succeed");

        // Resolve file_ids for both files.
        let ledger = ledger_state.ledger().expect("ledger loaded");
        let main_canonical = main_path.canonicalize().expect("canonicalize main");
        let credit_card_canonical = credit_card_path
            .canonicalize()
            .expect("canonicalize credit_card");

        let main_file_id = ledger
            .source_map
            .files()
            .iter()
            .find_map(|f| {
                f.path
                    .canonicalize()
                    .ok()
                    .filter(|p| *p == main_canonical)
                    .map(|_| f.id as u16)
            })
            .expect("main file_id");
        let credit_card_file_id = ledger
            .source_map
            .files()
            .iter()
            .find_map(|f| {
                f.path
                    .canonicalize()
                    .ok()
                    .filter(|p| *p == credit_card_canonical)
                    .map(|_| f.id as u16)
            })
            .expect("credit_card file_id");

        // Simulate a didChange on the main file (unchanged). Without any
        // overlays for other buffers, validation uses the on-disk
        // credit-card content and the balance assertion holds.
        let main_result = parse(main_content);
        assert!(main_result.errors.is_empty(), "main should parse cleanly");

        let baseline = all_diagnostics(
            &main_result,
            main_content,
            Some(&ledger_state),
            Some(main_file_id),
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let baseline_codes: Vec<_> = baseline.iter().map(get_code).collect();
        assert!(
            !baseline_codes.iter().any(|c| c == "E2001"),
            "baseline: bank balance should hold with disk credit_card. Got: {baseline_codes:?}"
        );

        // Now simulate having the credit_card buffer open with the edited
        // content. Parse it and pass it as an other_buffer_overlays entry.
        // all_diagnostics should now report E2001 because the balance
        // assertion (4950) doesn't match the buffer-state actual (4925).
        let credit_card_buffer_parse = parse(credit_card_buffer);
        assert!(
            credit_card_buffer_parse.errors.is_empty(),
            "credit_card buffer should parse cleanly"
        );

        let with_overlay = all_diagnostics(
            &main_result,
            main_content,
            Some(&ledger_state),
            Some(main_file_id),
            None,
            &[(
                credit_card_file_id,
                credit_card_buffer_parse.directives.as_slice(),
            )],
            PositionEncoding::Utf16,
        );
        let with_overlay_codes: Vec<_> = with_overlay.iter().map(get_code).collect();
        assert!(
            with_overlay_codes.iter().any(|c| c == "E2001"),
            "Fix verification: with credit_card buffer overlaid, main's \
             balance assertion should fail (4950 expected, 4925 actual \
             after the -75 edit). Got: {with_overlay_codes:?}"
        );
    }

    // ====================================================================
    // Plugin execution in LSP diagnostics (Issue #793)
    // ====================================================================

    /// Test that native plugins (auto_accounts) run during LSP validation.
    /// Without auto_accounts, using an account without an explicit `open`
    /// produces E1001. With the plugin, opens are auto-generated.
    #[test]
    fn test_native_plugin_runs_in_lsp_diagnostics() {
        // File uses accounts without explicit opens — would fail without auto_accounts.
        let source = r#"plugin "auto_accounts"

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5000 USD
"#;
        let result = parse(source);
        assert!(result.errors.is_empty(), "Should have no parse errors");

        // all_diagnostics() now runs plugins in single-file mode, so
        // auto_accounts should auto-generate the missing opens.
        let diags = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let codes: Vec<_> = diags.iter().map(get_code).collect();

        assert!(
            !codes.iter().any(|c| c == "E1001"),
            "With auto_accounts plugin running, should NOT have E1001. Got: {codes:?}"
        );
    }

    /// Test that validation_errors_to_diagnostics with PluginContext
    /// actually transforms directives via native plugins.
    #[test]
    fn test_plugin_context_transforms_directives() {
        let source = r#"plugin "auto_accounts"

2024-01-15 * "Paycheck"
  Assets:Bank:Checking                    5000 USD
  Income:Salary                          -5000 USD
"#;
        let result = parse(source);
        assert!(result.errors.is_empty());

        // First: validate WITHOUT plugin context — should produce E1001
        let without_plugins = validation_errors_to_diagnostics(
            result.directives.clone(),
            source,
            ValidationOptions::default(),
            None,
            None,
            PositionEncoding::Utf16,
        );
        let without_codes: Vec<_> = without_plugins.iter().map(get_code).collect();
        assert!(
            without_codes.iter().any(|c| c == "E1001"),
            "Without plugins, should have E1001 for unopened accounts. Got: {without_codes:?}"
        );

        // Now: validate WITH plugin context — auto_accounts should fix E1001
        let plugins = vec![Plugin {
            name: "auto_accounts".to_string(),
            config: None,
            span: Span::ZERO,
            file_id: 0,
            force_python: false,
        }];
        let file_options = LoaderOptions::new();
        let mut source_map = SourceMap::new();
        source_map.add_file(std::path::PathBuf::from("<test>"), SourceText::from(source));
        let ctx = PluginContext {
            plugins: &plugins,
            file_options: &file_options,
            source_map: &source_map,
        };
        let with_plugins = validation_errors_to_diagnostics(
            result.directives.clone(),
            source,
            ValidationOptions::default(),
            None,
            Some(&ctx),
            PositionEncoding::Utf16,
        );
        let with_codes: Vec<_> = with_plugins.iter().map(get_code).collect();
        assert!(
            !with_codes.iter().any(|c| c == "E1001"),
            "With auto_accounts plugin, should NOT have E1001. Got: {with_codes:?}"
        );
    }

    /// Regression test for issue #793: effective_date plugin must prevent
    /// false balance errors in LSP diagnostics.
    ///
    /// The scenario: a transaction with `effective_date` metadata on a posting
    /// defers that posting to a later date. Without the plugin running,
    /// an intermediate balance assertion sees the debit and fails.
    /// With the plugin, the posting is split into a holding pattern and
    /// the balance assertion passes.
    #[test]
    fn test_effective_date_plugin_prevents_false_balance_error_issue_793() {
        // This is the exact reproduction case from issue #793.
        // The effective_date plugin config maps Assets postings through
        // Equity:Transfer as a holding account.
        let source = concat!(
            "option \"operating_currency\" \"USD\"\n",
            "\n",
            "plugin \"beancount_reds_plugins.effective_date.effective_date\" \"{\n",
            " 'Assets':   {'earlier': 'Equity:Transfer', 'later': 'Equity:Transfer'},\n",
            " }\"\n",
            "\n",
            "2024-01-01 open Assets:Bank\n",
            "2024-01-01 open Equity:Transfer\n",
            "2024-01-01 open Expenses:Food\n",
            "2024-01-01 open Income:Employment\n",
            "\n",
            "2024-02-01 * \"Salary\"\n",
            "  Assets:Bank                             1000 USD\n",
            "  Income:Employment\n",
            "\n",
            "2024-02-02 balance Assets:Bank  1000 USD\n",
            "\n",
            "2024-02-03 * \"Delayed food purchase\"\n",
            "  Expenses:Food                            100 USD\n",
            "  Assets:Bank                             -100 USD\n",
            "    effective_date: 2024-03-01\n",
            "\n",
            "2024-02-04 balance Assets:Bank  1000 USD\n",
            "2024-03-02 balance Assets:Bank   900 USD\n",
        );

        let result = parse(source);
        assert!(result.errors.is_empty(), "Should have no parse errors");

        // Use all_diagnostics (single-file mode) — this should run the
        // effective_date plugin and NOT produce a false E2001 for the
        // 2024-02-04 balance assertion.
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let codes: Vec<_> = diagnostics.iter().map(get_code).collect();

        // The key assertion: no E2001 balance error at 2024-02-04.
        // Without the plugin, validation would see -100 USD on Assets:Bank
        // at 2024-02-03 and the 2024-02-04 balance of 1000 USD would fail.
        let balance_errors: Vec<_> = diagnostics
            .iter()
            .filter(|d| get_code(d) == "E2001")
            .collect();
        assert!(
            balance_errors.is_empty(),
            "Issue #793 regression: effective_date plugin should prevent false \
             balance errors. Got E2001 diagnostics: {balance_errors:?}\n\
             All codes: {codes:?}"
        );
    }

    /// Test that non-native plugins emit an info diagnostic in the LSP.
    #[test]
    fn test_non_native_plugin_emits_info_diagnostic() {
        let source = r#"plugin "some.python.plugin"

2024-01-01 open Assets:Cash USD
"#;
        let result = parse(source);
        assert!(result.errors.is_empty());

        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );

        // Should have an E8006 info diagnostic about the non-native plugin
        let info_diags: Vec<_> = diagnostics
            .iter()
            .filter(|d| get_code(d) == "E8006")
            .collect();
        assert!(
            !info_diags.is_empty(),
            "Should emit E8006 info for non-native plugin. Got: {:?}",
            diagnostics.iter().map(get_code).collect::<Vec<_>>()
        );
        assert_eq!(
            info_diags[0].severity,
            Some(DiagnosticSeverity::INFORMATION),
            "E8006 should be INFORMATION severity"
        );
        assert!(
            info_diags[0].message.contains("some.python.plugin"),
            "E8006 message should name the plugin"
        );
        assert!(
            info_diags[0].message.contains("skipped"),
            "E8006 message should say the plugin is skipped"
        );
    }

    /// Test that native plugins do NOT emit an info diagnostic.
    #[test]
    fn test_native_plugin_no_info_diagnostic() {
        let source = r#"plugin "auto_accounts"

2024-01-15 * "Test"
  Assets:Cash   100 USD
  Income:Salary
"#;
        let result = parse(source);
        assert!(result.errors.is_empty());

        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let info_diags: Vec<_> = diagnostics
            .iter()
            .filter(|d| get_code(d) == "E8006")
            .collect();
        assert!(
            info_diags.is_empty(),
            "Native plugins should NOT emit E8006 info diagnostic. Got: {info_diags:?}"
        );
    }

    /// Every shape of plugin reference, in the LSP (#2486). Built with the
    /// CLI, Cargo feature unification compiles the WASM and Python runtimes
    /// into the LSP, which then ran these plugins on every reload; the LSP
    /// now skips them in every build, and E8006 says so only for references
    /// that really are WASM or Python. A name that is neither -- a typo of a
    /// native plugin -- is still E8001, not a "skipped Python plugin".
    /// `cargo test --workspace --all-features` runs this with both runtimes
    /// compiled in; `cargo test -p rustledger-lsp` without them.
    ///
    /// Resolving any of the WASM/Python references reports an error in any
    /// build (a load failure with the runtime, a missing-feature error
    /// without), so "E8006 and nothing else" means it was never touched. The
    /// names are relative or `/`-separated so no Windows path needs quoting.
    #[test]
    fn plugin_reference_shapes_in_the_lsp_2486() {
        const WASM: &[&str] = &["bad.wasm", "missing.wasm", "/nonexistent/dir/plug.wasm"];
        const PYTHON: &[&str] = &[
            "missing.py",
            "/nonexistent/dir/plug.py",
            "./plugins/myplug",
            "pkg.module",
            "python:auto_accounts",
            "python:some_mod",
        ];
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("bad.wasm"), b"not a wasm module").unwrap();
        let mut source = String::from("plugin \"auto_accounts\"\nplugin \"autoaccounts\"\n");
        for name in WASM.iter().chain(PYTHON) {
            source.push_str(&format!("plugin \"{name}\"\n"));
        }
        // No `open`: auto_accounts, a native plugin, must still run.
        source.push_str("\n2024-01-15 * \"t\"\n  Assets:Cash  1 USD\n  Income:Gift\n");
        let result = parse(&source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);

        let diagnostics = all_diagnostics(
            &result,
            &source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let mut skipped: Vec<String> = diagnostics
            .iter()
            .filter(|d| get_code(d) == "E8006")
            .map(|d| d.message.clone())
            .collect();
        skipped.sort();
        let mut want: Vec<String> = WASM
            .iter()
            .map(|n| (n, "WASM"))
            .chain(PYTHON.iter().map(|n| (n, "Python")))
            .map(|(n, k)| {
                format!(
                    "Plugin \"{n}\" is a {k} plugin — skipped in LSP, validation may differ from `rledger check`"
                )
            })
            .collect();
        want.sort();
        assert_eq!(
            skipped, want,
            "exactly the WASM/Python references get E8006"
        );

        let others: Vec<_> = diagnostics
            .iter()
            .filter(|d| get_code(d) != "E8006")
            .map(|d| (get_code(d), d.message.clone()))
            .collect();
        assert_eq!(
            others,
            [(
                "E8001".to_string(),
                "Plugin not found: \"autoaccounts\"".to_string()
            )],
            "only the typo is an error; nothing skipped was resolved or run, \
             and auto_accounts ran (no E1001)"
        );
        // On the typo's own `plugin` line, not the top of the file (#3624).
        let typo = diagnostics
            .iter()
            .find(|d| get_code(d) == "E8001")
            .expect("E8001");
        assert_eq!(
            (typo.range.start.line, typo.range.end.line),
            (1, 1),
            "{typo:?}"
        );

        // The journal load (`LedgerState::load`) uses the same options.
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, &source).unwrap();
        let mut state = crate::ledger_state::LedgerState::new();
        state.load(&path).expect("load");
        let plugin_errors: Vec<_> = state
            .ledger()
            .expect("ledger")
            .errors
            .iter()
            .filter(|e| e.phase == "plugin")
            .map(|e| (e.code.clone(), e.message.clone()))
            .collect();
        assert_eq!(
            plugin_errors,
            [(
                "E8001".to_string(),
                "Plugin not found: \"autoaccounts\"".to_string()
            )],
            "the journal load must skip them too"
        );
    }

    /// Test that plugin errors are converted to LSP diagnostics.
    #[test]
    fn test_plugin_errors_become_diagnostics() {
        // document_discovery plugin with a non-existent documents directory
        // should produce a plugin error (or at least not crash).
        let source = r#"option "documents" "/nonexistent/path/to/docs"
plugin "auto_accounts"

2024-01-15 * "Test"
  Assets:Cash   100 USD
  Income:Salary
"#;
        let result = parse(source);
        assert!(result.errors.is_empty());

        // This exercises the plugin execution path. Even if no errors are
        // produced (document_discovery is lenient), the code path is covered.
        let diagnostics = all_diagnostics(
            &result,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );

        // auto_accounts should still work — no E1001
        let codes: Vec<_> = diagnostics.iter().map(get_code).collect();
        assert!(
            !codes.iter().any(|c| c == "E1001"),
            "auto_accounts should still auto-generate opens. Got: {codes:?}"
        );
    }

    /// `option "documents"` runs document discovery, as `rledger check` runs
    /// it, with or without a `plugin` line, its relative directory resolved
    /// next to the buffer's file. The LSP ran it only beside a `plugin` line,
    /// and then resolved the directory next to a stand-in path in `/tmp`, so
    /// a document filed under an account no directive names went unreported
    /// (found by the cross-surface drift guard,
    /// `rustledger-surface-parity-tests`).
    #[test]
    fn test_document_discovery_runs_as_check_runs_it() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("docs/Expenses/Gone")).unwrap();
        std::fs::write(
            dir.path().join("docs/Expenses/Gone/2024-01-01.bill.pdf"),
            "x",
        )
        .unwrap();
        let path = dir.path().join("ledger.beancount");
        for plugin in ["", "plugin \"beancount.plugins.leafonly\"\n"] {
            let source =
                format!("option \"documents\" \"docs\"\n{plugin}2024-01-01 open Assets:Bank\n");
            std::fs::write(&path, &source).unwrap();
            let result = parse(&source);
            let diagnostics = all_diagnostics(
                &result,
                &source,
                None,
                None,
                Some(&path),
                &[],
                PositionEncoding::Utf16,
            );
            let found: Vec<(String, &str)> = diagnostics
                .iter()
                .map(|d| (get_code(d), d.message.as_str()))
                .collect();
            let expected = format!(
                "1 document(s) reference unknown account 'Expenses:Gone' and were skipped \
                 (no directive names that account): {}",
                // Joined by component, so the separators are the platform's.
                dir.path()
                    .join("docs")
                    .join("Expenses")
                    .join("Gone")
                    .join("2024-01-01.bill.pdf")
                    .display()
            );
            assert_eq!(
                found,
                [("PLUGIN".to_string(), expected.as_str())],
                "with {plugin:?}"
            );
        }
    }

    /// Companion to the multi-file case: the SINGLE-FILE site, reached when
    /// no ledger is loaded, must classify option warnings the same way.
    ///
    /// This is the second of the two sites. They are ~200 lines apart and
    /// each has its own copy of the `Diagnostic` literal, which is how they
    /// came to disagree with `rledger check` independently.
    #[test]
    fn single_file_option_warnings_carry_the_same_severity() {
        // E7001, an error: an option that does not exist.
        let src = "option \"nonsense_option\" \"x\"\n2024-01-01 open Assets:Cash\n";
        let parsed = parse(src);
        let diags = all_diagnostics(&parsed, src, None, None, None, &[], PositionEncoding::Utf16);
        let e7001 = diags
            .iter()
            .find(|d| matches!(&d.code, Some(lsp_types::NumberOrString::String(c)) if c == "E7001"))
            .expect("fixture must produce E7001");
        assert_eq!(
            e7001.severity,
            Some(DiagnosticSeverity::ERROR),
            "E7001 is an error to `rledger check`"
        );

        // E7003, a warning: a non-repeatable option set twice. `bean-check`
        // takes the last value and exits 0, and so does `rledger check`.
        let src =
            "option \"title\" \"one\"\noption \"title\" \"two\"\n2024-01-01 open Assets:Cash\n";
        let parsed = parse(src);
        let diags = all_diagnostics(&parsed, src, None, None, None, &[], PositionEncoding::Utf16);
        let e7003 = diags
            .iter()
            .find(|d| matches!(&d.code, Some(lsp_types::NumberOrString::String(c)) if c == "E7003"))
            .expect("fixture must produce E7003");
        assert_eq!(
            e7003.severity,
            Some(DiagnosticSeverity::WARNING),
            "E7003 is a warning to `rledger check`, which exits 0 on it (#1546)"
        );
    }

    /// #2291: option warnings must carry the severity `rledger check` gives
    /// them, not a hardcoded ERROR.
    ///
    /// Covers the MULTI-FILE site. There are two places that publish option
    /// warnings and they are far apart in this file; fixing one and leaving
    /// the other would have left every included-file ledger still painting
    /// `E7009` red, which is the exact ledger the code is about.
    #[test]
    fn option_warnings_carry_the_severity_check_gives_them() {
        let dir = tempfile::tempdir().expect("tempdir");
        let main = dir.path().join("main.beancount");
        // `title` in the include is ignored (E7009, a warning); the bogus
        // option is E7001, an error.
        std::fs::write(
            dir.path().join("a.beancount"),
            "option \"title\" \"sub\"\n2024-01-01 open Assets:A\n",
        )
        .expect("write a");
        std::fs::write(
            &main,
            "option \"title\" \"root\"\noption \"nonsense_option\" \"x\"\ninclude \"a.beancount\"\n",
        )
        .expect("write main");

        let mut ls = LedgerState::new();
        ls.load(&main).expect("load multi-file ledger");
        let files: Vec<(u16, SourceText)> = ls
            .ledger()
            .expect("ledger loaded")
            .source_map
            .files()
            .iter()
            .map(|f| (f.id as u16, f.source.clone()))
            .collect();
        let parses: Vec<ParseResult> = files.iter().map(|(_, s)| parse(s)).collect();
        let targets: Vec<FileDiagTarget<'_>> = files
            .iter()
            .zip(&parses)
            .map(|((fid, src), p)| FileDiagTarget {
                file_id: *fid,
                source: src,
                parse: p,
            })
            .collect();

        let per_file = ledger_diagnostics_multi(&ls, &[], &targets, PositionEncoding::Utf16);

        let severity_of = |code: &str| {
            per_file
                .iter()
                .flatten()
                .find(
                    |d| matches!(&d.code, Some(lsp_types::NumberOrString::String(s)) if s == code),
                )
                .unwrap_or_else(|| {
                    panic!(
                        "no {code} diagnostic; the fixture no longer produces it. got {:?}",
                        per_file
                            .iter()
                            .flatten()
                            .filter_map(|d| d.code.clone())
                            .collect::<Vec<_>>()
                    )
                })
                .severity
        };

        assert_eq!(
            severity_of("E7009"),
            Some(DiagnosticSeverity::WARNING),
            "E7009 is a warning to `rledger check`, which exits 0 on it"
        );
        assert_eq!(
            severity_of("E7001"),
            Some(DiagnosticSeverity::ERROR),
            "E7001 is an error to `rledger check`, which exits non-zero on it"
        );
    }

    /// #1799 regression: `ledger_diagnostics_multi` must run the whole-ledger
    /// book+validate EXACTLY ONCE regardless of how many files it emits
    /// diagnostics for. The pre-fix cross-file path called `all_diagnostics`
    /// (which re-validated the entire ledger) once per file — O(files)
    /// validations per keystroke — starving the LSP main loop and timing out
    /// completions on large multi-file ledgers.
    #[test]
    fn ledger_diagnostics_multi_validates_once_for_all_files() {
        let dir = tempfile::tempdir().expect("tempdir");
        let main = dir.path().join("main.beancount");
        std::fs::write(dir.path().join("a.beancount"), "2024-01-01 open Assets:A\n")
            .expect("write a");
        std::fs::write(dir.path().join("b.beancount"), "2024-01-01 open Assets:B\n")
            .expect("write b");
        std::fs::write(
            &main,
            "include \"a.beancount\"\ninclude \"b.beancount\"\n2024-01-02 open Assets:C\n",
        )
        .expect("write main");

        let mut ls = LedgerState::new();
        ls.load(&main).expect("load multi-file ledger");
        let files: Vec<(u16, SourceText)> = ls
            .ledger()
            .expect("ledger loaded")
            .source_map
            .files()
            .iter()
            .map(|f| (f.id as u16, f.source.clone()))
            .collect();
        assert!(
            files.len() >= 3,
            "fixture must be a multi-file ledger, got {} files",
            files.len()
        );

        let parses: Vec<ParseResult> = files.iter().map(|(_, s)| parse(s)).collect();
        let targets: Vec<FileDiagTarget<'_>> = files
            .iter()
            .zip(&parses)
            .map(|((fid, src), p)| FileDiagTarget {
                file_id: *fid,
                source: src,
                parse: p,
            })
            .collect();

        // Measure validation runs on THIS thread across the call (thread-local
        // counter, so parallel tests don't interfere).
        let before = LEDGER_VALIDATION_RUNS.with(std::cell::Cell::get);
        let per_file = ledger_diagnostics_multi(&ls, &[], &targets, PositionEncoding::Utf16);
        let after = LEDGER_VALIDATION_RUNS.with(std::cell::Cell::get);

        assert_eq!(
            per_file.len(),
            targets.len(),
            "one diagnostic set per target file"
        );
        assert_eq!(
            after - before,
            1,
            "must run exactly ONE whole-ledger validation for {} files (#1799), ran {}",
            targets.len(),
            after - before
        );

        // ...and ZERO validations when every target fails `validation_would_run`
        // (here: all targets exceed the size cap; a parse error no longer stops
        // validation, #2949), since the result would be discarded anyway
        // (Copilot review).
        let bad_source: SourceText = "; padding\n"
            .repeat(MAX_VALIDATION_FILE_SIZE / 10 + 1)
            .into();
        assert!(
            bad_source.len() > MAX_VALIDATION_FILE_SIZE,
            "fixture must be too large"
        );
        let bad_parse = parse(&bad_source);
        let bad_targets: Vec<FileDiagTarget<'_>> = files
            .iter()
            .map(|(fid, _)| FileDiagTarget {
                file_id: *fid,
                source: &bad_source,
                parse: &bad_parse,
            })
            .collect();
        let before = LEDGER_VALIDATION_RUNS.with(std::cell::Cell::get);
        let _ = ledger_diagnostics_multi(&ls, &[], &bad_targets, PositionEncoding::Utf16);
        let after = LEDGER_VALIDATION_RUNS.with(std::cell::Cell::get);
        assert_eq!(
            after - before,
            0,
            "no target can use validation (all are too large), so it must not run"
        );
    }

    /// A parse error in the CURRENT file does not stop the whole-ledger
    /// validation of it (#2949): what parsed in the buffer is validated, as
    /// `rledger check` validates a file with a parse error, so the buffer's
    /// unbalanced transaction is reported beside its parse error. (Which view
    /// the OTHER files are validated against is `MainLoopState`'s rule, tested
    /// there.)
    #[test]
    fn current_parse_error_still_validates_the_ledger() {
        let dir = tempfile::tempdir().expect("tempdir");
        let main = dir.path().join("main.beancount");
        // b (unopened) uses accounts with no explicit `open`; auto_accounts
        // (declared in main) must synthesize the opens so there's no E1001.
        std::fs::write(
            dir.path().join("b.beancount"),
            "2024-01-02 * \"x\"\n  Assets:New  10 USD\n  Equity:Opening-Balances  -10 USD\n",
        )
        .expect("write b");
        std::fs::write(&main, "plugin \"auto_accounts\"\ninclude \"b.beancount\"\n")
            .expect("write main");

        let mut ls = LedgerState::new();
        ls.load(&main).expect("load ledger");

        // The current file (main, id 0), edited: a line that does not parse,
        // and an unbalanced transaction after it.
        let main_source = "plugin \"auto_accounts\"\ninclude \"b.beancount\"\ngarbage\n\
                           2024-01-03 * \"y\"\n  Assets:New  5 USD\n  \
                           Equity:Opening-Balances  -4 USD\n";
        let main_parse = parse(main_source);
        assert!(!main_parse.errors.is_empty(), "fixture must be broken");

        let targets = [FileDiagTarget {
            file_id: 0,
            source: main_source,
            parse: &main_parse,
        }];
        let per_file = ledger_diagnostics_multi(
            &ls,
            &[(0u16, &main_parse)],
            &targets,
            PositionEncoding::Utf16,
        );

        let main_codes: Vec<_> = per_file[0].iter().map(get_code).collect();
        assert!(
            main_codes.iter().any(|c| c.starts_with('P')),
            "the parse error is reported: {main_codes:?}"
        );
        assert!(
            main_codes.iter().any(|c| c == "E3001"),
            "the unbalanced transaction after it is validated: {main_codes:?}"
        );
        assert!(
            !main_codes.iter().any(|c| c == "E1001"),
            "auto_accounts, declared in the buffer, opens its accounts: {main_codes:?}"
        );
    }

    /// A booking failure must reach the editor as the SAME diagnostic
    /// `rledger check` prints, not as something a validator re-derived from
    /// the half-booked transaction (#1863).
    ///
    /// `check` books before Late validation and drops failed transactions, so
    /// it reports "the posting amount cannot be computed". The LSP collapses
    /// Early+Late into one pass and therefore still validates the failed
    /// transaction; before this fix the balance validator judged its
    /// un-interpolated postings and reported "does not balance: residual 1e29
    /// USD" — pointing the user at an imbalance that would vanish once the
    /// real error was fixed.
    #[test]
    fn booking_failures_reach_the_editor_with_checks_wording() {
        let src = "2024-01-01 open Assets:Stock\n\
                   2024-01-01 open Assets:Cash\n\
                   2024-02-01 * \"x\"\n\
                  \x20 Assets:Stock  10000000000000000 HOOL {10000000000000.00 USD}\n\
                  \x20 Assets:Cash\n";
        let parsed = rustledger_parser::parse(src);
        let diags = all_diagnostics(&parsed, src, None, None, None, &[], PositionEncoding::Utf16);

        assert_eq!(diags.len(), 1, "exactly one diagnostic: {diags:?}");
        let d = &diags[0];
        assert!(
            d.message.contains("cannot be computed"),
            "must be the booking failure `check` reports: {}",
            d.message
        );
        assert!(
            !d.message.contains("does not balance"),
            "must NOT re-derive a balance error from the unfilled postings: {}",
            d.message
        );
    }

    /// #2386: the editor books with the ledger's `option "booking_method"`,
    /// as `rledger check` does, not a hardcoded STRICT.
    ///
    /// Each ledger books cleanly under its global method and fails under
    /// STRICT: NONE opens a new lot for a sale at a cost no lot has, and FIFO
    /// resolves a `{}` sale that STRICT finds ambiguous. The STRICT engine
    /// reported both as booking errors `check` does not give.
    #[test]
    fn booking_uses_the_ledgers_global_booking_method() {
        const LEDGER: &str = "2024-01-01 open Assets:Stock\n\
                              2024-01-01 open Assets:Cash\n\
                              2024-01-02 * \"buy\"\n\
                             \x20 Assets:Stock  5 X {100 USD}\n\
                             \x20 Assets:Cash  -500 USD\n\
                              2024-01-03 * \"buy\"\n\
                             \x20 Assets:Stock  5 X {120 USD}\n\
                             \x20 Assets:Cash  -600 USD\n";
        for (method, sale) in [
            (
                "NONE",
                "  Assets:Stock  -2 X {90 USD}\n  Assets:Cash  180 USD\n",
            ),
            ("FIFO", "  Assets:Stock  -2 X {}\n  Assets:Cash  200 USD\n"),
        ] {
            let body = format!("{LEDGER}2024-01-04 * \"sell\"\n{sale}");
            // Precondition: the same ledger does NOT book under STRICT, so the
            // assertion below is about the method and not a ledger that books
            // under anything.
            let strict = rustledger_parser::parse(&body);
            let strict_diags = all_diagnostics(
                &strict,
                &body,
                None,
                None,
                None,
                &[],
                PositionEncoding::Utf16,
            );
            assert!(
                !strict_diags.is_empty(),
                "{method}: the sale must fail under STRICT"
            );

            let src = format!("option \"booking_method\" \"{method}\"\n{body}");
            let parsed = rustledger_parser::parse(&src);
            let diags = all_diagnostics(
                &parsed,
                &src,
                None,
                None,
                None,
                &[],
                PositionEncoding::Utf16,
            );
            assert!(
                diags.is_empty(),
                "{method}: must book under the global method: {diags:?}"
            );
        }
    }

    /// The experimental `use_total_cost_lot_matching` (beancount#1055, #3008):
    /// the editor books a total-only sale as `rledger check` does. The
    /// ledger's sale states its basis to the cent, which no lot is booked at:
    /// with the option both are clean; off or unset, both report the same
    /// `E4001` on the same line. `check` here is `rustledger_loader::load`,
    /// the pipeline `rledger check` runs.
    #[test]
    fn booking_uses_total_cost_lot_matching_as_check_does() {
        use std::io::Write as _;

        const LEDGER: &str = "2015-01-01 open Assets:Account1\n\
                              2015-01-01 open Assets:Other\n\
                              2015-10-01 * \"Dividend reinvestment\"\n\
                             \x20 Assets:Account1      1.234 HOOL {{123.45 USD}}\n\
                             \x20 Assets:Other       -123.45 USD\n\
                              2015-10-02 * \"Sell one share\"\n\
                             \x20 Assets:Account1         -1 HOOL {{100.04 USD}}\n\
                             \x20 Assets:Other        100.04 USD\n";
        let lsp = |src: &str| -> Vec<(String, u32)> {
            let parsed = rustledger_parser::parse(src);
            let mut found: Vec<(String, u32)> =
                all_diagnostics(&parsed, src, None, None, None, &[], PositionEncoding::Utf16)
                    .into_iter()
                    .map(|d| {
                        let code = match d.code {
                            Some(lsp_types::NumberOrString::String(s)) => s,
                            Some(lsp_types::NumberOrString::Number(n)) => n.to_string(),
                            None => String::new(),
                        };
                        (code, d.range.start.line + 1)
                    })
                    .collect();
            found.sort();
            found
        };
        let check = |src: &str| -> Vec<(String, u32)> {
            let mut f = tempfile::Builder::new()
                .suffix(".beancount")
                .tempfile()
                .expect("tempfile");
            f.write_all(src.as_bytes()).expect("write");
            let ledger = rustledger_loader::load(f.path(), &LoadOptions::default()).expect("load");
            let mut found: Vec<(String, u32)> = ledger
                .errors
                .iter()
                .map(|e| {
                    let line = e.location.as_ref().map_or(0, |l| l.line);
                    (e.code.clone(), u32::try_from(line).expect("a line"))
                })
                .collect();
            found.sort();
            found
        };
        for (option, expected) in [
            ("option \"use_total_cost_lot_matching\" \"TRUE\"\n", vec![]),
            (
                "option \"use_total_cost_lot_matching\" \"FALSE\"\n",
                vec![("E4001".to_string(), 8)],
            ),
            ("", vec![("E4001".to_string(), 7)]),
        ] {
            let src = format!("{option}{LEDGER}");
            assert_eq!(check(&src), expected, "check, {option:?}");
            assert_eq!(lsp(&src), expected, "LSP, {option:?}");
        }
    }

    /// The complement: an overflow must not silence a transaction that IS
    /// genuinely unbalanced, and must not fire on one that balances.
    #[test]
    fn overflow_handling_does_not_disturb_ordinary_balance_checking() {
        for (src, want) in [
            (
                "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n2024-02-01 * \"x\"\n  Assets:A   10.00 USD\n  Assets:B  -10.00 USD\n",
                None,
            ),
            (
                "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n2024-02-01 * \"x\"\n  Assets:A   10.00 USD\n  Assets:B   -7.00 USD\n",
                Some("residual 3.00 USD"),
            ),
        ] {
            let parsed = rustledger_parser::parse(src);
            let diags =
                all_diagnostics(&parsed, src, None, None, None, &[], PositionEncoding::Utf16);
            match want {
                None => assert!(diags.is_empty(), "balanced ledger must be clean: {diags:?}"),
                Some(needle) => assert!(
                    diags.iter().any(|d| d.message.contains(needle)),
                    "expected {needle:?} in {diags:?}"
                ),
            }
        }
    }

    /// #2510: an interpolation failure gets the code, message and position
    /// `rledger check` gives it (`BOOK`), not E3001 ("transaction does not
    /// balance"), for every interpolation failure a ledger can reach. Each
    /// file is loaded through the loader, which is what `check` reports, and
    /// the LSP diagnostic is compared against that error field by field.
    #[test]
    fn interpolation_failures_match_check_code_message_and_line() {
        let head = "2024-01-01 open Assets:Cash\n2024-01-01 open Expenses:Food\n\
                    2024-01-01 open Assets:Stock\n2024-01-01 open Assets:Eur\n";
        let cases = [
            // CannotInferCurrency: the issue's case.
            (
                "cannot infer currency",
                "2024-01-15 * \"Lunch\"\n  Expenses:Food   12.50\n  Assets:Cash\n",
            ),
            // (MultipleMissing for elided postings is the validator's E3002
            // on both surfaces since #2998:
            // `ambiguous_elision_is_one_e3002_as_check_gives`.)
            // UnsolvableUnits
            (
                "cannot interpolate the units",
                "2024-01-15 * \"x\"\n  Assets:Stock  AAPL {{100 USD}}\n  Assets:Cash  -100 USD\n",
            ),
            // AmbiguousBarePriceCurrency
            (
                "cannot tell which currency",
                "2024-01-15 * \"x\"\n  Assets:Stock  10 AAPL @\n  Assets:Cash  -100 USD\n  Assets:Eur  -10 EUR\n",
            ),
            // NegativeInferredPrice
            (
                "negative price",
                "2024-01-15 * \"x\"\n  Assets:Stock  10 AAPL @\n  Assets:Cash  100 USD\n",
            ),
            // NegativeInferredCost
            (
                "negative cost",
                "2024-01-15 * \"x\"\n  Assets:Stock  10 AAPL {}\n  Assets:Cash  100 USD\n",
            ),
            // AmbiguousInferredCostCurrency
            (
                "cannot infer the cost currency",
                "2024-01-15 * \"x\"\n  Assets:Stock  10 AAPL {}\n  Assets:Cash  -100 USD\n  Assets:Eur  -10 EUR\n",
            ),
        ];
        for (needle, body) in cases {
            let source = format!("{head}{body}");
            let dir = tempfile::tempdir().expect("temp dir");
            let path = dir.path().join("main.beancount");
            std::fs::write(&path, &source).unwrap();
            let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
                .expect("load");
            let check: Vec<_> = ledger.errors.iter().filter(|e| e.code == "BOOK").collect();
            assert_eq!(
                check.len(),
                1,
                "{needle}: check must give one BOOK error: {:?}",
                ledger.errors
            );
            let check = check[0];
            assert!(
                check.message.contains(needle),
                "{needle}: {}",
                check.message
            );

            let parsed = parse(&source);
            let diags = all_diagnostics(
                &parsed,
                &source,
                None,
                None,
                None,
                &[],
                PositionEncoding::Utf16,
            );
            let codes: Vec<_> = diags.iter().map(get_code).collect();
            assert!(
                !codes.iter().any(|c| c == "E3001"),
                "{needle}: no E3001: {diags:?}"
            );
            let book: Vec<_> = diags.iter().filter(|d| get_code(d) == "BOOK").collect();
            assert_eq!(book.len(), 1, "{needle}: one BOOK diagnostic: {diags:?}");
            assert_eq!(
                book[0].message, check.message,
                "{needle}: same message as check"
            );
            let line = check.location.as_ref().expect("check locates it").line;
            assert_eq!(
                book[0].range.start.line as usize + 1,
                line,
                "{needle}: same line as check"
            );
        }
    }

    /// #2998: two elided postings are one E3002 in the editor as in `check`,
    /// on the posting beancount 3.2.3 names (the last fully elided one), with
    /// no `BOOK` "interpolation failed" restating it.
    #[test]
    fn ambiguous_elision_is_one_e3002_as_check_gives() {
        let source = "2024-01-01 open Assets:Cash\n2024-01-01 open Expenses:Food\n\
                      2024-01-01 open Assets:Eur\n\
                      2024-01-15 * \"x\"\n  Expenses:Food  12.50 USD\n  Assets:Cash\n  Assets:Eur\n";
        let dir = tempfile::tempdir().expect("temp dir");
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, source).unwrap();
        let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
            .expect("load");
        let check: Vec<_> = ledger
            .errors
            .iter()
            .map(|e| (e.code.as_str(), e.location.as_ref().map(|l| l.line)))
            .collect();
        assert_eq!(check, vec![("E3002", Some(7))], "{:?}", ledger.errors);

        let parsed = parse(source);
        let diags = all_diagnostics(
            &parsed,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let editor: Vec<_> = diags
            .iter()
            .map(|d| (get_code(d), d.range.start.line as usize + 1))
            .collect();
        assert_eq!(editor, vec![("E3002".to_string(), 7)], "{diags:?}");
    }

    /// #2626: a regular plugin does not see a transaction booking refused,
    /// in the LSP as in `rledger check`. `check` sets the transaction aside
    /// before its regular plugins run; the LSP ran them over it, so
    /// `leafonly` reported the parent account the refused transaction posts
    /// to, a diagnostic `check` never gives. The whole diagnostic set (code
    /// and message) is compared against what the loader reports for the file.
    #[test]
    fn regular_plugins_skip_transactions_booking_refused_as_check_does() {
        let source = "plugin \"beancount.plugins.leafonly\"\n\
                      2024-01-01 open Assets:Cash\n\
                      2024-01-01 open Assets:Stock\n\
                      2024-01-01 open Assets:Stock:Sub\n\
                      2024-01-02 * \"no currency to infer\"\n  \
                      Assets:Stock  12.50\n  Assets:Cash\n";
        let dir = tempfile::tempdir().expect("temp dir");
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, source).unwrap();
        let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
            .expect("load");
        let mut check: Vec<(String, String)> = ledger
            .errors
            .iter()
            .map(|e| (e.code.clone(), e.message.clone()))
            .collect();
        check.sort();
        assert!(
            check.iter().any(|(code, _)| code == "BOOK"),
            "booking must refuse the transaction: {check:?}"
        );
        assert!(
            !check.iter().any(|(_, m)| m.contains("Non-leaf")),
            "check runs no regular plugin over the refused transaction: {check:?}"
        );

        let parsed = parse(source);
        let diags = all_diagnostics(
            &parsed,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let mut lsp: Vec<(String, String)> = diags
            .iter()
            .map(|d| (get_code(d), d.message.clone()))
            .collect();
        lsp.sort();
        assert_eq!(lsp, check, "the LSP gives the diagnostics check gives");
    }

    /// Early validation runs before booking, as in `rledger check` (#2626):
    /// a posting to an unopened account that booking interpolates to zero
    /// and prunes still gets the E1001 `check` gives. Validated after
    /// booking, the posting was gone and the LSP said nothing.
    #[test]
    fn early_validation_sees_postings_booking_prunes_as_check_does() {
        let source = "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Bank\n\
                      2024-01-02 * \"x\"\n  Assets:Cash  10 USD\n  Assets:Bank  -10 USD\n  \
                      Expenses:Unopened\n";
        let dir = tempfile::tempdir().expect("temp dir");
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, source).unwrap();
        let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
            .expect("load");
        let check: Vec<&str> = ledger.errors.iter().map(|e| e.code.as_str()).collect();
        assert_eq!(check, ["E1001"], "{:?}", ledger.errors);

        let parsed = parse(source);
        let diags = all_diagnostics(
            &parsed,
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let lsp: Vec<String> = diags.iter().map(get_code).collect();
        assert_eq!(lsp, ["E1001"], "{diags:?}");
        assert!(diags[0].message.contains("Expenses:Unopened"), "{diags:?}");
    }

    /// A diagnostic's `(code, file, line)`.
    type Located = (String, String, u32);

    /// `(code, file, line)` of every diagnostic the multi-file path gives
    /// for the journal `files[0]` includes, with the files at `open` open;
    /// and the same of what the loader (`rledger check`) reports.
    fn multi_file_vs_check(files: &[(&str, &str)], open: &[usize]) -> (Vec<Located>, Vec<Located>) {
        let dir = tempfile::tempdir().unwrap();
        for (name, text) in files {
            std::fs::write(dir.path().join(name), text).unwrap();
        }
        let main = dir.path().join(files[0].0);
        let ledger = rustledger_loader::load(&main, &rustledger_loader::LoadOptions::default())
            .expect("load");
        let name_of =
            |path: &std::path::Path| path.file_name().unwrap().to_string_lossy().into_owned();
        let mut check: Vec<Located> = ledger
            .errors
            .iter()
            .map(|e| {
                let loc = e.location.as_ref().expect("located");
                (e.code.clone(), name_of(&loc.file), loc.line as u32)
            })
            .collect();
        check.sort();

        let mut state = LedgerState::new();
        state.load(&main).expect("load");
        let sources: Vec<(u16, String, SourceText)> = state
            .ledger()
            .unwrap()
            .source_map
            .files()
            .iter()
            .map(|f| (f.id as u16, name_of(&f.path), f.source.clone()))
            .collect();
        let parses: Vec<ParseResult> = sources.iter().map(|(_, _, src)| parse(src)).collect();
        let targets: Vec<FileDiagTarget<'_>> = sources
            .iter()
            .zip(&parses)
            .map(|((file_id, _, source), parse)| FileDiagTarget {
                file_id: *file_id,
                source,
                parse,
            })
            .collect();
        let overlay: Vec<(u16, &ParseResult)> =
            open.iter().map(|&i| (sources[i].0, &parses[i])).collect();
        let per_file =
            ledger_diagnostics_multi(&state, &overlay, &targets, PositionEncoding::Utf16);
        let mut lsp: Vec<Located> = per_file
            .iter()
            .enumerate()
            .flat_map(|(i, diags)| {
                let name = sources[i].1.clone();
                // Codes compared as they are: a lot-matching failure is E4xxx
                // on both surfaces (#2631).
                diags
                    .iter()
                    .map(move |d| (get_code(d), name.clone(), d.range.start.line + 1))
            })
            .collect();
        lsp.sort();
        (lsp, check)
    }

    /// An open buffer's postings carry its file id, as the loader tags them.
    /// Left at file 0, an unopened posting in an included buffer stood for
    /// the main file's posting at the same byte span, and that one's E1001
    /// disappeared (#2626 review).
    #[test]
    fn an_open_buffer_posting_does_not_hide_a_main_file_e1001() {
        let files = [
            (
                "main.beancount",
                "include \"other.beancount\"\n2024-01-02 * \"x\"\n  Assets:Cash  10 USD\n  \
                 Expenses:Zzzz -10 USD\n2024-01-01 open Assets:Cash\n",
            ),
            (
                "other.beancount",
                "; ccccccccccccccccccccccc\n2024-01-02 * \"y\"\n  Assets:Cash  10 USD\n  \
                 Expenses:Yyyyyyyyyyyy\n",
            ),
        ];
        let (lsp, check) = multi_file_vs_check(&files, &[0, 1]);
        assert_eq!(lsp, check);
    }

    /// Same-date directives from different files book in `check`'s order:
    /// the main file's sale before the included file's buy, so the sale is
    /// refused, as `check` refuses it. The overlay appends open buffers
    /// last, and sorting by date and type alone booked the buy first.
    #[test]
    fn same_date_transactions_across_files_book_in_checks_order() {
        let files = [
            (
                "main.beancount",
                "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
                 include \"other.beancount\"\n\
                 2024-01-02 * \"sell\"\n  Assets:Stock  -5 HOOL {}\n  Assets:Cash  500 USD\n",
            ),
            (
                "other.beancount",
                "2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL {100 USD}\n  Assets:Cash\n",
            ),
        ];
        let (lsp, check) = multi_file_vs_check(&files, &[0]);
        assert!(!check.is_empty(), "check refuses the sale");
        assert_eq!(lsp, check);
    }

    /// #2631: a booking failure carries one code on both surfaces. `rledger
    /// check` labeled every one `BOOK` while the LSP gave a lot-matching
    /// failure its E4xxx code; both now label through
    /// `ErrorCode::booking_failure_code_str`. Every booking failure a ledger
    /// can reach, by variant, is compared field by field (code, message,
    /// line) between the loader and the LSP, and its code pinned. The
    /// interpolation variants are covered one by one in
    /// `interpolation_failures_match_check_code_message_and_line`; one stands
    /// for them here. (`NotBooked` needs an unbooked ledger handed to
    /// validation, which no file can produce; its code is pinned in
    /// rustledger-validate.) `CostPriceCurrencyMismatch` is not here either: a
    /// file can only reach it with the parse error for the same posting; see
    /// `a_written_cost_price_currency_mismatch_buy_one_error_sale_two`.
    #[test]
    fn every_booking_failure_has_one_code_on_both_surfaces() {
        let head = "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
                    2024-01-01 open Assets:Strict AAPL \"STRICT\"\n\
                    2024-01-01 open Assets:Avg X \"AVERAGE\"\n\
                    2024-01-01 open Income:Gains\n";
        let buy = "2024-01-02 * \"buy\"\n  Assets:Stock  10 AAPL {100 USD}\n  Assets:Cash\n\
                   2024-01-03 * \"buy\"\n  Assets:Stock  10 AAPL {110 USD}\n  Assets:Cash\n";
        let cases: [(&str, String, &str, &str); 11] = [
            (
                "NoMatchingLot",
                format!(
                    "{buy}2024-02-01 * \"sell\"\n  Assets:Stock  -5 AAPL {{200 USD}}\n  Assets:Cash\n"
                ),
                "No matching lot for AAPL in Assets:Stock (",
                "E4001",
            ),
            (
                "InsufficientUnits",
                format!(
                    "{buy}2024-02-01 * \"sell\"\n  Assets:Stock  -15 AAPL {{100 USD}}\n  Assets:Cash\n"
                ),
                "Not enough units",
                "E4002",
            ),
            (
                "AmbiguousMatch",
                "2024-01-02 * \"buy\"\n  Assets:Strict  10 AAPL {100 USD}\n  Assets:Cash\n\
                 2024-01-03 * \"buy\"\n  Assets:Strict  10 AAPL {110 USD}\n  Assets:Cash\n\
                 2024-02-01 * \"sell\"\n  Assets:Strict  -5 AAPL {}\n  Assets:Cash  550 USD\n  Income:Gains\n"
                    .to_string(),
                "Ambiguous lot match",
                "E4003",
            ),
            (
                "Overflow",
                "2024-01-02 * \"buy\"\n  Assets:Stock  50000000000000000000000000000 X {1 USD}\n  \
                 Assets:Cash\n\
                 2024-01-03 * \"buy\"\n  Assets:Stock  50000000000000000000000000000 X {1 USD}\n  \
                 Assets:Cash  -50000000000000000000000000000 USD\n"
                    .to_string(),
                "exceeds the representable range",
                "E4004",
            ),
            (
                "MergeSpecMismatch",
                format!(
                    "{buy}2024-02-01 * \"sell\"\n  Assets:Stock  -5 AAPL {{*, 50 USD}}\n  Assets:Cash\n"
                ),
                "not the 50 USD the cost spec states",
                "E4001",
            ),
            (
                "MergeOnNoReduction",
                "2024-02-01 * \"buy\"\n  Assets:Stock  5 AAPL {*}\n  Assets:Cash  -500 USD\n"
                    .to_string(),
                "reduces no lot",
                "E4001",
            ),
            (
                "AverageSpecMismatch",
                "2024-01-02 * \"buy\"\n  Assets:Avg  10 X {11 EUR}\n  Assets:Cash\n\
                 2024-02-01 * \"sell\"\n  Assets:Avg  -1 X {99.00 EUR}\n  Assets:Cash\n"
                    .to_string(),
                "not the 99.00 EUR the cost spec states",
                "E4001",
            ),
            (
                "AverageSpecDateOrLabel",
                "2024-01-02 * \"buy\"\n  Assets:Avg  10 X {11 EUR}\n  Assets:Cash\n\
                 2024-02-01 * \"sell\"\n  Assets:Avg  -1 X {2024-01-02}\n  Assets:Cash\n"
                    .to_string(),
                "describes no lot",
                "E4001",
            ),
            (
                "NoLotInInferredCostCurrency",
                "2024-01-02 * \"buy\"\n  Assets:Stock  10 AAPL {100 USD}\n  Assets:Cash\n\
                 2024-02-01 * \"sell\"\n  Assets:Stock  -5 AAPL {}\n  \
                 Assets:Cash  450 EUR\n  Income:Gains\n"
                    .to_string(),
                "held at a cost in EUR",
                "E4001",
            ),
            (
                // #2689: a per-unit below 1e-28 is named, not "out of range".
                "PerUnitCostUnderflow",
                "2024-02-01 * \"x\"\n  Assets:Stock  50000000000000000000000000000 X {{1 USD}}\n  \
                 Assets:Cash  -1 USD\n"
                    .to_string(),
                "below 1e-28",
                "BOOK",
            ),
            (
                "Interpolation",
                "2024-02-01 * \"x\"\n  Assets:Stock  12.50\n  Assets:Cash\n".to_string(),
                "cannot infer currency",
                "BOOK",
            ),
        ];
        for (variant, body, needle, expected) in cases {
            let source = format!("{head}{body}");
            let dir = tempfile::tempdir().expect("temp dir");
            let path = dir.path().join("main.beancount");
            std::fs::write(&path, &source).unwrap();
            let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
                .expect("load");
            let check: Vec<(String, String, usize)> = ledger
                .errors
                .iter()
                .filter(|e| e.is_booking_failure())
                .map(|e| {
                    let line = e.location.as_ref().expect("check locates it").line;
                    (e.code.clone(), e.message.clone(), line)
                })
                .collect();
            assert_eq!(
                check.len(),
                1,
                "{variant}: check must refuse one transaction: {:?}",
                ledger.errors
            );
            assert_eq!(check[0].0, expected, "{variant}: check's code: {check:?}");
            assert!(
                check[0].1.contains(needle),
                "{variant}: the fixture no longer reaches this failure: {check:?}"
            );

            let parsed = parse(&source);
            let diags = all_diagnostics(
                &parsed,
                &source,
                None,
                None,
                None,
                &[],
                PositionEncoding::Utf16,
            );
            let lsp: Vec<(String, String, usize)> = diags
                .iter()
                .filter(|d| d.message == check[0].1)
                .map(|d| {
                    (
                        get_code(d),
                        d.message.clone(),
                        d.range.start.line as usize + 1,
                    )
                })
                .collect();
            assert_eq!(lsp, check, "{variant}: the LSP's diagnostic: {diags:?}");
        }
    }

    /// A cost and a price in different currencies, both written: a purchase
    /// gets the parse error alone, as in beancount. In `rledger check` a sale
    /// gets it and the booking note that rledger did not book the sale
    /// (#2571), the only message saying why a later balance assertion fails.
    /// The LSP books and validates a file with a parse error as `check` does
    /// (#2949), so it reports the same two.
    #[test]
    fn a_written_cost_price_currency_mismatch_buy_one_error_sale_two() {
        let head = "2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
                    2024-01-01 open Income:Gains\n";
        let buy_ok = "2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL {100 USD}\n  Assets:Cash\n";
        let buy_bad = "2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL {100 USD} @ 90 EUR\n  \
                       Assets:Cash  -1000 USD\n";
        let sale = "2024-02-01 * \"sell\"\n  Assets:Stock  -5 HOOL {100 USD} @ 90 EUR\n  \
                    Assets:Cash  450 EUR\n  Income:Gains\n\
                    2024-03-01 balance Assets:Stock 5 HOOL\n";
        for (label, body, expected) in [
            ("buy", buy_bad.to_string(), 1),
            ("sale", format!("{buy_ok}{sale}"), 2),
        ] {
            let source = format!("{head}{body}");
            let dir = tempfile::tempdir().expect("temp dir");
            let path = dir.path().join("main.beancount");
            std::fs::write(&path, &source).unwrap();
            let load = rustledger_loader::Loader::new().load(&path).expect("load");
            let parse_errors: usize = load
                .errors
                .iter()
                .map(|e| match e {
                    rustledger_loader::LoadError::ParseErrors { errors, .. } => errors
                        .iter()
                        .filter(|e| {
                            e.message()
                                .contains(rustledger_parser::COST_PRICE_CURRENCY_MISMATCH)
                        })
                        .count(),
                    _ => 0,
                })
                .sum();
            let mut check_input = load;
            check_input.errors.clear();
            let ledger =
                rustledger_loader::process(check_input, &rustledger_loader::LoadOptions::default())
                    .expect("process");
            let booking: Vec<&str> = ledger
                .errors
                .iter()
                .filter(|e| e.is_booking_failure())
                .map(|e| e.message.as_str())
                .collect();
            assert_eq!(parse_errors, 1, "{label}: check's parse error");
            assert_eq!(
                parse_errors + booking.len(),
                expected,
                "{label}: check's errors: {booking:?}"
            );
            if label == "sale" {
                assert!(
                    booking[0].contains("sale from Assets:Stock not booked")
                        && booking[0].contains("beancount books it"),
                    "{booking:?}"
                );
            }

            let parsed = parse(&source);
            let diags = all_diagnostics(
                &parsed,
                &source,
                None,
                None,
                None,
                &[],
                PositionEncoding::Utf16,
            );
            let lsp = diags
                .iter()
                .filter(|d| {
                    d.message
                        .contains(rustledger_parser::COST_PRICE_CURRENCY_MISMATCH)
                        || d.message.contains("not booked: its price currency")
                })
                .count();
            assert_eq!(lsp, expected, "{label}: the LSP's diagnostics: {diags:?}");
        }
    }

    /// #2655: the LSP books in the loader's order, by the loader's own key
    /// rather than a hand-synced copy. The loader's processed output is in
    /// the order it booked in; reversed and sorted again the way the LSP
    /// sorts before booking, it comes back in that order. The fixture puts every
    /// directive type on one date across two files, with a transaction
    /// booking refuses (the main file's sale books first, so the included
    /// file's buy reduces too much) and opens a plugin synthesizes, so every component of
    /// the key decides something.
    #[test]
    fn the_lsp_sorts_entries_as_the_loader_does() {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.beancount");
        let day = "2024-01-05";
        std::fs::write(
            &main,
            format!(
                "plugin \"beancount.plugins.auto_accounts\"\n\
                 2024-01-01 open Assets:Cash\n\
                 {day} close Assets:Old\n\
                 {day} * \"sell\"\n  Assets:Stock  -5 HOOL {{}}\n  Assets:Cash  500 USD\n\
                 {day} price HOOL 100 USD\n\
                 {day} note Assets:Cash \"n\"\n\
                 {day} balance Assets:Cash  0 USD\n\
                 include \"other.beancount\"\n\
                 {day} document Assets:Cash \"/x.pdf\"\n\
                 {day} commodity HOOL\n\
                 {day} query \"q\" \"SELECT 1\"\n\
                 {day} event \"location\" \"Paris\"\n\
                 {day} custom \"budget\" Expenses:Food \"monthly\" 10 USD\n\
                 {day} pad Assets:Cash Equity:Opening\n\
                 {day} open Assets:Old\n"
            ),
        )
        .unwrap();
        std::fs::write(
            dir.path().join("other.beancount"),
            format!(
                "{day} * \"buy\"\n  Assets:Stock  10 HOOL {{100 USD}}\n  Assets:Cash\n\
                 {day} price HOOL 101 USD\n\
                 {day} balance Assets:Stock  0 HOOL\n"
            ),
        )
        .unwrap();
        let ledger = rustledger_loader::load(&main, &lsp_load_options()).expect("load");
        assert!(
            ledger
                .directives
                .iter()
                // At its `<auto_accounts>` placeholder location (#2713).
                .any(|d| !rustledger_parser::is_source_file_id(d.file_id)),
            "auto_accounts must synthesize an entry: {:?}",
            ledger.directives
        );
        assert!(
            ledger
                .errors
                .iter()
                .any(|e| e.message.contains("(2024-01-05, \"")),
            "booking must refuse a transaction: {:?}",
            ledger.errors
        );
        let identity = |d: &Spanned<Directive>| {
            (
                d.file_id,
                d.span.start(),
                d.value.type_name(),
                d.value.date(),
            )
        };
        let loader: Vec<_> = ledger.directives.iter().map(identity).collect();

        let mut lsp: Vec<Spanned<Directive>> = ledger.directives.clone();
        lsp.reverse();
        sort_into_booking_order(&mut lsp);
        let lsp: Vec<_> = lsp.iter().map(identity).collect();
        assert_eq!(lsp, loader);
    }

    /// Plugins run once on every file, open or not. Files without an open
    /// buffer used to come from the loader's processed output, which the
    /// plugins had already rewritten, and the LSP ran them again: an
    /// inserting plugin's entry appeared twice (#2654).
    #[test]
    fn plugins_run_once_on_files_without_an_open_buffer() {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.beancount");
        std::fs::write(
            &main,
            "plugin \"beancount.plugins.implicit_prices\"\n\
             include \"other.beancount\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("other.beancount"),
            "2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL @ 100 USD\n  Assets:Cash\n",
        )
        .unwrap();
        // `check` inserts one price.
        let ledger = rustledger_loader::load(&main, &lsp_load_options()).expect("load");
        let count_prices = |directives: &[Spanned<Directive>]| {
            directives
                .iter()
                .filter(|d| matches!(d.value, Directive::Price(_)))
                .count()
        };
        assert_eq!(count_prices(&ledger.directives), 1, "{:?}", ledger.errors);

        let mut state = LedgerState::new();
        state.load(&main).expect("load");
        let ledger = state.ledger().unwrap();
        let main_fid = 0u16;
        let main_source = ledger.source_map.files()[0].source.clone();
        let main_parse = parse(&main_source);
        let late_prices = || LAST_LATE_DIRECTIVES.with(|c| count_prices(&c.borrow()));

        // The current-file path, the main file open.
        let _ = all_diagnostics(
            &main_parse,
            &main_source,
            Some(&state),
            Some(main_fid),
            Some(&main),
            &[],
            PositionEncoding::Utf16,
        );
        assert_eq!(late_prices(), 1, "all_diagnostics");

        // The multi-file path, the main file open.
        let targets = [FileDiagTarget {
            file_id: main_fid,
            source: &main_source,
            parse: &main_parse,
        }];
        let _ = ledger_diagnostics_multi(
            &state,
            &[(main_fid, &main_parse)],
            &targets,
            PositionEncoding::Utf16,
        );
        assert_eq!(late_prices(), 1, "ledger_diagnostics_multi");
    }

    /// Drift guard: a plugin declared in more than one file runs once, as
    /// `check` runs it (`rustledger_loader::plugins_in_run_order`, which
    /// `run_plugins` applies to the view's declarations). `main` and `sub`
    /// declare `implicit_prices`, and `deep` (included from `sub`) declares
    /// it with another config, which is another plugin: two prices, where
    /// running each declaration gave three. Whichever files are open, as a
    /// buffer re-declares its plugins in the view.
    #[test]
    fn repeated_plugins_across_files_run_once_like_check() {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.beancount");
        std::fs::write(
            &main,
            "plugin \"beancount.plugins.implicit_prices\"\n\
             include \"sub.beancount\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  10 HOOL @ 100 USD\n  Assets:Cash\n",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("sub.beancount"),
            "include \"deep.beancount\"\nplugin \"beancount.plugins.implicit_prices\"\n",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("deep.beancount"),
            "plugin \"beancount.plugins.implicit_prices\" \"other\"\n\
             plugin \"beancount.plugins.implicit_prices\"\n",
        )
        .unwrap();
        let count_prices = |directives: &[Spanned<Directive>]| {
            directives
                .iter()
                .filter(|d| matches!(d.value, Directive::Price(_)))
                .count()
        };
        let ledger = rustledger_loader::load(&main, &lsp_load_options()).expect("load");
        assert_eq!(count_prices(&ledger.directives), 2, "{:?}", ledger.errors);

        let mut state = LedgerState::new();
        state.load(&main).expect("load");
        let ledger = state.ledger().unwrap();
        let sources: Vec<SourceText> = ledger
            .source_map
            .files()
            .iter()
            .map(|f| f.source.clone())
            .collect();
        let parses: Vec<ParseResult> = sources.iter().map(|s| parse(s)).collect();
        let late_prices = || LAST_LATE_DIRECTIVES.with(|c| count_prices(&c.borrow()));

        // The current-file path, each file open in turn.
        for (fid, (source, parsed)) in sources.iter().zip(&parses).enumerate() {
            let _ = all_diagnostics(
                parsed,
                source,
                Some(&state),
                Some(u16::try_from(fid).unwrap()),
                None,
                &[],
                PositionEncoding::Utf16,
            );
            assert_eq!(late_prices(), 2, "all_diagnostics, file {fid} open");
        }

        // The multi-file path, every file open.
        let view: Vec<(u16, &ParseResult)> = parses
            .iter()
            .enumerate()
            .map(|(fid, parsed)| (u16::try_from(fid).unwrap(), parsed))
            .collect();
        let targets = [FileDiagTarget {
            file_id: 0,
            source: &sources[0],
            parse: &parses[0],
        }];
        let _ = ledger_diagnostics_multi(&state, &view, &targets, PositionEncoding::Utf16);
        assert_eq!(late_prices(), 2, "ledger_diagnostics_multi");
    }

    /// A BOM-led invalid token where a directive's argument belongs is one
    /// `P0026`, and its range is the token's (#2928), not the whole
    /// directive: the squiggle sits on the BOM, where "Remove BOM" is offered.
    #[test]
    fn test_parse_errors_to_diagnostics_bom_led_argument_ranges_over_the_token() {
        let source = "2024-01-01 commodity USD\n2024-01-02 price USD 1 \u{FEFF}EUR\n  src: \"x\"\n";
        let result = parse(source);
        let diagnostics = parse_errors_to_diagnostics(&result, source, PositionEncoding::Utf16);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        let d = &diagnostics[0];
        assert_eq!(
            d.code,
            Some(lsp_types::NumberOrString::String("P0026".to_string()))
        );
        // `<BOM>EUR` on line 1: the BOM is one UTF-16 unit, at column 23.
        assert_eq!(
            d.range,
            Range {
                start: Position::new(1, 23),
                end: Position::new(1, 27),
            }
        );
    }

    /// Drift guard (#2925): every option diagnostic is published in the file
    /// its option is in, on its line, exactly where the loader locates it,
    /// which is what `rledger check` prints. An included file's go on that
    /// file, not the main one, and none is published twice.
    #[test]
    fn option_diagnostics_are_located_like_check() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("main.beancount"),
            "option \"title\" \"a\"\ninclude \"sub.beancount\"\noption \"title\" \"b\"\n\
             2024-01-01 open Assets:A\n",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("sub.beancount"),
            "option \"name_equity\" \"capital\"\noption \"booking_method\" \"FIFO\"   ; a \"quoted; note\"\n",
        )
        .unwrap();
        let main = dir.path().join("main.beancount");
        let name_of = |path: &str| {
            std::path::Path::new(path)
                .file_name()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        };
        let ledger = rustledger_loader::load(&main, &rustledger_loader::LoadOptions::default())
            .expect("load");
        let mut check: Vec<Located> = ledger
            .options
            .warnings
            .iter()
            .map(|w| {
                let site = w.site.as_ref().expect("located");
                (w.code.to_string(), name_of(&site.file), site.line as u32)
            })
            .collect();
        check.sort();
        let expected: Vec<Located> = vec![
            ("E7003".into(), "main.beancount".into(), 3),
            ("E7008".into(), "sub.beancount".into(), 1),
            ("E7009".into(), "sub.beancount".into(), 2),
        ];
        assert_eq!(check, expected);

        let mut state = LedgerState::new();
        state.load(&main).expect("load");
        let sources: Vec<(u16, String, SourceText)> = state
            .ledger()
            .unwrap()
            .source_map
            .files()
            .iter()
            .map(|f| {
                let name = name_of(&f.path.display().to_string());
                (f.id as u16, name, f.source.clone())
            })
            .collect();
        let parses: Vec<ParseResult> = sources.iter().map(|(_, _, src)| parse(src)).collect();
        let targets: Vec<FileDiagTarget<'_>> = sources
            .iter()
            .zip(&parses)
            .map(|((file_id, _, source), parse)| FileDiagTarget {
                file_id: *file_id,
                source,
                parse,
            })
            .collect();
        let per_file = ledger_diagnostics_multi(
            &state,
            &[(0u16, &parses[0])],
            &targets,
            PositionEncoding::Utf16,
        );
        let option_diags = |i: usize, diags: &[Diagnostic]| -> Vec<(Located, Range)> {
            diags
                .iter()
                .filter(|d| get_code(d).starts_with("E70"))
                .map(|d| {
                    (
                        (get_code(d), sources[i].1.clone(), d.range.start.line + 1),
                        d.range,
                    )
                })
                .collect()
        };
        let multi: Vec<(Located, Range)> = per_file
            .iter()
            .enumerate()
            .flat_map(|(i, diags)| option_diags(i, diags))
            .collect();
        let mut lsp: Vec<Located> = multi.iter().map(|(l, _)| l.clone()).collect();
        lsp.sort();
        assert_eq!(lsp, check, "ledger_diagnostics_multi");
        // The range covers the option directive on its line, not a trailing
        // `; comment` or the whitespace before it.
        let booking = multi
            .iter()
            .find(|(l, _)| l.0 == "E7009")
            .map(|(_, r)| *r)
            .unwrap();
        assert_eq!(
            booking,
            Range {
                start: Position::new(1, 0),
                end: Position::new(1, 30),
            }
        );

        // `all_diagnostics` with the ledger, each file as the current one.
        let mut single: Vec<Located> = Vec::new();
        for (i, (file_id, name, source)) in sources.iter().enumerate() {
            let diags = all_diagnostics(
                &parses[i],
                source,
                Some(&state),
                Some(*file_id),
                None,
                &[],
                PositionEncoding::Utf16,
            );
            single.extend(
                diags
                    .iter()
                    .filter(|d| get_code(d).starts_with("E70"))
                    .map(|d| (get_code(d), name.clone(), d.range.start.line + 1)),
            );
        }
        single.sort();
        assert_eq!(single, check, "all_diagnostics");
    }

    /// With no ledger, the single-file fallback puts each option diagnostic
    /// on its option's line in the buffer (#2925), as `check` on that file.
    #[test]
    fn single_file_option_diagnostics_are_on_their_lines() {
        let source = "2024-01-01 open Assets:A\noption \"nosuch\" \"x\"\n\
                      option \"title\" \"a\"\noption \"title\" \"b\"\n";
        let diags = all_diagnostics(
            &parse(source),
            source,
            None,
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let located: Vec<(String, u32)> = diags
            .iter()
            .filter(|d| get_code(d).starts_with("E70"))
            .map(|d| (get_code(d), d.range.start.line + 1))
            .collect();
        assert_eq!(
            located,
            [("E7001".to_string(), 2), ("E7003".to_string(), 4)]
        );
    }

    /// A buffer the loaded ledger does not include (`current_file_id` is
    /// `None`) gets its own options' diagnostics, never the ledger's drawn on
    /// its lines (#2925 review): the ledger's E7003 at line 3 of its main
    /// file used to underline this buffer's third line.
    #[test]
    fn a_buffer_outside_the_ledger_gets_only_its_own_option_diagnostics() {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.beancount");
        std::fs::write(
            &main,
            "option \"title\" \"a\"\n2024-01-01 open Assets:A\noption \"title\" \"b\"\n",
        )
        .unwrap();
        let mut state = LedgerState::new();
        state.load(&main).expect("load");
        assert!(
            state
                .ledger()
                .unwrap()
                .options
                .warnings
                .iter()
                .any(|w| w.code == "E7003"),
            "fixture: the ledger has an option diagnostic"
        );

        let scratch = "2024-01-01 open Assets:First\n2024-01-02 open Assets:Second\n\
                       2024-01-03 open Assets:Third\n";
        let diags = all_diagnostics(
            &parse(scratch),
            scratch,
            Some(&state),
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let options: Vec<&Diagnostic> = diags
            .iter()
            .filter(|d| get_code(d).starts_with("E70"))
            .collect();
        assert!(options.is_empty(), "{options:?}");

        // Its own options are still checked, at their own lines.
        let own = "2024-01-01 open Assets:First\noption \"nosuch\" \"x\"\n";
        let diags = all_diagnostics(
            &parse(own),
            own,
            Some(&state),
            None,
            None,
            &[],
            PositionEncoding::Utf16,
        );
        let located: Vec<(String, u32)> = diags
            .iter()
            .filter(|d| get_code(d).starts_with("E70"))
            .map(|d| (get_code(d), d.range.start.line + 1))
            .collect();
        assert_eq!(located, [("E7001".to_string(), 2)]);
    }

    #[test]
    fn test_option_line_extent_stops_at_a_comment_outside_strings() {
        assert_eq!(directive_line_extent("option \"a\" \"b\""), 14);
        assert_eq!(directive_line_extent("option \"a\" \"b\"   ; note"), 14);
        assert_eq!(directive_line_extent("option \"a\" \"b;c\" ; x"), 16);
        assert_eq!(directive_line_extent("option \"a\" \"b\\\";c\""), 18);
        assert_eq!(directive_line_extent("option \"a\" \"b\"  \r"), 14);
    }
}

/// The LSP side of the drift guard for which findings every diagnostic
/// surface reports (#2937): the editor's diagnostics are exactly what
/// `rledger check`, WASM and the FFI report on the same ledgers. The LSP
/// showed E1004 (closing an account with a balance), which `check` and
/// bean-check do not report.
#[cfg(test)]
mod surface_agreement {
    include!("../../../rustledger-loader/tests/surface_agreement/cases.rs");

    use super::*;
    use rustledger_parser::parse;

    #[test]
    fn diagnostics_report_the_shared_findings() {
        for case in SURFACE_CASES {
            let result = parse(case.source);
            let diagnostics = all_diagnostics(
                &result,
                case.source,
                None,
                None,
                None,
                &[],
                PositionEncoding::Utf16,
            );
            let mut got: Vec<(String, u32, String)> = diagnostics
                .iter()
                .map(|d| {
                    let code = match &d.code {
                        Some(lsp_types::NumberOrString::String(s)) => s.clone(),
                        other => format!("{other:?}"),
                    };
                    (code, d.range.start.line + 1, d.message.clone())
                })
                .collect();
            got.sort();
            let mut want: Vec<&Finding> = case.findings.iter().collect();
            want.sort_by_key(|f| (f.code, f.line));
            let context = format!("{}: {got:?}", case.name);
            assert_eq!(got.len(), want.len(), "{context}");
            for ((code, line, message), finding) in got.iter().zip(&want) {
                assert_eq!(code, finding.code, "{context}");
                assert_eq!(*line, finding.line, "{context}");
                assert!(message.starts_with(finding.message), "{context}");
            }
        }
    }
}
