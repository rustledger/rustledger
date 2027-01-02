//! Processing pipeline: sort → synth-plugins → Early → book → regular-plugins → Late → finalize.
//!
//! This module orchestrates the full processing pipeline for a beancount ledger,
//! equivalent to Python's `loader.load_file()` function.

// ratchet: fxhash-only — hot path; use FxHashMap/FxHashSet, not std SipHash collections (#1237).
use crate::{LoadError, LoadResult, Options, Plugin, SourceMap};
use rustledger_core::{BookingMethod, Directive, DisplayContext};
use rustledger_parser::Spanned;
use std::path::Path;
use thiserror::Error;

/// A CLI-supplied (or programmatic) extra plugin invocation.
///
/// Bundles the plugin name with its optional config string so the two
/// can't drift apart — the previous parallel-Vec representation could
/// silently misalign a config with the wrong plugin.
#[derive(Debug, Clone)]
pub struct ExtraPlugin {
    /// Plugin name (short or fully-qualified module path).
    pub name: String,
    /// Plugin-specific config string, if any.
    pub config: Option<String>,
}

/// Options for loading and processing a ledger.
#[derive(Debug, Clone)]
pub struct LoadOptions {
    /// Booking method for lot matching (default: Strict).
    pub booking_method: BookingMethod,
    /// Run plugins declared in the file (default: true).
    pub run_plugins: bool,
    /// Run beancount's `auto` plugin, as `bean-check --auto` does:
    /// `auto_accounts` then `implicit_prices`, after the file's plugins
    /// (default: false). It ran `auto_accounts` alone.
    pub auto_accounts: bool,
    /// Additional plugins to run (CLI `--plugin` or programmatic API),
    /// each with an optional config string.
    pub extra_plugins: Vec<ExtraPlugin>,
    /// Run validation after processing (default: true).
    pub validate: bool,
    /// Enable path security (prevent include traversal).
    pub path_security: bool,
    /// Collect realized capital gains into [`Ledger::capital_gains`] during the
    /// booking pass (default: false). The gains are computed by booking regardless;
    /// this only controls whether they are retained. Off by default so consumers
    /// that never read them (`check`, BQL, holdings, the FFI component) don't carry
    /// the vector — only the capgains report opts in.
    pub collect_capital_gains: bool,
    /// Time budget, in seconds, for each WASM or Python plugin call (default: `None`,
    /// the sandbox's 30 seconds). The host's setting, never the ledger's:
    /// see `ResolvedPlugin::run_with_max_time_secs`.
    pub plugin_max_time_secs: Option<u64>,
    /// Memory cap, in MiB, for each WASM or Python plugin call (default:
    /// `None`, the sandbox's 256 MiB; wasm32 addresses at most 4096). The
    /// host's setting, never the ledger's, like `plugin_max_time_secs`.
    pub plugin_max_memory_mb: Option<u64>,
    /// Run only native plugins, skipping WASM and Python ones (default: false).
    /// A name that is neither native nor a WASM/Python reference (see
    /// `rustledger_plugin::classify_external_plugin`) is still reported as
    /// E8001 "Plugin not found".
    ///
    /// Which runtimes are compiled in is decided by Cargo feature
    /// unification, so a host that must never run external plugins cannot
    /// rely on being built without them: the LSP is built with the CLI by a
    /// plain workspace `cargo build`, which turns `wasm-plugins` and
    /// `python-plugins` on for it too (#2486). With this set, the outcome is
    /// the same in every build: a skipped plugin is neither resolved nor run,
    /// and reports no error, so the host is responsible for telling the user
    /// (the LSP's E8006).
    pub native_plugins_only: bool,
    /// Keep the source text of every loaded file in the returned
    /// [`Ledger`]'s [`SourceMap`] (default: true).
    ///
    /// `false` calls [`SourceMap::drop_text`](crate::SourceMap::drop_text)
    /// at the end of [`process`], after every error location has been
    /// resolved from the text and before the `Ledger` is returned. The
    /// trade is the text's bytes (173 MB on the 1M-beancount workload,
    /// about 133 MB live once the kept line-start table is netted out) for
    /// a map that still knows each file's paths, ids and line numbers.
    ///
    /// What is lost is post-load *text* access: snippet rendering
    /// (`rledger check` draws one with miette) and the line's own text
    /// (`SourceFile::line`, `SourceFile::span_text`). Positions keep
    /// working: error locations on [`LedgerError`]s are computed during
    /// processing and keep their real line and column, BQL's
    /// `filename`/`lineno` columns resolve from the kept offsets table,
    /// and `SourceFile::line_col`'s column drops to 0 (its line stands).
    /// A consumer that never draws a snippet (`rledger query` prints
    /// `code: message`) should set this false.
    pub retain_source_text: bool,
    /// Keep a copy of the directive stream Early validation runs on (sorted,
    /// synth plugins applied, not yet booked) in
    /// [`Ledger::pre_booking_directives`] (default: false).
    ///
    /// For a surface that loads without validation and validates the load
    /// itself (WASM `validateSource` and `ParsedLedger`, the FFI component's
    /// source surfaces): its Early phase must see the postings as written,
    /// as the validating loader's does, or a finding Early makes on an elided
    /// posting that booking then fills (an `E3002` on a transaction that
    /// still books) is lost (#3001). Costs one clone of the stream.
    pub retain_pre_booking_directives: bool,
    /// Keep a copy of the directive stream Late validation runs on (booked,
    /// regular plugins applied, the transactions booking refused set aside,
    /// `@@` totals not yet normalized to per-unit prices) in
    /// [`Ledger::late_directives`] (default: false).
    ///
    /// For the same surfaces as [`Self::retain_pre_booking_directives`]:
    /// their Late phase must see the stream the validating loader's does.
    /// [`Ledger::directives`] is finalized, its `@@` totals turned into
    /// per-unit prices, so the exact balance check (#1240) over it weighs a
    /// rounded quotient where `check` weighs the total as written, and
    /// reports a residual such as `-3.40E-25 MR` on `42.30 USD @@ 5641 MR`
    /// that `rledger check` and bean-check do not (#3604). Costs one clone
    /// of the stream.
    pub retain_late_directives: bool,
    /// Keep every account's inventory after booking in
    /// [`Ledger::booked_balances`] (default: false).
    ///
    /// For the balance reports (`balances`, `balsheet`, `income`): booking's
    /// engine has already applied every transaction, so its inventories are
    /// the realization `rustledger_booking::account_balances` would compute by
    /// replaying the booked stream a second time. Costs the inventories of the
    /// accounts booking itself never reads, which it otherwise skips
    /// (`rustledger_booking::UnreadInventories`).
    pub retain_balances: bool,
}

impl Default for LoadOptions {
    fn default() -> Self {
        Self {
            booking_method: BookingMethod::Strict,
            run_plugins: true,
            auto_accounts: false,
            extra_plugins: Vec::new(),
            validate: true,
            path_security: false,
            collect_capital_gains: false,
            plugin_max_time_secs: None,
            plugin_max_memory_mb: None,
            native_plugins_only: false,
            retain_source_text: true,
            retain_pre_booking_directives: false,
            retain_late_directives: false,
            retain_balances: false,
        }
    }
}

impl LoadOptions {
    /// Create options for minimal processing: no plugins, no validation, and no
    /// capital-gains retention. Booking always runs (it is mandatory — a loader that
    /// cannot book cannot resolve costs or match lots); for truly unbooked directives
    /// use the parser or [`load_raw`] instead.
    #[must_use]
    pub const fn raw() -> Self {
        Self {
            booking_method: BookingMethod::Strict,
            run_plugins: false,
            auto_accounts: false,
            extra_plugins: Vec::new(),
            validate: false,
            path_security: false,
            collect_capital_gains: false,
            plugin_max_time_secs: None,
            plugin_max_memory_mb: None,
            native_plugins_only: false,
            retain_source_text: true,
            retain_pre_booking_directives: false,
            retain_late_directives: false,
            retain_balances: false,
        }
    }
}

/// Errors that can occur during ledger processing.
#[derive(Debug, Error)]
pub enum ProcessError {
    /// Loading failed.
    ///
    /// Transparent: the message and source chain are the [`LoadError`]'s own.
    /// A `"loading failed: {0}"` message alongside `#[from]` (which makes the
    /// `LoadError` the source too) printed the whole load error twice under a
    /// chain printer such as `{e:#}` (#2515).
    #[error(transparent)]
    Load(#[from] LoadError),

    /// Booking/interpolation error.
    #[error("booking error: {message}")]
    Booking {
        /// Error message.
        message: String,
        /// Date of the transaction.
        date: rustledger_core::NaiveDate,
        /// Narration of the transaction.
        narration: String,
    },

    /// Plugin execution error.
    #[cfg(feature = "plugins")]
    #[error("plugin error: {0}")]
    Plugin(String),

    /// Validation error.
    #[cfg(feature = "validation")]
    #[error("validation error: {0}")]
    Validation(String),

    /// Plugin output conversion error.
    #[cfg(feature = "plugins")]
    #[error("failed to convert plugin output: {0}")]
    PluginConversion(String),
}

/// A balance assertion that FAILED, with the difference the checker computed.
///
/// One per failing assertion; a passing one produces no entry. That mirrors
/// beancount, whose checker sets `diff_amount` only on a failing entry and
/// leaves it `None` otherwise -- and it is why this cannot be derived from the
/// directive: a small non-zero difference inside the tolerance is a pass.
///
/// Captured during the loader's validation pass for the same reason
/// [`Ledger::capital_gains`] is: consumers read it rather than re-deriving the
/// balance, so `rledger check` and `#balances.discrepancy` cannot disagree
/// (#2180).
///
/// Empty when the loader ran without validation, in which case the column
/// reports NULL rather than a wrong number.
#[derive(Debug, Clone)]
pub struct BalanceDiscrepancy {
    /// The source identity `(file_id, span)` of the asserted directive, when
    /// validation received spanned input. It is the same location used to
    /// anchor the check diagnostic.
    pub source: Option<(u16, rustledger_core::Span)>,
    /// The `balance` directive's date.
    pub date: rustledger_core::NaiveDate,
    /// The asserted account.
    pub account: rustledger_core::Account,
    /// `computed - asserted`, in the asserted currency.
    pub amount: rustledger_core::Amount,
    /// The asserted number, i.e. the directive's own amount.
    ///
    /// Part of the identity, not payload: `(date, account, currency)` does not
    /// distinguish two assertions on the same account and currency on one
    /// date, and those can assert different amounts and so fail differently.
    pub asserted: rustledger_core::Decimal,
}

#[cfg(feature = "validation")]
fn failing_balance_discrepancies(
    actuals: &[rustledger_validate::BalanceActual],
) -> Vec<BalanceDiscrepancy> {
    actuals
        .iter()
        .filter(|actual| actual.exceeds_tolerance)
        .map(|actual| BalanceDiscrepancy {
            source: actual.source,
            date: actual.date,
            account: actual.account.clone(),
            amount: rustledger_core::Amount::new(actual.diff, actual.currency.clone()),
            asserted: actual.asserted,
        })
        .collect()
}

/// A fully processed ledger.
///
/// This is the result of loading and processing a beancount file,
/// equivalent to the tuple returned by Python's `loader.load_file()`.
#[derive(Debug)]
pub struct Ledger {
    /// Processed directives in source-faithful form: sorted by date,
    /// booked (cost specs resolved, interpolations applied), and
    /// plugin-rewritten. **`Pad` directives remain as `Pad`**; they
    /// are not pre-expanded into synthesized transactions.
    ///
    /// Consumers split into two groups:
    ///
    /// - **Source-faithful consumers** (stats, journal, formatter,
    ///   LSP, BQL `FROM #entries WHERE type = 'pad'` audits,
    ///   source-mapped diagnostics) iterate this field directly.
    ///   Pads count as Pads.
    /// - **Balance-computing consumers** (holdings, balances,
    ///   balsheet, networth, income, FFI `query.execute`/`batch`,
    ///   WASM `expandPads`/`query`) call [`Ledger::balance_view`]
    ///   to get the directive stream MERGED with synthesized P-flag
    ///   transactions for each pad-balance pair. This is the only
    ///   way to get pad effects into per-account inventory math.
    ///
    /// The two views are derived from the same source; there is no
    /// drift possible because [`Ledger::balance_view`] is a pure
    /// function of `self.directives`.
    pub directives: Vec<Spanned<Directive>>,
    /// Options parsed from the file.
    pub options: Options,
    /// Every plugin declaration of every file, in `file_id` order; the ones
    /// run are [`crate::plugins_in_run_order`]'s.
    pub plugins: Vec<Plugin>,
    /// Source map for error reporting.
    pub source_map: SourceMap,
    /// Errors encountered during processing.
    pub errors: Vec<LedgerError>,
    /// Display context for formatting numbers.
    pub display_context: DisplayContext,
    /// The ledger-wide booking method booking used: the file's
    /// `option "booking_method"` if set, else `LoadOptions::booking_method`
    /// (see [`Options::effective_booking_method`]). Per-account methods from
    /// `open` directives override it for their account.
    ///
    /// Anything that realizes balances from [`Self::directives`] must build
    /// its engine with this default, or it replays a ledger booked one way
    /// with another method (#2386); see
    /// `rustledger_booking::BookingEngine::for_ledger`.
    pub booking_method: rustledger_core::BookingMethod,
    /// Realized capital gains/losses, one per disposed tax lot, captured during
    /// the loader's single canonical booking pass (in booking order, with the
    /// ledger's own method, before `@@` normalization). Consumers — e.g. the
    /// capgains report — read these directly rather than re-booking the stream
    /// and re-deriving them, so they cannot drift from `rledger check`.
    ///
    /// Sales with a sale price and sales without one alike (#3358; see
    /// `rustledger_booking::CapitalGain`). Empty unless
    /// [`LoadOptions::collect_capital_gains`].
    pub capital_gains: Vec<rustledger_booking::CapitalGain>,
    /// Reductions without a sale price that are not transfers but whose
    /// realized gain booking could not attribute (#3358), so they are in no
    /// [`Self::capital_gains`] entry. A capital-gains report must count these
    /// rather than leave them out silently. Empty unless
    /// [`LoadOptions::collect_capital_gains`].
    pub unclassified_disposals: Vec<rustledger_booking::UnclassifiedDisposal>,
    /// Failing balance assertions and the difference the checker computed,
    /// one per failure. Empty when the loader ran without validation.
    ///
    /// Feeds `#balances.discrepancy` (#2180).
    pub balance_discrepancies: Vec<BalanceDiscrepancy>,
    /// The transactions booking refused, as indices into [`Self::directives`]
    /// (ascending). Each is there as written, unbooked, beside the booking
    /// failure that refused it ([`LedgerError::is_booking_failure`]).
    ///
    /// A validating load leaves these out of Late validation and reports the
    /// account errors Early held for them (#2686); nothing else about a
    /// booking failure stops validation. A surface that validates the
    /// finalized stream itself (WASM `validateSource` and `ParsedLedger`)
    /// reads this to set the same transactions aside, rather than skipping
    /// validation on a booking error, which `rledger check` does not (#2937).
    pub booking_refused: Vec<usize>,
    /// The directive stream Early validation runs on: sorted, synth plugins
    /// applied, not yet booked, so each posting is as written. Empty unless
    /// [`LoadOptions::retain_pre_booking_directives`] is set.
    ///
    /// A surface that validates the load itself runs the Early phase over
    /// this and the Late phase over [`Self::directives`] less
    /// [`Self::booking_refused`], the two streams the validating loader
    /// gives them; Early over the booked stream sees elided amounts already
    /// filled in and misses the `E3002` `rledger check` reports (#3001).
    pub pre_booking_directives: Vec<Spanned<Directive>>,
    /// The directive stream Late validation runs on: booked, regular plugins
    /// applied, the transactions booking refused ([`Self::booking_refused`])
    /// set aside, and `@@` totals still as written. Empty unless
    /// [`LoadOptions::retain_late_directives`] is set.
    ///
    /// A surface that validates the load itself runs the Late phase over
    /// this, as the validating loader does; [`Self::directives`] has its
    /// `@@` totals normalized to per-unit prices, whose rounded quotient the
    /// exact balance check weighs as an imbalance `check` does not report
    /// (#3604).
    pub late_directives: Vec<Spanned<Directive>>,
    /// Every account's inventory after booking, as
    /// [`rustledger_booking::account_balances`] returns it for
    /// [`Self::directives`]: taken from the engine that booked them rather
    /// than replayed through a second one.
    ///
    /// `None` unless [`LoadOptions::retain_balances`] is set, and also when it
    /// no longer describes `directives`: a regular plugin changed the stream,
    /// or booking refused a transaction. Pads are not in it: a consumer that
    /// needs their effect reads [`Self::balance_view`] and replays it.
    pub booked_balances: Option<rustledger_booking::Balances>,
}

impl Ledger {
    /// Whether a query or report over this ledger refuses to answer: one of
    /// its errors blocks queries ([`LedgerError::blocks_queries`]: a parse
    /// error, a file that could not be read or decrypted, a booking failure)
    /// or a rejected option would change its figures
    /// ([`Options::query_refusal`]: an invalid `booking_method` whose ledger
    /// is booked with a method other than the one it asked for, #2911).
    ///
    /// The whole rule, for every surface that answers queries over a loaded
    /// ledger, so none of them can apply half of it.
    #[must_use]
    pub fn blocks_queries(&self) -> bool {
        self.errors.iter().any(LedgerError::blocks_queries) || self.query_refusal().is_some()
    }

    /// The reason a rejected option stops queries over this ledger, as an
    /// error a surface can list beside its other errors: the refusal message
    /// of [`Options::query_refusal`], at the option's line, flagged so
    /// [`LedgerError::blocks_queries`] holds for it. `None` when no option
    /// refuses.
    ///
    /// For surfaces that report only `errors`, not the option warnings: the
    /// E7002 itself is on `options.warnings`, so a surface listing both must
    /// not list this as well. A query surface lists both through
    /// [`Self::query_option_errors`], which does that.
    #[must_use]
    pub fn query_refusal(&self) -> Option<LedgerError> {
        let rejected = self.options.query_refusal(self.booking_method)?;
        let mut err = LedgerError::error(
            "E7002",
            rejected.query_refusal_message(&self.booking_method.to_string()),
        )
        .with_phase("parse");
        err.option_refusal = true;
        if let Some(site) = &rejected.site {
            err = err.with_location(ErrorLocation {
                file: site.file.clone().into(),
                line: site.line,
                column: 1,
            });
        }
        Some(err)
    }

    /// The option diagnostics a query surface lists:
    /// [`option_warnings_to_errors`] over this ledger's options, with the
    /// E7002 of the rejected `booking_method` that refuses queries replaced
    /// by [`Self::query_refusal`], which names the same option at the same
    /// line and says why the query did not answer (#2911, #2929).
    ///
    /// One rule for every query surface over a source that loads, so none
    /// lists both and none lists the plain E7002 where the refusal belongs:
    /// the FFI's `query`, `query-file` and `session.query`, and WASM's
    /// `query`, `ParsedLedger.query`, `queryMultiFile` and `Ledger.query`,
    /// pinned to agree by the cases in `tests/query_option_errors/cases.rs`.
    /// A surface that reports a load (`rledger check`, the FFI's `load` and
    /// `info()`) lists the plain [`option_warnings_to_errors`].
    ///
    /// A source that fails to parse is loaded too (#2949), so this holds
    /// there as well, on every query surface: WASM's `queryMultiFile` too,
    /// which refused on a parse error before a `Ledger` existed and listed no
    /// option diagnostic (#2960).
    #[must_use]
    pub fn query_option_errors(&self) -> Vec<LedgerError> {
        let mut errors = option_warnings_to_errors(&self.options.warnings);
        if let (Some(rejected), Some(refusal)) = (
            self.options.query_refusal(self.booking_method),
            self.query_refusal(),
        ) {
            // The last E7002 for the rejected value at its site: the
            // rejection the refusal is about.
            let refused = self.options.warnings.iter().rposition(|w| {
                w.code == "E7002"
                    && w.option == rejected.key
                    && w.value == rejected.value
                    && w.site == rejected.site
            });
            match refused {
                Some(i) => errors[i] = refusal,
                None => errors.push(refusal),
            }
        }
        errors
    }

    /// Return the directive stream merged with synthesized
    /// pad-equivalent transactions, suitable for inventory /
    /// balance math.
    ///
    /// For each `Pad` directive followed (in date order) by a
    /// `Balance` assertion on the same account, a `Transaction`
    /// with `flag = 'P'` is added to the view carrying the
    /// postings needed to make the balance match. A multi-currency
    /// pad produces one synth transaction per currency.
    ///
    /// **Original `Pad` directives are preserved in the view.**
    /// Synth transactions are added alongside, not in place of.
    /// This matters for two reasons:
    ///
    /// 1. BQL queries against the `#entries` table
    ///    (`SELECT * FROM #entries WHERE type = 'pad'`) can still
    ///    enumerate the pad directives the user authored. A
    ///    REPLACE-style expansion would silently zero those out.
    ///    (BQL's default SELECT path operates on postings; pads
    ///    have no postings, so a default SELECT never matches them
    ///    regardless of this view shape.)
    /// 2. Multi-pad cases (issue #1300) produce exactly one synth
    ///    per pad-balance pair:
    ///    `rustledger_booking::process_pads` (which
    ///    `merge_with_padding` delegates to) only retains the most
    ///    recent same-account pad in its pending-pads map, so
    ///    earlier same-account pads are silently shadowed and
    ///    their `source_account` does NOT contribute to the synth.
    ///    The validator emits `E2003` for shadowed pads
    ///    independently; this view reflects only the effective pad.
    ///
    /// Inventory-walking consumers iterate `Directive::Transaction`
    /// and ignore `Pad` directives, so the preserved Pads are
    /// invisible to them.
    ///
    /// **When to use this vs. [`Ledger.directives`](Self::directives):**
    /// any consumer that maintains running per-account inventory
    /// state and asks "what is the balance" needs this view. Any
    /// consumer that asks "what did the user write" wants the raw
    /// `directives` field.
    ///
    /// # Performance
    ///
    /// Each call clones every source directive once (`O(n)`) and hands
    /// the owned vector to
    /// [`rustledger_booking::merge_with_padding_owned`], which moves it
    /// into the merged output instead of cloning it a second time, and
    /// places every pad synth in one pass (#2904). For short-lived CLI
    /// invocations the single clone is negligible. Long-lived
    /// processes (FFI servers, LSPs) that query the same ledger
    /// repeatedly should hoist the result above their loop.
    /// `TODO(perf):` memoize internally once a benchmark shows it
    /// matters.
    ///
    /// # Raw mode
    ///
    /// The padding is the ledger's ([`Options::padding`]): under
    /// `option "plugin_processing_mode" "raw"`, unless the file declares
    /// `plugin "beancount.ops.pad"`, beancount inserts none, and this view
    /// is the directives in date order (#3239).
    #[must_use]
    pub fn balance_view(&self) -> Vec<Directive> {
        let booked: Vec<Directive> = self.directives.iter().map(|s| s.value.clone()).collect();

        // Call the canonical view rather than re-deriving it. This used to
        // inline the merge so `booked` could be moved instead of cloned a
        // second time; `merge_with_padding_owned` gives the same saving
        // without the copy. The copy had already drifted: it still prepended
        // synths after the shared rule learned to place them relative to a
        // same-date `Balance`.
        debug_assert!(
            !booked.iter().any(|d| matches!(d, Directive::Transaction(t) if rustledger_booking::is_synthesized_pad(t))),
            "balance_view called on a Ledger whose directives already contain synth pad transactions",
        );
        rustledger_booking::merge_with_padding_owned(booked, self.options.padding())
    }
}

/// The option diagnostics (E7001 to E7011) [`Options::set_scoped_at`]
/// recorded in `warnings`, as [`LedgerError`]s a surface can list beside its
/// other errors.
///
/// The one mapping every reporting surface shares: `rledger check` (text and
/// JSON), the LSP, WASM (through its `From<LedgerError>`) and the FFI
/// (#2929). Each keeps its own wire type and converts from this, so none of
/// them decides anything about an option diagnostic on its own:
///
/// - severity is [`OptionWarning::is_error`] and phase
///   [`OptionWarning::phase`];
/// - the code is the warning's own, and the message is its text, the text
///   `rledger check` prints;
/// - the location is [`OptionWarning::site`]: the option's file and line,
///   column 1, as beancount locates option errors (#2925). A warning with no
///   site (one set through [`Options::set`]) has no location.
///
/// History, each a bug one surface had alone:
///
/// - E7009 went out as an error under a comment claiming parity with `check`
///   and the LSP, so a ledger the CLI called clean arrived carrying errors
///   (#2291). `is_error` moved onto the warning in #2292.
/// - The code survived only as an `[E7009] ` prefix on the message, so a
///   consumer branching on it had to parse it back out (#2297).
/// - `phase` was a `"parse"` literal on each surface; it moved onto `phase()`
///   in #2298.
/// - The mapping was private to one WASM entry point, so the others reported
///   no option diagnostics at all (#2299).
/// - Each surface placed them itself, and all of them at the top of the main
///   file, an included file's too (#2925).
///
/// [`OptionWarning`]: crate::OptionWarning
/// [`OptionWarning::is_error`]: crate::OptionWarning::is_error
/// [`OptionWarning::phase`]: crate::OptionWarning::phase
/// [`OptionWarning::site`]: crate::OptionWarning::site
/// [`Options::set`]: crate::Options::set
/// [`Options::set_scoped_at`]: crate::Options::set_scoped_at
#[must_use]
pub fn option_warnings_to_errors(warnings: &[crate::OptionWarning]) -> Vec<LedgerError> {
    warnings
        .iter()
        .map(|w| {
            let err = if w.is_error() {
                LedgerError::error(w.code, w.message.clone())
            } else {
                LedgerError::warning(w.code, w.message.clone())
            }
            .with_phase(w.phase());
            match &w.site {
                Some(site) => err.with_location(ErrorLocation {
                    file: std::path::PathBuf::from(&site.file),
                    line: site.line,
                    column: 1,
                }),
                None => err,
            }
        })
        .collect()
}

/// Unified error type for ledger processing.
///
/// This encompasses all error types that can occur during loading,
/// booking, plugin execution, and validation.
#[derive(Debug)]
#[non_exhaustive]
pub struct LedgerError {
    /// Error severity.
    pub severity: ErrorSeverity,
    /// Error code (e.g., "E0001", "W8002").
    pub code: String,
    /// Human-readable error message.
    pub message: String,
    /// Source location, if available.
    pub location: Option<ErrorLocation>,
    /// Byte span (inclusive start, exclusive end) in the source file,
    /// used by rich renderers (e.g. miette) to draw a snippet around
    /// the offending directive. Consumers that only need `file:line:col`
    /// should use `location`; those that want to show the surrounding
    /// source text want this.
    pub source_span: Option<(usize, usize)>,
    /// Source file ID — index into the ledger's [`SourceMap`]. Used
    /// alongside `source_span` for snippet rendering.
    pub file_id: Option<u16>,
    /// Processing phase that produced this error: "parse", "validate", or "plugin".
    pub phase: String,
    /// A suggested fix, rendered as a `help:` line by `rledger check` and in
    /// its JSON `hint` field (e.g. E8001's documents-folder hint, #2650).
    pub hint: Option<String>,
    /// Whether booking refused a transaction with this error, which leaves
    /// that transaction out of the booked stream. See
    /// [`Self::is_booking_failure`].
    booking_failure: bool,
    /// Whether a plugin failed to run or its output was discarded, so the
    /// directives may not be what the plugin would have made of them. See
    /// [`Self::is_plugin_failure`].
    plugin_failure: bool,
    /// Whether this is a load error that stops a query from answering
    /// ([`LoadError::blocks_queries`]). See [`Self::blocks_queries`].
    blocking_load: bool,
    /// Whether this is a load error. See [`Self::is_load_error`].
    load_error: bool,
    /// Whether this is [`Ledger::query_refusal`]: a rejected option that
    /// would change the ledger's figures. See [`Self::blocks_queries`].
    option_refusal: bool,
    /// Whether this booking failure restates a validator E3002. See
    /// [`Self::restates_ambiguous_elision`].
    restates_e3002: bool,
    /// Whether the validator reported this. See
    /// [`Self::is_validation_finding`].
    validation_finding: bool,
}

/// Error severity level.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorSeverity {
    /// Error - indicates a problem that should be fixed.
    Error,
    /// Warning - indicates a potential issue.
    Warning,
}

/// Source location for an error.
#[derive(Debug, Clone)]
pub struct ErrorLocation {
    /// File path, or the name of a placeholder location such as
    /// `<check_closing>`.
    pub file: std::path::PathBuf,
    /// Line number (1-indexed). A placeholder location's line is the one a
    /// plugin gave it, as beancount's, often 0 (#2713).
    pub line: usize,
    /// Column number (1-indexed), or 0 for a placeholder location, which has
    /// no text to count columns in.
    pub column: usize,
}

impl LedgerError {
    /// Create a new error with the given phase.
    pub fn error(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            severity: ErrorSeverity::Error,
            code: code.into(),
            message: message.into(),
            location: None,
            source_span: None,
            file_id: None,
            phase: "validate".to_string(),
            hint: None,
            booking_failure: false,
            plugin_failure: false,
            blocking_load: false,
            load_error: false,
            option_refusal: false,
            validation_finding: false,
            restates_e3002: false,
        }
    }

    /// Create a new warning.
    pub fn warning(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            severity: ErrorSeverity::Warning,
            code: code.into(),
            message: message.into(),
            location: None,
            source_span: None,
            file_id: None,
            phase: "validate".to_string(),
            hint: None,
            booking_failure: false,
            plugin_failure: false,
            blocking_load: false,
            load_error: false,
            option_refusal: false,
            validation_finding: false,
            restates_e3002: false,
        }
    }

    /// Attach a source span and file ID so rich renderers can draw a snippet.
    #[must_use]
    pub const fn with_source_span(mut self, span: (usize, usize), file_id: u16) -> Self {
        self.source_span = Some(span);
        self.file_id = Some(file_id);
        self
    }

    /// Whether this is booking refusing a transaction, which leaves the
    /// transaction unbooked: its lots did not resolve, so balances derived
    /// from the ledger leave it out.
    ///
    /// Not readable from the code. A booking failure carries the code
    /// [`rustledger_validate::ErrorCode::for_booking_failure`] gives it (an
    /// E4xxx lot-matching code, the code the LSP shows), else `BOOK`
    /// (#2631), and a validator can raise the same E4xxx codes without
    /// booking having refused anything. Interpolation refusing elided
    /// postings the validator already reported is that E3002 itself (#2998).
    #[must_use]
    pub const fn is_booking_failure(&self) -> bool {
        self.booking_failure
    }

    /// Make this validator E3002 the booking failure for the transaction
    /// booking refused for the same reason (#2998): interpolation could not
    /// solve the elided postings E3002 names. One error then reports both,
    /// as beancount reports one, and it is no longer only a finding about
    /// the ledger as written ([`Self::is_validation_finding`]): booking left
    /// the transaction out.
    const fn mark_booking_refusal(&mut self) {
        self.booking_failure = true;
        self.validation_finding = false;
    }

    /// Whether this booking failure is interpolation refusing elided postings
    /// the validator reports as E3002
    /// ([`rustledger_booking::BookingError::restates_ambiguous_elision`],
    /// #2998). A load that validated never reports it (its E3002 is the
    /// booking failure instead); a load without validation reports it, since
    /// nothing else does. A surface that validates such a load itself, and so
    /// reports the E3002, leaves this one out of its diagnostics, as
    /// `rledger check` does; it still stops queries ([`Self::blocks_queries`]).
    #[must_use]
    pub const fn restates_ambiguous_elision(&self) -> bool {
        self.restates_e3002
    }

    /// Whether a plugin failed rather than reported a finding: it could not
    /// be resolved (not found, a runtime this build lacks, a path outside
    /// the ledger), it failed while running, its output was discarded (an
    /// op set that does not cover its input, an entry that is not valid), or
    /// a native plugin could not do its work and returned its input as it
    /// was (a config it cannot use, a pattern it cannot evaluate:
    /// `rustledger_plugin::PluginError::failed`). The directives are then
    /// not what the plugin would have made of them.
    ///
    /// The error code does not tell them apart: a plugin's own findings
    /// (`check_commodity`, `leafonly`) are `PLUGIN` errors too, and leave the
    /// directives as the plugin returned them.
    #[must_use]
    pub const fn is_plugin_failure(&self) -> bool {
        self.plugin_failure
    }

    /// Whether the validator reported this (the Early and Late validation
    /// passes and their finalize step), not the load, booking or a plugin.
    ///
    /// A finding describes the ledger as written; it does not make the
    /// booked directives unsound to work with. A surface that runs more work
    /// over a validated load (the FFI's host plugins, #2935) gates on the
    /// other errors only, so a failed `balance` does not stop that work. The
    /// code does not tell them apart: booking raises the validator's E4xxx
    /// codes too ([`Self::is_booking_failure`]).
    #[must_use]
    pub const fn is_validation_finding(&self) -> bool {
        self.validation_finding
    }

    /// Mark this error as a plugin failure ([`Self::is_plugin_failure`]).
    #[cfg(feature = "plugins")]
    #[must_use]
    const fn with_plugin_failure(mut self) -> Self {
        self.plugin_failure = true;
        self
    }

    /// Whether this error stops a query over the ledger from answering: a
    /// load error that blocks ([`LoadError::blocks_queries`]: a parse error,
    /// a decryption failure, an I/O error other than not-found), a booking
    /// failure ([`Self::is_booking_failure`]), or the refusal
    /// [`Ledger::query_refusal`] makes for a rejected `booking_method`. Every
    /// other error, including the other load errors (an include of a missing
    /// file, an include cycle, ...), a validation error and a plugin error, is
    /// reported beside the rows.
    ///
    /// The rule for every file-based query surface (#2861); see
    /// [`LoadError::blocks_queries`] for the rule and where it differs from
    /// `bean-query`.
    #[must_use]
    pub const fn blocks_queries(&self) -> bool {
        self.blocking_load || self.booking_failure || self.option_refusal
    }

    /// Whether this is a load error ([`load_error_to_ledger_error`]): a file
    /// or include the loader could not read (E0001-E0007), or a file's parse
    /// errors folded into one (`LOAD`). Tells them apart from the other
    /// parse-phase errors, which a code prefix cannot do reliably.
    #[must_use]
    pub const fn is_load_error(&self) -> bool {
        self.load_error
    }

    /// Set the processing phase for this error.
    #[must_use]
    pub fn with_phase(mut self, phase: impl Into<String>) -> Self {
        self.phase = phase.into();
        self
    }

    /// Add a location to this error.
    #[must_use]
    pub fn with_location(mut self, location: ErrorLocation) -> Self {
        self.location = Some(location);
        self
    }
}

/// A load error as every surface reports it: `rledger check`, the LSP, WASM
/// and the FFI component all take it from here, so its code, wording, hint and
/// place are decided once.
///
/// The code is [`LoadError::code`], the one `rledger explain` documents
/// (E0001 an unreadable file, E0002 an include cycle, E0003 a confined
/// include path, E0004 a duplicate include or a file that cannot be
/// decrypted, E0005 a glob without a match, E0006 a glob that cannot be
/// expanded, E0007 too many files). It is placed:
///
/// - an unreadable include, an include cycle, an include outside the ledger's
///   directory and an include glob that matches nothing or cannot be
///   expanded, on the `include` line that caused it, in the file that holds
///   it (#2959, #3238); an unreadable file with no
///   include site on line 1 of that file, and a cycle with no site on line 1
///   of its first file;
/// - a duplicate include on line 1 of the file included twice, the file the
///   message names;
/// - a file that cannot be decrypted on line 1 of that file;
/// - the others nowhere, which a surface shows in the main file.
///
/// Until this was the one renderer, `check` rendered load errors itself, with
/// these codes, while `process` gave every one the code `LOAD` and placed a
/// duplicate include nowhere, so the editor and the libraries disagreed with
/// `check` (found by `rustledger-surface-parity-tests`). The folded `parse
/// errors in <path>` of a file whose parse errors a surface did not take out
/// ([`LoadResult::take_parse_errors`]) keeps the code `LOAD`: its errors are
/// each reported with their own `P` code by every surface.
#[must_use]
pub fn load_error_to_ledger_error(load_err: &LoadError, source_map: &SourceMap) -> LedgerError {
    let at_line_one = |file: &std::path::Path| ErrorLocation {
        file: file.to_path_buf(),
        line: 1,
        column: 1,
    };
    let message = match load_err {
        LoadError::Io {
            path,
            error,
            include_site: Some(_),
        } => format!("failed to read included file {}: {error}", path.display()),
        LoadError::Io { error, .. } => format!("failed to read file: {error}"),
        LoadError::Decryption { message, .. } => format!("failed to decrypt: {message}"),
        other => other.to_string(),
    };
    let mut err = LedgerError::error(load_err.code(), message).with_phase("parse");
    err.blocking_load = load_err.blocks_queries();
    err.load_error = true;
    err.hint = load_err.hint().map(str::to_string);
    if let Some(site) = load_err.include_site() {
        // Prefer the source map for line/col so byte spans stay
        // authoritative, located by the rule every surface shares.
        if let Some(location) = source_map.locate(site.file_id, site.span.start()) {
            err = err
                .with_location(location)
                .with_source_span((site.span.start(), site.span.end()), site.file_id);
        } else {
            err = err.with_location(at_line_one(&site.file));
        }
        return err;
    }
    match load_err {
        LoadError::Io { path, .. } | LoadError::Decryption { path, .. } => {
            err.with_location(at_line_one(path))
        }
        LoadError::IncludeCycle { cycle, .. } => match cycle.first() {
            Some(first) => err.with_location(at_line_one(std::path::Path::new(first))),
            None => err,
        },
        LoadError::DuplicateInclude { path } => {
            err.with_location(at_line_one(std::path::Path::new(path)))
        }
        _ => err,
    }
}

/// Process a raw load result into a fully processed ledger.
///
/// Pipeline (see numbered comments below for the rationale of each step):
///
/// ```text
///   1. sort                         (canonical display order)
///   2. synth plugins                (document_discovery)
///   3. Early validation             (structural; posting account errors held,
///                                    judged against the opens `auto_accounts`
///                                    will insert: `early_validation_view`)
///   4. booking                      (cost spec resolution, interpolation)
///   5. partition                    (set aside failed-booking txns)
///   6. regular plugins              (file plugins + extras, `auto_accounts`
///                                    included, in declared order, on booked
///                                    only)
///   7. Late validation              (accounts, balance, currency, inventory, on
///                                    what the regular plugins produced)
///   8. finalize                     (unused pads; held errors late never saw)
///   9. re-merge                     (booked + failed → final Ledger.directives)
/// ```
pub fn process(raw: LoadResult, options: &LoadOptions) -> Result<Ledger, ProcessError> {
    // The fast-path setting booking and validation read (`rustledger_core::fast_paths`).
    crate::fast_paths::ensure_installed();
    let mut errors: Vec<LedgerError> = Vec::new();

    // Convert load errors to ledger errors (parse phase), through the one
    // renderer every surface shares. Iterate by reference so `raw` stays
    // borrowable for the rest of the pipeline (the phase transitions and
    // validator setup below borrow it).
    for load_err in &raw.errors {
        errors.push(load_error_to_ledger_error(load_err, &raw.source_map));
    }

    // Phase-typed pipeline (issue #1166). The phantom-typed
    // `Directives<P>` wrapper makes the sequence
    //
    //     Raw → Sorted → Synthed → EarlyValidated → Booked
    //         → RegularPluginsApplied → LateValidated → Finalized
    //
    // a compile-time property of the type system. Each transition
    // method consumes one phase and produces the next; the compiler
    // rejects any call-site that drops a phase, swaps two, or invokes
    // a later phase on raw input. See `crates/rustledger-loader/src/phase.rs`.
    //
    // The transitions themselves wrap the existing subsystem entry
    // points (`run_booking`, `run_plugins`, validators) without
    // changing their semantics — this PR is the structural refactor
    // only; behavior is bit-identical to the pre-#1166 pipeline.

    // Resolve the effective booking method once, before the pipeline
    // starts, so both the validator (early/late phases — needs it to
    // seed each opened account's per-account booking method, see
    // issue #1182) and the booking engine see the same value. File-
    // level `option "booking_method"` wins when explicitly set;
    // otherwise the API-level `LoadOptions.booking_method` is used.
    let effective_booking_method = resolve_effective_booking_method(&raw, options);

    #[cfg(feature = "validation")]
    let validation_session = if options.validate {
        Some(rustledger_validate::ValidationSession::new(
            build_validation_options(
                &raw.options,
                &raw.source_map,
                &raw.filesystem,
                effective_booking_method,
            ),
        ))
    } else {
        None
    };

    // Compute `today` once for both phases — avoids a midnight-crossing
    // race where Early and Late could disagree on what day it is, and
    // gives `FutureDate` warnings a single coherent reference point.
    //
    // Only when the session reads it (`reads_today`): the local date loads
    // the system time zone, which walks the whole zoneinfo database, and
    // without `warn_future_dates` no phase looks at it.
    #[cfg(feature = "validation")]
    let today = if validation_session
        .as_ref()
        .is_some_and(rustledger_validate::ValidationSession::reads_today)
    {
        jiff::ZonedDateTime::now().date()
    } else {
        rustledger_core::NaiveDate::MAX
    };

    let synthed = crate::Directives::<crate::Raw>::from_parser(raw.directives)
        .sort()
        .apply_synth_plugins(
            &raw.plugins,
            &raw.options,
            options,
            &raw.source_map,
            &mut errors,
        )?;

    // The validation feature changes `early_validate`'s shape: with
    // it on we thread the `Option<ValidationSession<Pending>>` in and
    // catch the returned `Option<ValidationSession<EarlyDone>>` for
    // `late_validate` (typestate-moved per #1236); without it we just
    // get the next-phase `Directives` back. Branching here keeps each
    // cfg's signature small and prevents the call site from having to
    // know the typestate phase parameters in the disabled case.
    // The stream Early judges posting accounts against: the stream itself,
    // or a view with the opens `auto_accounts` will insert after booking
    // (`early_validation_view`).
    #[cfg(feature = "plugins")]
    let early_view = early_validation_view(
        synthed.as_slice(),
        &raw.plugins,
        &raw.options,
        options,
        &raw.source_map,
    );
    #[cfg(not(feature = "plugins"))]
    let early_view: Option<Vec<Spanned<Directive>>> = None;

    // Where the findings of validation, booking and the regular plugins
    // begin: everything after the load and the synth plugins.
    let findings_start = errors.len();
    #[cfg(feature = "validation")]
    let (directives, validation_session) = synthed.early_validate(
        validation_session,
        early_view.as_deref(),
        today,
        &raw.source_map,
        &mut errors,
    );
    #[cfg(not(feature = "validation"))]
    let directives = synthed.early_validate(&raw.source_map, &mut errors);

    // The stream Early validated, for a caller that validates the load itself
    // (#3001): booking below consumes it.
    let pre_booking_directives = if options.retain_pre_booking_directives {
        early_view.unwrap_or_else(|| directives.as_slice().to_vec())
    } else {
        Vec::new()
    };

    // Capture realized capital gains produced by the canonical booking pass, but
    // only when the caller asked for them (the capgains report) — no consumer pays
    // to retain them otherwise.
    let mut capital_gains: Vec<rustledger_booking::CapitalGain> = Vec::new();
    let mut unclassified_disposals: Vec<rustledger_booking::UnclassifiedDisposal> = Vec::new();
    // Interpolation quantizes solved amounts against the transaction's balance
    // tolerance, so the booking pass needs the ledger's own tolerance knobs —
    // the same three the balance validator reads. Left on defaults, a ledger
    // that customizes them would interpolate to one grid and be validated
    // against another.
    let tolerance_policy = rustledger_booking::TolerancePolicy {
        multiplier: raw.options.inferred_tolerance_multiplier,
        infer_from_cost: raw.options.infer_tolerance_from_cost,
        defaults: raw.options.inferred_tolerance_default.clone(),
    };
    // Booking marks the postings it interpolates for the regular plugins
    // (#2653), which `run_plugins` removes once they have run; when no
    // plugin can run there is nothing to mark for.
    #[cfg(feature = "plugins")]
    let mark_interpolated =
        (options.run_plugins && !raw.plugins.is_empty()) || !options.extra_plugins.is_empty();
    #[cfg(not(feature = "plugins"))]
    let mark_interpolated = false;
    // Whether Early validation ran and so reported every ambiguous elision as
    // E3002; only then may booking leave out the failure that restates it
    // (#2998). Without validation the booking failure is the only report.
    #[cfg(feature = "validation")]
    let elision_validated = validation_session.is_some();
    #[cfg(not(feature = "validation"))]
    let elision_validated = false;
    // Every account's inventory after booking, when the caller keeps it
    // (`LoadOptions::retain_balances`): what `account_balances` would replay.
    let mut booked_balances: Option<rustledger_booking::Balances> = None;
    let (booked, failed, booking_record) = directives.book(
        effective_booking_method,
        tolerance_policy,
        raw.options.use_total_cost_lot_matching,
        mark_interpolated,
        elision_validated,
        &mut errors,
        options.collect_capital_gains.then(|| GainsSink {
            gains: &mut capital_gains,
            unclassified: &mut unclassified_disposals,
            account_types: raw.options.to_account_types(),
        }),
        options.retain_balances.then_some(&mut booked_balances),
        &raw.source_map,
    );

    let (regular_applied, booking_record) = booked.apply_regular_plugins(
        booking_record,
        mark_interpolated,
        &raw.plugins,
        &raw.options,
        options,
        &raw.source_map,
        &mut errors,
    )?;
    // Booking's inventories describe the stream booking produced, as its record
    // does (`rustledger_booking::BookingRecord`): a regular plugin that changed
    // the stream dropped the record, and the inventories go with it.
    if booking_record.is_none() {
        booked_balances = None;
    }

    #[cfg(feature = "validation")]
    let (late_validated, balance_discrepancies) = regular_applied.late_validate(
        validation_session,
        &failed,
        booking_record,
        today,
        &raw.source_map,
        &mut errors,
    );
    #[cfg(not(feature = "validation"))]
    let (late_validated, balance_discrepancies) =
        regular_applied.late_validate(booking_record, &raw.source_map, &mut errors);

    // The stream Late validated, before `finalize` normalizes its `@@`
    // totals, for a caller that validates the load itself (#3604).
    let late_directives = if options.retain_late_directives {
        late_validated.as_slice().to_vec()
    } else {
        Vec::new()
    };
    let (finalized, booking_refused) = late_validated.finalize(failed);
    order_findings_as_beancount(
        &mut errors[findings_start..],
        &close_locations(finalized.as_slice()),
    );

    // The text's last consumer was the pipeline above: every error location
    // is resolved by now. Drop it here when the caller asked for the memory
    // back (`LoadOptions::retain_source_text: false`).
    let mut source_map = raw.source_map;
    if !options.retain_source_text {
        source_map.drop_text();
    }

    Ok(Ledger {
        directives: finalized.into_inner(),
        options: raw.options,
        plugins: raw.plugins,
        source_map,
        errors,
        display_context: raw.display_context,
        booking_method: effective_booking_method,
        capital_gains,
        unclassified_disposals,
        balance_discrepancies,
        booking_refused,
        pre_booking_directives,
        late_directives,
        booked_balances,
    })
}

/// Resolve the booking method from `LoadOptions` + file-level option.
///
/// Factored out of `process()` so both the validator session (which
/// needs it to seed per-account booking) and the booking engine see
/// the same value. File-level `option "booking_method"` wins when
/// explicitly set; otherwise the API-level default is used.
fn resolve_effective_booking_method(
    raw: &LoadResult,
    options: &LoadOptions,
) -> rustledger_core::BookingMethod {
    raw.options.effective_booking_method(options.booking_method)
}

// ============================================================================
// Phase transitions
// ============================================================================
//
// Each transition consumes a `Directives<P>` of one phase and
// produces a `Directives<NextP>` of the next phase. Bodies wrap the
// existing subsystem calls (`run_booking`, `run_plugins`, validators)
// without changing their semantics — only the type-level sequencing
// is new. See `phase.rs` for the phase markers and overall rationale.

/// Canonical display-order sort key.
///
/// `(date, priority, has_source_location, file_id, span.start)`.
/// What BQL / JSON / format output expects. Used by `sort` (initial
/// ordering) and `finalize` (re-sort after merging failed bookings and
/// plugin-inserted entries back in).
///
/// An entry with no source location (`SYNTHESIZED_FILE_ID`, e.g. an `open`
/// a plugin inserted without a filename) sorts FIRST among entries of the
/// same `(date, priority)`. Beancount sorts by `(date, type, lineno)` and a
/// synthesized entry has `lineno` 0, so it lands first there too. Before
/// #2553 the sentinel id `u16::MAX` itself was the key, which put such
/// entries LAST: an artifact of the sentinel's value, not a decision. The
/// sentinel is unchanged; only its rank here is.
///
/// Entries with a real file keep rledger's file order `(file_id,
/// span.start)`. Beancount's own key ignores the file and interleaves
/// files by line number; that is deliberately NOT adopted, since file order
/// is what booking walks.
///
/// Booking order cannot change with this rank for a loaded ledger. The key
/// runs at `sort`, on the loader's parser output (every entry has a real
/// file), and at `finalize`, after booking. In between, only the
/// pre-booking synth plugin (`document_discovery`) can insert entries, and
/// it inserts `document`s, which do not book. Only a caller that hands [`process`] a hand-built `LoadResult`
/// holding a synthesized cost-bearing transaction could see it book ahead of
/// a same-date source transaction, which is where beancount books it too.
///
/// This is the ONE definition of the order. The LSP books its overlay of
/// open buffers in it too (`rustledger-lsp`'s `run_ledger_validation`), so
/// the editor books same-date entries in the order `rledger check` does; it
/// used to keep a hand-synced copy (#2655).
pub type CanonicalSortKey = (
    rustledger_core::NaiveDate,
    rustledger_core::DirectivePriority,
    bool,
    u16,
    usize,
);

/// The [`CanonicalSortKey`] of `d`: the order the loader sorts directives
/// into before booking and for output.
#[inline]
#[must_use]
pub const fn canonical_sort_key(d: &Spanned<Directive>) -> CanonicalSortKey {
    (
        d.value.date(),
        d.value.priority(),
        // `false` sorts before `true`: no location first. A placeholder
        // location (`<check_closing>:0`, #2713) is no place in a file either,
        // and beancount sorts its line 0 first too.
        rustledger_parser::is_source_file_id(d.file_id),
        d.file_id,
        d.span.start(),
    )
}

impl crate::Directives<crate::Raw> {
    /// Sort directives into canonical display order — see
    /// [`canonical_sort_key`].
    ///
    /// Booking needs a different iteration order (augmentations
    /// BEFORE reductions on the same `(date, priority)`) but doesn't
    /// need the underlying vec reordered — `run_booking` walks via
    /// a transient `Vec<usize>` index. This sort goes once, here,
    /// and the display order survives the rest of the pipeline.
    #[must_use]
    pub(crate) fn sort(mut self) -> crate::Directives<crate::Sorted> {
        self.as_vec_mut().sort_by_key(canonical_sort_key);
        crate::Directives::new_unchecked(std::mem::take(self.as_vec_mut()))
    }
}

impl crate::Directives<crate::Sorted> {
    /// Run the synth-only plugin (`document_discovery`) BEFORE early
    /// validation and booking, so its Documents are in the stream from the
    /// start, as beancount runs it first (`PLUGINS_PRE`).
    ///
    /// Only this narrow synth subset runs here; everything else
    /// waits until after booking (post-booking plugin pass) so
    /// cost-spec-reading plugins see filled-in per-unit values on
    /// `CostNumber::PerUnitFromTotal`. See `PluginPass` rustdoc for
    /// the detailed split rationale.
    pub(crate) fn apply_synth_plugins(
        mut self,
        plugins: &[crate::Plugin],
        file_options: &crate::Options,
        options: &LoadOptions,
        source_map: &SourceMap,
        errors: &mut Vec<LedgerError>,
    ) -> Result<crate::Directives<crate::Synthed>, ProcessError> {
        // `run_plugins` early-returns when no plugin entry matches the
        // pass; no outer gate needed (and any outer gate risked
        // missing one of the synth triggers — document_discovery via
        // `option "documents"`).
        #[cfg(feature = "plugins")]
        run_plugins(
            self.as_vec_mut(),
            plugins,
            file_options,
            options,
            source_map,
            errors,
            PluginPass::PreBookingSynth,
        )?;
        // Suppress unused-arg warnings when `plugins` feature is off.
        #[cfg(not(feature = "plugins"))]
        {
            let _ = (plugins, file_options, options, source_map, errors);
        }
        Ok(crate::Directives::new_unchecked(std::mem::take(
            self.as_vec_mut(),
        )))
    }
}

impl crate::Directives<crate::Synthed> {
    /// Run the early-phase validators. Structural errors are collected
    /// into `errors` (via the `LedgerError` stream); posting account
    /// errors are held in the session for late / finalize (account-name
    /// checks run on what the regular plugins produce, #2648). The
    /// directive list itself is unchanged by validation.
    ///
    /// Runs on pre-booking directives, AFTER the synth plugin, and on the
    /// view with `auto_accounts`' opens when it runs, so the held account
    /// judgments see the Opens that plugin will insert after booking. This is what lets booking match Python's "prune
    /// zero-interp postings" behavior without losing E1001 on the
    /// elided-zero-to-unopened-account case (rustledger#877).
    ///
    /// `view`, when given, is the stream Early runs on in place of this one
    /// (see [`early_validation_view`]); the directives returned are still
    /// this stream's.
    #[cfg(feature = "validation")]
    pub(crate) fn early_validate(
        mut self,
        validation_session: Option<
            rustledger_validate::ValidationSession<rustledger_validate::Pending>,
        >,
        view: Option<&[Spanned<Directive>]>,
        today: rustledger_core::NaiveDate,
        source_map: &SourceMap,
        errors: &mut Vec<LedgerError>,
    ) -> (
        crate::Directives<crate::EarlyValidated>,
        Option<rustledger_validate::ValidationSession<rustledger_validate::EarlyDone>>,
    ) {
        // Typestate move: consume `Pending`, return `EarlyDone`. The
        // session must be threaded by value rather than `&mut`-borrowed
        // because the phase parameter on `ValidationSession<P>` changes
        // as a result of the call (#1236). The caller in `process()`
        // captures the returned session and passes it to
        // `late_validate`.
        let session_out = validation_session.map(|session| {
            let stream = view.unwrap_or_else(|| self.as_slice());
            let (session, phase_errors) = session.run_early_spanned(stream, today);
            ledger_errors_extend(errors, &phase_errors, source_map);
            session
        });
        (
            crate::Directives::new_unchecked(std::mem::take(self.as_vec_mut())),
            session_out,
        )
    }

    #[cfg(not(feature = "validation"))]
    pub(crate) fn early_validate(
        mut self,
        source_map: &SourceMap,
        errors: &mut Vec<LedgerError>,
    ) -> crate::Directives<crate::EarlyValidated> {
        let _ = (source_map, errors);
        crate::Directives::new_unchecked(std::mem::take(self.as_vec_mut()))
    }
}

impl crate::Directives<crate::EarlyValidated> {
    /// Run booking/interpolation. Returns the successfully-booked
    /// directives plus a typed wrapper holding failed transactions.
    ///
    /// Failed transactions are in pre-booking shape (unresolved cost
    /// specs, unfilled elided slots, possibly unbalanced); they
    /// don't flow into regular plugins or Late validation — booking
    /// already reported the root cause and the downstream checks
    /// would cascade misleading errors. They get re-merged at
    /// [`crate::Directives::<crate::LateValidated>::finalize`].
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn book(
        mut self,
        effective_method: rustledger_core::BookingMethod,
        tolerance_policy: rustledger_booking::TolerancePolicy,
        total_cost_lot_matching: bool,
        mark_interpolated: bool,
        elision_validated: bool,
        errors: &mut Vec<LedgerError>,
        gains: Option<GainsSink<'_>>,
        balances: Option<&mut Option<rustledger_booking::Balances>>,
        source_map: &SourceMap,
    ) -> (
        crate::Directives<crate::Booked>,
        crate::phase::FailedBookings,
        rustledger_booking::BookingRecord,
    ) {
        let (booked, failed, record) = run_booking(
            std::mem::take(self.as_vec_mut()),
            effective_method,
            tolerance_policy,
            total_cost_lot_matching,
            mark_interpolated,
            elision_validated,
            errors,
            gains,
            balances,
            source_map,
        );
        (
            crate::Directives::new_unchecked(booked),
            crate::phase::FailedBookings::new(failed),
            record,
        )
    }
}

impl crate::Directives<crate::Booked> {
    /// Run post-booking plugins — file-declared + CLI extras.
    /// Cost-spec-reading plugins (`implicit_prices`,
    /// `capital_gains_classifier`, `check_average_cost`,
    /// `sell_gains`, `unrealized`, `valuation`) see filled-in
    /// per-unit values on `CostNumber::PerUnitFromTotal` because
    /// booking has run.
    ///
    /// Matches Python beancount's plugins-after-booking ordering
    /// and closes rustledger#1117. Failed transactions were
    /// partitioned out by `book`; plugins only see
    /// successfully-booked input.
    ///
    /// Hands `record` (what booking established about the stream, for the
    /// late validator) back only when the plugins left the stream unchanged
    /// (`run_plugins_reporting_change`): a record describes the stream
    /// booking produced and no other, so after any change the validator
    /// recomputes everything itself.
    ///
    /// `marked` is whether booking put its interpolation marks on (it was
    /// asked to, `with_interpolated_marks`): without them, and with the
    /// stream as booking left it, no posting carries one, and the pass that
    /// removes them is skipped (`FastPath::AutomaticMetaSkip`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn apply_regular_plugins(
        mut self,
        record: rustledger_booking::BookingRecord,
        marked: bool,
        plugins: &[crate::Plugin],
        file_options: &crate::Options,
        options: &LoadOptions,
        source_map: &SourceMap,
        errors: &mut Vec<LedgerError>,
    ) -> Result<
        (
            crate::Directives<crate::RegularPluginsApplied>,
            Option<rustledger_booking::BookingRecord>,
        ),
        ProcessError,
    > {
        // `run_plugins` early-returns when no plugin entry matches
        // the pass; no outer gate needed.
        #[cfg(feature = "plugins")]
        let changed = run_plugins_reporting_change(
            self.as_vec_mut(),
            plugins,
            file_options,
            options,
            source_map,
            errors,
            PluginPass::PostBooking,
            marked,
        )?;
        #[cfg(not(feature = "plugins"))]
        let changed = {
            let _ = (plugins, file_options, options, source_map, errors, marked);
            false
        };
        Ok((
            crate::Directives::new_unchecked(std::mem::take(self.as_vec_mut())),
            (!changed).then_some(record),
        ))
    }
}

impl crate::Directives<crate::RegularPluginsApplied> {
    /// Run the late-phase validators on booked + plugin-processed
    /// directives. Reuses the `ValidationSession` from
    /// `early_validate` so account / commodity / pad bookkeeping
    /// carries forward.
    ///
    /// `failed` is what booking refused: the session reports the account
    /// errors early held for those transactions, which late never sees, and
    /// drops the ones of transactions a regular plugin deleted (#2686).
    ///
    /// The findings are appended in the validator's order; `process` then
    /// lists them in beancount's ([`order_findings_as_beancount`]).
    #[cfg(feature = "validation")]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn late_validate(
        mut self,
        validation_session: Option<
            rustledger_validate::ValidationSession<rustledger_validate::EarlyDone>,
        >,
        failed: &crate::phase::FailedBookings,
        record: Option<rustledger_booking::BookingRecord>,
        today: rustledger_core::NaiveDate,
        source_map: &SourceMap,
        errors: &mut Vec<LedgerError>,
    ) -> (
        crate::Directives<crate::LateValidated>,
        Vec<BalanceDiscrepancy>,
    ) {
        // Typestate move: consume `EarlyDone`, drive through `LateDone`
        // to `finalize()`. The compile-time enforcement here is that
        // we cannot call `late_validate` with a fresh `Pending` session
        // (no `From<Pending>` to `EarlyDone`), so the loader caller
        // must have routed the session through `early_validate` first
        // (#1236).
        let mut discrepancies = Vec::new();
        if let Some(mut session) = validation_session {
            for refused in failed.as_slice() {
                session.note_refused_by_booking(refused);
            }
            // What booking computed on this very stream, which late then
            // reads instead of recomputing (`rustledger_booking::BookingRecord`).
            // A fast path (`FastPath::ValidateBookingReuse`): off, late
            // recomputes both.
            if let Some(record) = record.filter(|_| {
                rustledger_core::fast_paths::on(
                    rustledger_core::fast_paths::FastPath::ValidateBookingReuse,
                )
            }) {
                session.reuse_booking(record);
            }
            let (session, phase_errors) = session.run_late_spanned(self.as_slice(), today);
            ledger_errors_extend(errors, &phase_errors, source_map);
            // Harvested BEFORE `finalize()` consumes the session. Only the
            // failing assertions: a passing one has no discrepancy to report,
            // which is what beancount's `diff_amount` does too (#2180).
            discrepancies = failing_balance_discrepancies(session.balance_actuals());
            let finalize_errors = session.finalize();
            ledger_errors_extend(errors, &finalize_errors, source_map);
        }
        (
            crate::Directives::new_unchecked(std::mem::take(self.as_vec_mut())),
            discrepancies,
        )
    }

    #[cfg(not(feature = "validation"))]
    pub(crate) fn late_validate(
        mut self,
        record: Option<rustledger_booking::BookingRecord>,
        source_map: &SourceMap,
        errors: &mut Vec<LedgerError>,
    ) -> (
        crate::Directives<crate::LateValidated>,
        Vec<BalanceDiscrepancy>,
    ) {
        let _ = (source_map, errors, record);
        // No validator, so nothing computed the differences. Empty rather
        // than wrong: `#balances.discrepancy` reports NULL.
        (
            crate::Directives::new_unchecked(std::mem::take(self.as_vec_mut())),
            Vec::new(),
        )
    }
}

impl crate::Directives<crate::LateValidated> {
    /// Re-merge failed (un-booked) transactions back into the
    /// directive list for output. The user wrote them and expects
    /// to see them in `Ledger.directives`; we kept them isolated
    /// from post-booking processing.
    ///
    /// Re-sorts to restore canonical display order — `booked`
    /// retained order during plugin transformation; the sort
    /// restores the failed entries' positions.
    ///
    /// Also returns where the failed entries landed: their indices in the
    /// finalized stream, ascending ([`Ledger::booking_refused`]).
    pub(crate) fn finalize(
        mut self,
        failed: crate::phase::FailedBookings,
    ) -> (crate::Directives<crate::Finalized>, Vec<usize>) {
        let mut v = std::mem::take(self.as_vec_mut());
        let failed = failed.into_inner();
        let mut refused = Vec::new();
        if failed.is_empty() {
            v.sort_by_key(canonical_sort_key);
        } else {
            // Tag each entry with whether booking refused it, so the sort
            // carries the tag along: the same stable sort on the same key as
            // the untagged branch, so the order is the same.
            let mut tagged: Vec<(Spanned<Directive>, bool)> = v
                .into_iter()
                .map(|d| (d, false))
                .chain(failed.into_iter().map(|d| (d, true)))
                .collect();
            tagged.sort_by_key(|(d, _)| canonical_sort_key(d));
            refused = tagged
                .iter()
                .enumerate()
                .filter_map(|(i, (_, refused))| refused.then_some(i))
                .collect();
            v = tagged.into_iter().map(|(d, _)| d).collect();
        }

        // Normalize `@@` total prices to per-unit (`@`) as the final pipeline
        // step. This runs AFTER Late validation, so exact totals still survived
        // for the precise balance-residual check (#1240) — which is the entire
        // reason normalization is deferred rather than done during booking.
        //
        // Doing it HERE, in the one transition that produces `Finalized` (the
        // only publicly-exposed phase), makes "prices are normalized" an
        // invariant of every loaded `Ledger`: `rledger check`, the FFI/MCP
        // component, and BQL all get it by construction, and none can drift by
        // forgetting to normalize. It was previously bolted onto the CLI `check`
        // path only, so the FFI surface silently regressed to exposing raw `@@`
        // totals when it moved onto this shared pipeline (#1462).
        //
        // Per transaction, so on the booking pass's threads for a long stream.
        let threads = crate::parallel_booking::threads_for(v.len());
        crate::parallel_booking::normalize_prices(&mut v, threads);

        (crate::Directives::new_unchecked(v), refused)
    }
}

/// Lists the findings of booking, validation and the regular plugins in the
/// order `bean-check` (beancount 3.2.3) lists them: pass by pass, and within
/// a pass in the order the pass found them (#3231, after #3214).
///
/// beancount books, runs `ops.documents` (before the user's plugins), the
/// user's plugins, then `ops.pad` and `ops.balance`, then its validation
/// passes in turn: open and close, active accounts, currency constraints,
/// duplicate balances, duplicate commodities, transaction balances. Each
/// reports in entry order, so a `Balance failed` comes before an unknown
/// account dated earlier. rledger finds the same things in other phases
/// (Early, booking, the regular plugins, Late, each in date order); the
/// findings are the same, only the order they are listed in follows
/// beancount. Black-box, from `bean-check` on ledgers with each kind
/// (`tests/diagnostic_pass_order_test.rs` pins it).
///
/// E1001 and E1003 each belong to two passes: on a `close` (an account
/// closed that was never opened, or closed twice) they are beancount's
/// open-and-close pass ("Unopened account … is being closed", "Duplicate
/// close directive"), on anything else its active-accounts pass. They are
/// told apart by the directive they are reported at: `closes` holds the
/// source location of every `close` in the stream. The Late validator's
/// open/close pre-pass finds the `open` and `close` findings together, in
/// entry order, so a stable sort lists them as beancount does. Findings
/// beancount does not make (E1004, E3004, E5001, E10002, ...) keep their
/// place among the others of their pass, or come last.
fn order_findings_as_beancount(
    findings: &mut [LedgerError],
    closes: &rustc_hash::FxHashSet<(u16, (usize, usize))>,
) {
    let on_close = |e: &LedgerError| {
        e.file_id
            .zip(e.source_span)
            .is_some_and(|location| closes.contains(&location))
    };
    // The pass a finding is listed in; a stable sort keeps the order within.
    let pass = |e: &LedgerError| -> u8 {
        if e.is_booking_failure() {
            return 0;
        }
        match e.code.as_str() {
            // The parser's account check, before anything is booked.
            "E1005" => 0,
            // Interpolation and lot matching, while booking.
            "E3002" | "E4001" | "E4002" | "E4003" | "E4004" | "E4005" | "E4006" => 1,
            "E8001" => 2,
            _ if e.phase == "plugin" => 3,
            "E2003" | "E2005" => 4,
            "E2001" | "E2002" => 5,
            "E1002" | "E1004" => 6,
            "E1001" | "E1003" if on_close(e) => 6,
            "E1001" | "E1003" => 7,
            "E5002" => 8,
            "E2006" => 9,
            "E5004" => 10,
            "E3001" | "E3003" | "E3004" => 11,
            _ => 12,
        }
    };
    findings.sort_by_key(pass);
}

/// The source location of every `close` in `directives`, as a finding
/// reported at one carries it (`file_id`, `source_span`): what
/// [`order_findings_as_beancount`] tells a `close`'s E1001 and E1003 from a
/// posting's by.
fn close_locations(
    directives: &[Spanned<Directive>],
) -> rustc_hash::FxHashSet<(u16, (usize, usize))> {
    directives
        .iter()
        .filter(|d| matches!(d.value, Directive::Close(_)))
        .map(|d| (d.file_id, (d.span.start(), d.span.end())))
        .collect()
}

/// The Early validator's E3002 for `txn`, by index into `errors`: the one
/// where [`rustledger_booking::AmbiguousElision::located_posting`] places it
/// (the posting, or the transaction for a posting with no source location),
/// the same rule the validator places it by. `None` when no such E3002 was
/// reported, in which case the booking failure is reported as usual (#2998).
fn restated_e3002(
    errors: &[LedgerError],
    txn: &rustledger_core::Transaction,
    directive_span: rustledger_core::Span,
    file_id: u16,
) -> Option<usize> {
    let (fid, span) = rustledger_booking::ambiguous_elision(txn)?
        .located_posting(txn)
        .map_or((file_id, directive_span), |p| (p.file_id, p.span));
    errors.iter().position(|e| {
        e.code == "E3002"
            && e.file_id == Some(fid)
            && e.source_span == Some((span.start(), span.end()))
    })
}

/// The code a booking failure is reported under: the E4xxx code of a
/// lot-matching failure, else `BOOK`, through
/// [`rustledger_validate::ErrorCode::booking_failure_code_str`], the
/// classification the LSP labels the same failure with, so `rledger check`
/// and the editor cannot give one failure two codes (#2631). `check` used to
/// label every booking failure `BOOK`.
///
/// Without the `validation` feature the classification is not compiled in,
/// and every failure is `BOOK`.
const fn booking_failure_code(e: &rustledger_booking::BookingError) -> &'static str {
    #[cfg(feature = "validation")]
    {
        rustledger_validate::ErrorCode::booking_failure_code_str(e)
    }
    #[cfg(not(feature = "validation"))]
    {
        let _ = e;
        rustledger_booking::BOOKING_FAILURE_CODE
    }
}

/// Book `directives` with `book_one`: pipelined on `threads` threads when
/// `pre_booker` is given (`crate::parallel_booking`), else in `order` on
/// this thread.
fn drive_booking<F>(
    directives: &mut [Spanned<Directive>],
    pre_booker: Option<&rustledger_booking::PreBooker>,
    threads: usize,
    order: &[usize],
    mut book_one: F,
) where
    F: FnMut(usize, &mut Spanned<Directive>, Option<rustledger_booking::PreBooked>),
{
    if let Some(pre_booker) = pre_booker {
        crate::parallel_booking::book_pipelined(directives, pre_booker, threads, book_one);
    } else {
        for &i in order {
            book_one(i, &mut directives[i], None);
        }
    }
}

/// Verify mode: name the directive at `span` of file `file_id` (`path:line`)
/// as where this thread works, for a drift guard's report
/// (`rustledger_core::fast_paths::enter_context`). Out of line, so the
/// booking loop that calls it keeps its shape when verify mode is off.
#[cold]
#[inline(never)]
fn enter_directive_context(
    source_map: &SourceMap,
    file_id: u16,
    span: rustledger_parser::Span,
) -> rustledger_core::fast_paths::ContextGuard {
    rustledger_core::fast_paths::enter_context(
        source_map.locate(file_id, span.start()).map_or_else(
            || format!("file #{file_id}, byte {}", span.start()),
            |at| format!("{}:{}", at.file.display(), at.line),
        ),
    )
}

/// Where the booking pass collects realized gains, when the caller keeps them
/// (`LoadOptions::collect_capital_gains`).
pub struct GainsSink<'a> {
    /// One per disposed lot ([`Ledger::capital_gains`]).
    pub gains: &'a mut Vec<rustledger_booking::CapitalGain>,
    /// The sales without a sale price whose gain booking could not attribute
    /// ([`Ledger::unclassified_disposals`]).
    pub unclassified: &'a mut Vec<rustledger_booking::UnclassifiedDisposal>,
    /// The ledger's account roots, where such a sale's gain is looked for.
    pub account_types: rustledger_core::AccountTypes,
}

/// Run booking and interpolation on transactions, returning the
/// directives partitioned into `(booked, failed)`.
///
/// The caller has already sorted `directives` into canonical display
/// order (see [`canonical_sort_key`]). Booking needs the
/// same ordering. Rather than assume that, we walk the vec via a
/// transient `Vec<usize>` of indices sorted by booking order, which
/// keeps `booking_sort_key` the one place a booking-order tiebreak
/// could ever be introduced. Since #2093 dropped the reduction
/// tiebreak the permutation is the identity here, and the stable sort
/// is what guarantees that.
///
/// Failed transactions are partitioned out into the second return
/// value so they don't flow into regular plugins or Late validation
/// (they're in pre-booking shape — postings have unresolved cost
/// specs and unfilled elided slots, so downstream processing would
/// cascade misleading errors). The caller is responsible for
/// re-merging `failed` into the final `Ledger.directives` for output
/// so the user still sees their original input.
#[allow(clippy::too_many_arguments)]
fn run_booking(
    mut directives: Vec<Spanned<Directive>>,
    booking_method: BookingMethod,
    tolerance_policy: rustledger_booking::TolerancePolicy,
    total_cost_lot_matching: bool,
    mark_interpolated: bool,
    elision_validated: bool,
    errors: &mut Vec<LedgerError>,
    mut gains: Option<GainsSink<'_>>,
    balances: Option<&mut Option<rustledger_booking::Balances>>,
    source_map: &SourceMap,
) -> (
    Vec<Spanned<Directive>>,
    Vec<Spanned<Directive>>,
    rustledger_booking::BookingRecord,
) {
    use rustledger_booking::BookingEngine;

    let mut engine = BookingEngine::with_method(booking_method)
        .with_tolerance_policy(tolerance_policy)
        // The experimental `use_total_cost_lot_matching` (beancount#1055);
        // off unless the ledger sets it.
        .with_total_cost_lot_matching(total_cost_lot_matching)
        .with_interpolated_marks(mark_interpolated)
        // Where a sale without a sale price booked its gain (#3358): only
        // read for the gains the caller collects.
        .with_account_types(
            gains
                .as_ref()
                .map_or_default(|sink| sink.account_types.clone()),
        )
        // No inventory for an account booking never reads
        // (`rustledger_booking::UnreadInventories`): nothing else reads this
        // engine's, which is dropped at the end of this function, before the
        // regular plugins, Late validation and pad processing, each of which
        // keeps inventories of its own. Unless the caller keeps them
        // (`LoadOptions::retain_balances`): then every account needs its
        // inventory, the ones booking never reads included.
        // A fast path (`FastPath::UnreadInventories`): off, every account
        // keeps its inventory.
        .with_unread_inventories(
            if balances.is_some()
                || !rustledger_core::fast_paths::on(
                    rustledger_core::fast_paths::FastPath::UnreadInventories,
                )
            {
                None
            } else {
                rustledger_booking::UnreadInventories::of(directives.iter().map(|s| &s.value))
            },
        );
    engine.register_account_methods(directives.iter().map(|s| &s.value));

    // Build an index ordered for booking. `directives` is already in
    // display order — see `canonical_sort_key` — and the
    // booking key is its `(date, priority)` prefix, so a stable sort
    // returns the identity permutation. It is kept rather than elided so
    // that booking order has exactly one definition to change.
    let mut order: Vec<usize> = (0..directives.len()).collect();
    order.sort_by_key(|&i| rustledger_core::booking_sort_key(&directives[i].value));

    let mut failed_indices: Vec<usize> = Vec::new();
    // What booking establishes for the late validator, by stream index
    // (`rustledger_booking::BookingRecord`).
    let mut record = rustledger_booking::BookingRecord::with_len(directives.len());
    // On several threads for a long stream (`parallel_booking`): each
    // transaction's pre-booking runs ahead on the pool, its booking here, in
    // order. Only over the identity permutation, which `order` is (above):
    // the pipeline walks the stream as it lies.
    let threads = crate::parallel_booking::threads_for(directives.len());
    let pre_booker = (threads > 1 && order.iter().enumerate().all(|(k, &i)| k == i))
        .then(|| engine.pre_booker());
    // Under verify mode each transaction is named as the location of a
    // drift guard's report (`rustledger_core::fast_paths::enter_context`).
    let locate_each = rustledger_core::fast_paths::verifying();
    let mut book_one = |i: usize,
                        spanned: &mut Spanned<Directive>,
                        pre: Option<rustledger_booking::PreBooked>| {
        // Copied out before the mutable borrow of `spanned.value` below.
        let (directive_span, file_id) = (spanned.span, spanned.file_id);
        if let Directive::Transaction(txn) = &mut spanned.value {
            // Applying is part of booking this transaction: an overflow there
            // must fail it, not merely warn. Otherwise the transaction counts
            // as booked while the running balance it should have updated
            // silently did not (#1863). `book_interpolate_apply` does all
            // three and leaves `txn` as the author wrote it if any of them
            // fails, which is what the `failed` partition below hands back to
            // the ledger.
            let booked = match pre {
                Some(pre) => engine.book_interpolate_apply_pre_booked(txn, pre),
                None => engine.book_interpolate_apply_recorded(txn),
            };
            match booked {
                Ok(applied) => {
                    if applied.residual_zero {
                        record.note_residual_zero(i);
                    }
                    if let Some(sink) = gains.as_mut() {
                        sink.gains.extend(applied.gains);
                        sink.unclassified.extend(applied.unclassified);
                    }
                }
                Err(e) => {
                    // The validator already reported this refusal as E3002, on
                    // the posting beancount names: one error for one cause, as
                    // in beancount (#2998). That E3002 becomes the booking
                    // failure, so the transaction is still refused beside an
                    // error that says so and still stops queries over the
                    // ledger, as the `BOOK` it replaces did.
                    let restates = e.restates_ambiguous_elision(txn);
                    if elision_validated
                        && restates
                        && let Some(found) = restated_e3002(errors, txn, directive_span, file_id)
                    {
                        errors[found].mark_booking_refusal();
                        failed_indices.push(i);
                        return;
                    }
                    // Point at the posting the failure names, falling back to
                    // the directive. Booking errors carried no location at
                    // all before this: `rledger check --format json` placed
                    // every one of them at line 1, column 1, so an editor put
                    // the squiggle on the first line of the file (#2330). The
                    // text renderer papered over it by appending the date and
                    // narration to the message, which is why it went unnoticed.
                    let span = e.posting_span(txn).unwrap_or(directive_span);
                    let mut err =
                        LedgerError::error(booking_failure_code(&e), e.diagnostic_message(txn))
                            .with_source_span((span.start(), span.end()), file_id);
                    err.booking_failure = true;
                    err.restates_e3002 = restates;
                    // Resolve to file/line/column the same way the validator
                    // does, so CLI and LSP consumers need no lookup of their
                    // own (the pattern from #901).
                    if let Some(location) = source_map.locate(file_id, span.start()) {
                        err = err.with_location(location);
                    }
                    errors.push(err);
                    failed_indices.push(i);
                }
            }
        }
    };
    // Under verify mode each directive is booked with its location named for
    // a drift guard's report; otherwise as it is, so the loop pays nothing for
    // that being possible.
    if locate_each {
        let located = |i: usize,
                       spanned: &mut Spanned<Directive>,
                       pre: Option<rustledger_booking::PreBooked>| {
            let _context = enter_directive_context(source_map, spanned.file_id, spanned.span);
            book_one(i, spanned, pre);
        };
        drive_booking(
            &mut directives,
            pre_booker.as_ref(),
            threads,
            &order,
            located,
        );
    } else {
        drive_booking(
            &mut directives,
            pre_booker.as_ref(),
            threads,
            &order,
            book_one,
        );
    }

    // Partition into (booked, failed). Indices are valid in the current
    // `directives` vec (no mutation has happened since they were
    // collected); the partition is fait accompli — no window where a
    // caller could accidentally mutate between collection and partition.
    //
    // `extract_if` keeps the booked stream in the original buffer: the
    // failed elements are removed in place and collected separately, so
    // the partition does not allocate a second stream-sized `Vec` beside
    // the one it consumes (a 2M-directive ledger freed a 384 MB buffer
    // only after a second 384 MB one had been filled).
    let failed_set: rustc_hash::FxHashSet<usize> = failed_indices.iter().copied().collect();
    let mut i = 0;
    let mut failed = Vec::with_capacity(failed_indices.len());
    failed.extend(directives.extract_if(.., |_| {
        let take = failed_set.contains(&i);
        i += 1;
        take
    }));
    record.remove_where(|i| failed_set.contains(&i));
    // Every account's inventory, for a report that would otherwise replay
    // the booked stream through `rustledger_booking::account_balances` to get
    // exactly this (`LoadOptions::retain_balances`). Only when booking refused
    // nothing: a refused transaction goes back into the ledger unbooked, and
    // the replay then sees a stream this engine never applied.
    if let Some(slot) = balances
        && failed.is_empty()
        && let Ok(inventories) = engine.into_presented_inventories()
    {
        *slot = Some(inventories.into_iter().collect());
    }
    (directives, failed, record)
}

/// Which subset of plugins to run.
///
/// The loader pipeline calls `run_plugins` twice: once with
/// [`PluginPass::PreBookingSynth`] before the Early validation phase
/// (document discovery, which beancount runs before every other plugin
/// and whose documents carry no amounts), and
/// once with [`PluginPass::PostBooking`] after booking
/// (so cost-spec-reading plugins like `implicit_prices`,
/// `capital_gains_classifier`, `check_average_cost`, `sell_gains`,
/// `unrealized`, and `valuation` see filled-in per-unit values on the
/// `CostNumber::PerUnitFromTotal` variant).
///
/// `auto_accounts` (and so the `auto` plugin) runs in the post-booking pass,
/// at its declared place, as beancount runs it: a plugin declared before it
/// does not see the accounts it opens, and it opens none for a transaction
/// booking refused. It ran in the synth pass, ahead of every plugin; Early
/// validation, which needs its opens, reads them from
/// [`early_validation_view`] instead.
///
/// Standalone callers on already-booked input (FFI, tests) pass
/// [`PluginPass::PostBooking`] — synth plugins would re-Open
/// already-opened accounts if run a second time. The LSP, which books
/// its own unbooked buffers, runs both passes around its booking, as
/// `process` does (#2626).
#[cfg(feature = "plugins")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PluginPass {
    /// Only the built-in document discovery walker (synthesizes Document
    /// directives), driven by `option "documents"`.
    PreBookingSynth,
    /// All file-declared plugins and CLI `extra_plugins`, `auto_accounts`
    /// and the `--auto` flag's plugins included, EXCLUDING
    /// `document_discovery` (it ran pre-booking).
    /// Includes the 28 plugins that don't depend on synth state but
    /// may depend on booked cost specs.
    PostBooking,
}

/// Run plugins on directives.
///
/// Executes native plugins (and document discovery) on the given directives,
/// modifying them in-place. Plugin errors are appended to `errors`.
///
/// A single plugin invocation in `run_plugins`'s unified dispatch
/// list. `force_python` ("python:..." prefix) overrides native
/// resolution; `config` is the plugin-specific string passed to
/// `PluginInput.config`.
#[cfg(feature = "plugins")]
struct PluginInvocation<'a> {
    declaration: Option<&'a Plugin>,
    name: String,
    config: Option<String>,
    force_python: bool,
}

/// `pass` selects which subset of plugins to run — see [`PluginPass`].
/// The loader pipeline calls this twice (synth pass before Early,
/// regular pass after booking).
///
/// The [`PluginPass::PostBooking`] pass ends by removing the interpolation
/// marks booking puts on postings for plugins to read
/// ([`rustledger_booking::BookingEngine::with_interpolated_marks`], #2653),
/// whether or not a plugin ran, so Late validation and everything after it
/// see the ledger as before. That includes a mark a plugin set itself
/// (`split_expenses` marks the postings it adds, as beancount's does).
///
/// `file_plugins` are a load's declarations, every one of them; the run
/// runs each distinct plugin from the first file declaring it, in
/// beancount's breadth-first file order, as [`crate::plugins_in_run_order`] gives them.
#[cfg(feature = "plugins")]
pub fn run_plugins(
    directives: &mut Vec<Spanned<Directive>>,
    file_plugins: &[Plugin],
    file_options: &Options,
    options: &LoadOptions,
    source_map: &SourceMap,
    errors: &mut Vec<LedgerError>,
    pass: PluginPass,
) -> Result<(), ProcessError> {
    run_plugins_reporting_change(
        directives,
        file_plugins,
        file_options,
        options,
        source_map,
        errors,
        pass,
        // Any caller's postings may carry marks: always remove them.
        true,
    )
    .map(|_| ())
}

/// [`run_plugins`], also saying whether the plugins changed the stream: `false`
/// when every plugin that ran left it as it was (no plugin ran, or each
/// answered with the input kept whole and in order, as a checking plugin
/// does). Booking's record of the stream (`rustledger_booking::BookingRecord`)
/// still describes it only then. The removal of the interpolation marks
/// changes no posting's amount, cost or price, and does not count.
///
/// `marked` is whether postings may carry booking's marks when the pass
/// starts. When they cannot (booking was not asked for marks, and nothing
/// else writes the key: the parser does not accept a key starting with `_`)
/// and the plugins left the stream as it was, no posting carries one, and
/// the removal, which reads every posting of the ledger, is skipped
/// (`FastPath::AutomaticMetaSkip`; verify mode checks that no posting
/// carries the key).
#[cfg(feature = "plugins")]
#[allow(clippy::too_many_arguments)]
fn run_plugins_reporting_change(
    directives: &mut Vec<Spanned<Directive>>,
    file_plugins: &[Plugin],
    file_options: &Options,
    options: &LoadOptions,
    source_map: &SourceMap,
    errors: &mut Vec<LedgerError>,
    pass: PluginPass,
    marked: bool,
) -> Result<bool, ProcessError> {
    let result = dispatch_plugins(
        directives,
        file_plugins,
        file_options,
        options,
        source_map,
        errors,
        pass,
        None,
    );
    if pass == PluginPass::PostBooking {
        use rustledger_core::fast_paths::{self, FastPath};
        let unmarked = !marked && matches!(result, Ok(false));
        if unmarked && fast_paths::on(FastPath::AutomaticMetaSkip) {
            if fast_paths::verifying() {
                verify_no_interpolation_marks(directives);
            }
        } else {
            for directive in directives.iter_mut() {
                if let Directive::Transaction(txn) = &mut directive.value {
                    rustledger_booking::clear_interpolated_marks(txn);
                }
            }
        }
    }
    result
}

/// Verify mode: no posting of `directives` carries booking's interpolation
/// mark ([`rustledger_core::AUTOMATIC_META`]), which the regular plugin pass
/// leaves in place when it cannot be there (`FastPath::AutomaticMetaSkip`).
#[cfg(feature = "plugins")]
#[cold]
#[inline(never)]
fn verify_no_interpolation_marks(directives: &[Spanned<Directive>]) {
    let marked = directives.iter().position(|d| match &d.value {
        Directive::Transaction(txn) => txn
            .postings
            .iter()
            .any(|p| p.meta.contains_key(rustledger_core::AUTOMATIC_META)),
        _ => false,
    });
    rustledger_core::verify_assert!(
        rustledger_core::fast_paths::FastPath::AutomaticMetaSkip,
        marked.is_none(),
        "directive {marked:?} carries the interpolation mark the regular plugin pass did not remove"
    );
}

/// The stream Early validation judges posting accounts against, if not `directives`.
///
/// That is `directives` with the `open`s the `auto_accounts` plugin will
/// insert, or `None` when no plugin this load runs is `auto_accounts`
/// (declared, a part of `auto`, a CLI extra, or
/// `LoadOptions::auto_accounts`).
///
/// `auto_accounts` runs where it is declared, after booking, as beancount
/// runs it (so a plugin declared before it does not see its opens, and it
/// opens nothing for a transaction booking refuses). Early runs before
/// booking, and its provisional account table must still know those
/// accounts, or it would hold a "never opened" judgment for every posting
/// to them: the same judgment Late, which sees the real opens, then drops
/// for every transaction it checks, but reports for one booking refused.
/// So Early reads this view: a copy of the stream with the plugin's opens,
/// computed by the plugin itself (nothing re-derived) and then discarded.
/// Nothing downstream of Early sees it; booking and the regular plugins
/// run on `directives`. Costs a copy of the stream, only for a ledger that
/// runs the plugin.
///
/// A surface that validates its own load runs Early over this view too
/// (the LSP), so it holds the same judgments `rledger check` holds.
#[cfg(feature = "plugins")]
#[must_use]
pub fn early_validation_view(
    directives: &[Spanned<Directive>],
    file_plugins: &[Plugin],
    file_options: &Options,
    options: &LoadOptions,
    source_map: &SourceMap,
) -> Option<Vec<Spanned<Directive>>> {
    let name = rustledger_plugin::AUTO_ACCOUNTS_NAME;
    let declared = options.run_plugins
        && crate::plugins_in_run_order(file_plugins, source_map)
            .iter()
            .any(|p| {
                !p.force_python
                    && rustledger_plugin::plugin_parts(&p.name, false).any(|part| {
                        rustledger_plugin::NativePluginRegistry::global()
                            .find_regular(part)
                            .is_some_and(|found| found.name() == name)
                    })
            });
    let extra = options.extra_plugins.iter().any(|e| {
        rustledger_plugin::plugin_parts(&e.name, false).any(|part| {
            rustledger_plugin::NativePluginRegistry::global()
                .find_regular(part)
                .is_some_and(|found| found.name() == name)
        })
    });
    if !(declared || extra || runs_auto(options, file_options)) {
        return None;
    }
    let mut view = directives.to_vec();
    // The plugin's diagnostics belong to its real run.
    let mut discarded = Vec::new();
    dispatch_plugins(
        &mut view,
        file_plugins,
        file_options,
        options,
        source_map,
        &mut discarded,
        PluginPass::PostBooking,
        Some(name),
    )
    .ok()?;
    Some(view)
}

/// Whether the load runs `--auto`'s plugins ([`LoadOptions::auto_accounts`]):
/// when asked for, and not in raw mode, where bean-check 3.2.3 runs only the
/// plugins the file declares, `--auto`'s left out too (#3239).
#[cfg(feature = "plugins")]
fn runs_auto(options: &LoadOptions, file_options: &Options) -> bool {
    options.auto_accounts && file_options.adds_default_plugins()
}

/// [`run_plugins`] without the removal of the interpolation marks.
///
/// `only`, when set, runs just the invocations of that native plugin (by
/// its registry name), whichever pass they belong to: what
/// [`early_validation_view`] runs.
#[cfg(feature = "plugins")]
#[allow(clippy::too_many_arguments)]
fn dispatch_plugins(
    directives: &mut Vec<Spanned<Directive>>,
    file_plugins: &[Plugin],
    file_options: &Options,
    options: &LoadOptions,
    source_map: &SourceMap,
    errors: &mut Vec<LedgerError>,
    pass: PluginPass,
    only: Option<&str>,
) -> Result<bool, ProcessError> {
    use rustledger_plugin::NativePluginRegistry;

    // Resolve document directories relative to the main file's directory,
    // as opened (symlinks kept, #2635). Used to build doc_discovery's
    // per-call config in the synth pass.
    let base_dir = source_map
        .files()
        .first()
        .map_or_else(|| std::path::Path::new("."), crate::SourceFile::dir);
    // The main file as errors name it, where each found document is placed
    // (line 0), as beancount places it (#2713).
    let main_file = source_map
        .files()
        .first()
        .map(crate::SourceFile::display_path);

    // Access the process-wide registry singleton. The registry is
    // immutable and stateless, so the same instance services every
    // call.
    let registry = NativePluginRegistry::global();

    // Build the unified list of plugins to invoke for this pass, in
    // beancount's order (`PLUGINS_PRE`, file plugins, `PLUGINS_AUTO`):
    //   1. document_discovery, via non-empty `file_options.documents`.
    //   2. File-declared plugins from `plugin "..."` directives.
    //   3. CLI `--plugin` extras.
    //   4. beancount's `auto` (auto_accounts, implicit_prices), via
    //      `options.auto_accounts`.
    // Pass classification happens here — once — via `registry.find_synth`.
    // A plugin enters the list iff its pass matches the requested `pass`.
    let mut entries: Vec<PluginInvocation> = Vec::new();

    if matches!(pass, PluginPass::PreBookingSynth) && only.is_none() {
        // Implicit synth: document_discovery, driven by `option "documents"`.
        // The plugin sits in the registry as a ZST; we hand it the
        // resolved directories + base_dir via its config JSON.
        // Only when beancount's `documents` plugin runs, which raw mode
        // (#3239) does not add: the file must declare it there
        // (`beancount.ops.documents`). Once however many times it runs: a
        // second discovery would add nothing, as it skips a file a
        // `document` already names.
        if options.run_plugins
            && file_options.builtin_plugins().handles_documents()
            && !file_options.documents.is_empty()
        {
            let resolved: Vec<String> = file_options
                .documents
                .iter()
                .map(|d| {
                    let path = std::path::Path::new(d);
                    if path.is_absolute() {
                        d.clone()
                    } else {
                        base_dir.join(path).to_string_lossy().to_string()
                    }
                })
                .collect();
            entries.push(PluginInvocation {
                declaration: None,
                name: rustledger_plugin::DOCUMENT_DISCOVERY_NAME.to_string(),
                config: Some(rustledger_plugin::document_discovery_config_with_main_file(
                    base_dir, main_file, &resolved,
                )),
                force_python: false,
            });
        }
    }

    // A plugin name belongs in the current pass iff its synth-marker
    // membership matches `pass`. Non-native plugins (WASM/Python) are
    // never in the synth registry and therefore always fall into the
    // PostBooking pass.
    let want_synth = matches!(pass, PluginPass::PreBookingSynth);
    let selected = |name: &str, force_python: bool| match only {
        Some(only) => {
            !force_python
                && registry
                    .find_regular(name)
                    .is_some_and(|p| p.name() == only)
        }
        None => registry.find_synth(name).is_some() == want_synth,
    };

    // File-declared plugins, in beancount's breadth-first file order, each
    // distinct (name, config) run from the first file declaring it only.
    // Deliberately unlike beancount 3.2.3, which runs the top-level file's
    // plugins only (repeats included) and ignores an included file's: see
    // `crate::plugins_in_run_order`, the one place this is decided.
    if options.run_plugins {
        for plugin in crate::plugins_in_run_order(file_plugins, source_map) {
            // Beancount's built-ins (`beancount.ops.pad`, `.balance`,
            // `.documents`) are rledger's own checks, which follow
            // `Options::builtin_plugins` (recorded by
            // `Options::declare_plugins`). Run as a plugin, the module name
            // would be rejected (E8004).
            if !plugin.force_python
                && rustledger_core::BuiltinPlugin::from_module(&plugin.name).is_some()
            {
                // Given a config, beancount fails to apply it ("Error
                // applying plugin", its functions take none) and it does not
                // run; `declare_plugins` did not count it. Reported once, in
                // the pass that runs the regular plugins.
                if plugin.config.is_some() && pass == PluginPass::PostBooking && only.is_none() {
                    errors.push(declaration_error(
                        plugin,
                        source_map,
                        format!(
                            "Error applying plugin \"{}\": it takes no configuration",
                            plugin.name
                        ),
                    ));
                }
                continue;
            }
            // A configuration on a name that takes none runs nothing, and
            // is reported once, at the declaration, in the regular pass.
            if let Some(message) = rejected_configuration(plugin) {
                if pass == PluginPass::PostBooking && only.is_none() {
                    errors.push(declaration_error(plugin, source_map, message));
                }
                continue;
            }
            // `auto` runs its parts, each in its own pass.
            for name in rustledger_plugin::plugin_parts(&plugin.name, plugin.force_python) {
                if selected(name, plugin.force_python) {
                    entries.push(PluginInvocation {
                        declaration: Some(plugin),
                        name: name.to_string(),
                        config: plugin.config.clone(),
                        force_python: plugin.force_python,
                    });
                }
            }
        }
    }

    // CLI extra plugins.
    for extra in &options.extra_plugins {
        for name in rustledger_plugin::plugin_parts(&extra.name, false) {
            if selected(name, false) {
                entries.push(PluginInvocation {
                    declaration: None,
                    name: name.to_string(),
                    config: extra.config.clone(),
                    force_python: false,
                });
            }
        }
    }

    // The API-level `auto` flag (`check --auto`): beancount's `--auto` adds
    // `beancount.plugins.auto` (`DEFAULT_PLUGINS_AUTO`), which is
    // `auto_accounts` then `implicit_prices`, both in the regular pass here.
    // It goes LAST, where beancount puts its `--auto` plugins (`PLUGINS_AUTO`,
    // after the file's plugins), and in any case after document discovery,
    // which beancount runs first (`PLUGINS_PRE`): a discovered document can
    // name an account first, and `auto_accounts` must see it to open the
    // account on that date (#2649).
    if runs_auto(options, file_options) {
        for name in rustledger_plugin::plugin_parts("beancount.plugins.auto", false) {
            if selected(name, false) {
                entries.push(PluginInvocation {
                    declaration: None,
                    name: name.to_string(),
                    config: None,
                    force_python: false,
                });
            }
        }
    }

    if entries.is_empty() {
        return Ok(false);
    }

    // The ledger's roots (#1964) and tolerance options (#2653): without them
    // a plugin silently judges by beancount's defaults.
    let mut plugin_options = file_options.plugin_options();
    // The method booking used here, over this load's own default.
    plugin_options.booking_method = Some(
        file_options
            .effective_booking_method(options.booking_method)
            .to_string(),
    );

    // Dispatch each entry: resolve it to a concrete runtime, then run + apply
    // uniformly. Resolution (classification, path-security, feature-gating, the
    // #1432 module-name rejection) lives in `resolve_plugin`; execution lives in
    // `ResolvedPlugin::run`. Building wrappers and applying ops here — once, not
    // once per runtime — is the point of the resolve/run split.
    let pass_kind = match (pass, only) {
        (_, Some(_)) | (PluginPass::PostBooking, None) => rustledger_plugin::PluginPass::Regular,
        (PluginPass::PreBookingSynth, None) => rustledger_plugin::PluginPass::Synth,
    };
    // The module paths E8001 / E8004 suggest come from host Python, started
    // once for all of this pass's references that are neither native nor
    // WASM, and only if one of them needs it.
    let hints = rustledger_plugin::ModuleHints::new(
        entries
            .iter()
            .filter(|e| {
                rustledger_plugin::find_native_plugin(&e.name, e.force_python, pass_kind, registry)
                    .is_none()
                    && rustledger_plugin::classify_external_plugin(&e.name, e.force_python)
                        != rustledger_plugin::ExternalPluginKind::Wasm
            })
            .map(|e| e.name.as_str()),
    );
    let mut changed = false;
    for invocation in &entries {
        // A native-only host skips WASM and Python references BEFORE
        // resolution, so the result cannot depend on which runtimes were
        // compiled in: resolving would run such a plugin in one build and
        // report a "requires the ... feature" error in another (#2486). A
        // name that is neither native nor WASM/Python shaped -- typically a
        // misspelled native plugin -- is still an error, reported as E8001
        // without consulting system Python, so it is the same in every build.
        if options.native_plugins_only
            && rustledger_plugin::find_native_plugin(
                &invocation.name,
                invocation.force_python,
                pass_kind,
                registry,
            )
            .is_none()
        {
            if rustledger_plugin::classify_external_plugin(
                &invocation.name,
                invocation.force_python,
            ) == rustledger_plugin::ExternalPluginKind::Unknown
            {
                errors.push(at_declaration(
                    resolve_error_to_ledger(&rustledger_plugin::PluginResolveError::NotFound {
                        name: invocation.name.clone(),
                        suggested_file: None,
                    })
                    .with_plugin_failure(),
                    invocation.declaration,
                    source_map,
                ));
            }
            continue;
        }
        // Resolution (classify + path-security + feature-gate + #1432 reject)
        // lives in `rustledger_plugin::resolve_plugin`; execution in
        // `ResolvedPlugin::run`. The loader keeps wrapper building, op
        // application, and its error-code convention.
        let resolved = match rustledger_plugin::resolve_plugin(
            &invocation.name,
            invocation.force_python,
            pass_kind,
            registry,
            base_dir,
            options.path_security,
            &hints,
        ) {
            Ok(resolved) => resolved,
            Err(e) => {
                errors.push(at_declaration(
                    resolve_error_to_ledger(&e).with_plugin_failure(),
                    invocation.declaration,
                    source_map,
                ));
                continue;
            }
        };

        // Rebuild wrappers per plugin so each sees the prior plugin's applied
        // ops, then convert + apply uniformly regardless of runtime. Every
        // runtime's diagnostics now flow through `record_plugin_errors`, so a
        // plugin-set source location is preserved (the old WASM/Python runner
        // conversions dropped it; native always kept it).
        let wrappers = build_wrappers(directives, source_map);
        match resolved.run_with_limits(
            wrappers,
            &plugin_options,
            &invocation.config,
            base_dir,
            rustledger_plugin::PluginLimits::new(
                options.plugin_max_time_secs,
                options
                    .plugin_max_memory_mb
                    .map(|mb| usize::try_from(mb.saturating_mul(1 << 20)).unwrap_or(usize::MAX)),
            ),
        ) {
            Ok(output) => {
                record_plugin_errors(errors, &output.errors, source_map, invocation.declaration);
                changed |= apply_plugin_ops(
                    directives,
                    output.ops,
                    errors,
                    source_map,
                    plugin_options.use_total_cost_lot_matching,
                )?;
            }
            Err(e) => errors.push(at_declaration(
                run_error_to_ledger(&e).with_plugin_failure(),
                invocation.declaration,
                source_map,
            )),
        }
    }

    // No final wrapper→directive conversion needed: `apply_plugin_ops`
    // updates `directives` in place after each plugin call, preserving
    // original spans on Keep/Modify ops. Plugin-synthesized directives
    // (Insert ops) get `SYNTHESIZED_FILE_ID` and a zero span.
    Ok(changed)
}

/// Why a declared plugin's configuration is refused before it runs, if it is.
///
/// A scoped `auto_accounts` (a list of account prefixes) is an rledger
/// extension, so it is accepted on rledger's bare name only. A
/// `beancount.plugins.*` path behaves as beancount 3.2.3 does, and there
/// `auto_accounts` takes no configuration (a `TypeError`, the plugin does not
/// run), so `plugin "beancount.plugins.auto_accounts" "[...]"` is an error
/// naming the bare name, as `plugin "beancount.plugins.unrealized"` names
/// `unrealized`. `auto` passes its configuration to both its parts, neither
/// of which takes one in beancount; here it would scope `auto_accounts` and
/// be dropped by `implicit_prices`, one string meaning two things, so a
/// configured `auto` is refused under either name.
#[cfg(feature = "plugins")]
fn rejected_configuration(plugin: &Plugin) -> Option<String> {
    if plugin.force_python || plugin.config.is_none() {
        return None;
    }
    let name = plugin.name.as_str();
    match rustledger_plugin::native_plugin_name(name)? {
        "auto" => Some(format!(
            "Invalid configuration for plugin \"{name}\": it takes no configuration; to scope \
             account opening, declare `plugin \"auto_accounts\" \"[...]\"` and \
             `plugin \"implicit_prices\"` separately"
        )),
        native if native == rustledger_plugin::AUTO_ACCOUNTS_NAME && name != native => {
            Some(format!(
                "Invalid configuration for plugin \"{name}\": it takes no configuration, as in \
                 beancount; to scope account opening, declare `plugin \"{native}\" \"[...]\"`"
            ))
        }
        _ => None,
    }
}

/// A plugin failure reported at the plugin's declaration.
#[cfg(feature = "plugins")]
fn declaration_error(plugin: &Plugin, source_map: &SourceMap, message: String) -> LedgerError {
    at_declaration(
        LedgerError::error("PLUGIN", message)
            .with_phase("plugin")
            .with_plugin_failure(),
        Some(plugin),
        source_map,
    )
}

/// `error` located at the `plugin` directive that declared the failing
/// plugin, when there is one and `error` has no location yet.
///
/// A plugin that cannot be found, loaded or run is the declaration's
/// failure, as a rejected configuration is (`record_plugin_errors`): without
/// this it printed as `<unknown>:` (#3624). A plugin with no declaration (a
/// CLI `--plugin`, `--auto`, document discovery) keeps no location.
#[cfg(feature = "plugins")]
fn at_declaration(
    mut error: LedgerError,
    declaration: Option<&Plugin>,
    source_map: &SourceMap,
) -> LedgerError {
    if error.location.is_none()
        && let Some(plugin) = declaration
        && let Ok(file_id) = u16::try_from(plugin.file_id)
    {
        let span = plugin.span;
        error = error.with_source_span((span.start(), span.end()), file_id);
        error.location = source_map.locate(file_id, span.start());
    }
    error
}

/// Build a fresh `Vec<DirectiveWrapper>` from the current directives,
/// carrying filename + line number for plugin-side error reporting.
/// Spans don't need to round-trip through the wrappers — the loader
/// preserves them via `apply_plugin_ops` matching on op index.
#[cfg(feature = "plugins")]
fn build_wrappers(
    directives: &[Spanned<Directive>],
    source_map: &SourceMap,
) -> Vec<rustledger_plugin::DirectiveWrapper> {
    use rustledger_plugin::directive_to_wrapper_with_location;

    directives
        .iter()
        .map(|spanned| {
            let (filename, lineno) = if let Some(file) = source_map.get(spanned.file_id as usize) {
                let (line, _col) = file.line_col(spanned.span.start());
                (
                    Some(file.display_path().display().to_string()),
                    Some(line as u32),
                )
            } else if let Some((name, line)) = source_map.placeholder(spanned.file_id) {
                // A later plugin sees the placeholder location an earlier
                // one gave, as beancount's next plugin sees its meta (#2713).
                (Some(name.display().to_string()), Some(line))
            } else {
                (None, None)
            };
            directive_to_wrapper_with_location(&spanned.value, filename, lineno)
        })
        .collect()
}

/// Push plugin errors into the ledger's error stream, tagged with
/// `phase: "plugin"` and — when the plugin set `source_file` /
/// `line_number` on the error — an attached `ErrorLocation` so
/// downstream renderers (CLI, LSP, JSON output) can pinpoint where
/// the plugin objected.
///
/// Source-location resolution: if the wrapper's `source_file` resolves
/// to a real file in the source map, use that for `ErrorLocation.file`
/// and treat `line_number` as the line index. Plugin-synthesized
/// filenames (e.g. `"<auto_accounts>"`) that don't match any real
/// file are passed through as `PathBuf::from(name)` so the rendered
/// location still attributes the error to the originating plugin —
/// better than silently dropping the field.
#[cfg(feature = "plugins")]
fn record_plugin_errors(
    errors: &mut Vec<LedgerError>,
    plugin_errors: &[rustledger_plugin::PluginError],
    source_map: &SourceMap,
    declaration: Option<&Plugin>,
) {
    errors.extend(plugin_errors.iter().map(|err| {
        let error = plugin_error_to_ledger_error(err, source_map);
        // A rejected config belongs to its declaration, not a ledger entry.
        if err.failed {
            at_declaration(error, declaration, source_map)
        } else {
            error
        }
    }));
}

/// One plugin error as a [`LedgerError`], as the loader records it.
///
/// Code `PLUGIN`, phase `plugin`, the plugin's severity, its message with
/// control characters escaped, a plugin failure when the plugin says it
/// could not do its work, and the location the plugin set (`source_file` /
/// `line_number`, column 1).
///
/// The mapping every surface that runs a plugin shares: the loader's own
/// pass (`record_plugin_errors`, for `plugin` directives) and the FFI's
/// host-requested plugins (`rustledger_ffi_wasi::helpers::apply_plugins`),
/// which reported a bare message with no code, location or severity, and
/// unescaped (review of
/// #2946).
///
/// Source-location resolution: if the plugin's `source_file` resolves to a
/// real file in `source_map`, that file's path is the location; otherwise
/// (a plugin-synthesized name such as `"<auto_accounts>"`, or a surface with
/// no source map) the name itself, escaped, so the rendered location still
/// attributes the error to where the plugin pointed.
#[cfg(feature = "plugins")]
#[must_use]
pub fn plugin_error_to_ledger_error(
    err: &rustledger_plugin::PluginError,
    source_map: &SourceMap,
) -> LedgerError {
    // A plugin's text is shown to the user: escape its control
    // characters (see `rustledger_plugin::untrusted`).
    let message = rustledger_plugin::escape_untrusted_text(&err.message).into_owned();
    let mut ledger_err = match err.severity {
        rustledger_plugin::PluginErrorSeverity::Error => {
            LedgerError::error("PLUGIN", message).with_phase("plugin")
        }
        rustledger_plugin::PluginErrorSeverity::Warning => {
            LedgerError::warning("PLUGIN", message).with_phase("plugin")
        }
    };
    // A native plugin that could not do its work (a config it cannot use)
    // says so on the error; it returned its input unchanged.
    if err.failed {
        ledger_err = ledger_err.with_plugin_failure();
    }
    // Column 1: plugin errors carry no column through the wrapper protocol.
    if let (Some(file), Some(line)) = (&err.source_file, err.line_number) {
        let resolved_path = source_map
            .get_by_path(std::path::Path::new(file))
            .map_or_else(
                || {
                    std::path::PathBuf::from(
                        rustledger_plugin::escape_untrusted_line(file).into_owned(),
                    )
                },
                |f| f.display_path().to_path_buf(),
            );
        ledger_err = ledger_err.with_location(ErrorLocation {
            file: resolved_path,
            line: line as usize,
            column: 1,
        });
    }
    ledger_err
}

/// Each parse error of a [`LoadError::ParseErrors`] as a [`LedgerError`], as
/// `rledger check` reports it.
///
/// Code `P` and the four-digit kind code, phase
/// `parse`, the parser's message and hint, at its file, line and column
/// (resolved through `source_map`, which holds the file's text), with its
/// span. Whether it blocks queries is [`LoadError::blocks_queries`] of the
/// failure. Any other [`LoadError`] gives nothing.
///
/// For a surface that takes the parse errors out of the load
/// ([`crate::LoadResult::take_parse_errors`]) to report them one by one:
/// left in, [`process`] reports each file's as one line-less `parse errors
/// in <path>` (review of #2946, #2949).
///
/// `rledger check` does not call this: its JSON arm in
/// `rustledger/src/cmd/check.rs` (`LoadError::ParseErrors`) renders the same
/// fields inline, from the file it re-reads, after filtering by rule. That
/// copy is deliberate and points back here; the `parse-error-in-include`
/// case of `rustledger/tests/ffi_check_parity/cases.rs` pins the two to agree
/// on code, line, column and message. Revisit if either side gains a field
/// the other lacks, or if `check` stops re-reading the file, at which point
/// it should call this.
///
/// WASM's multi-file surfaces call this (`load_errors_to_errors`, which
/// locates the end from `source_span` with the load's [`SourceMap`]; #2961,
/// #2964). Its single-source surfaces (`parse`, `format`, `validateSource`,
/// `ParsedLedger`) do not: they build no [`LoadError`] or [`SourceMap`] to
/// call this with, so `parse_error_fields` in `rustledger-wasm/src/helpers.rs`
/// maps the same message, code, phase and hint for them. That copy is
/// deliberate and points back here; its `parse_error_mapping_parity` test
/// pins this, the multi-file and the single-source surfaces to agree on
/// every field, the end included. Revisit if WASM's single-source surfaces
/// come to build a [`LoadError`] and [`SourceMap`], at which point they
/// should call this too.
#[must_use]
pub fn parse_errors_to_ledger_errors(
    failure: &LoadError,
    source_map: &SourceMap,
) -> Vec<LedgerError> {
    let LoadError::ParseErrors { path, errors } = failure else {
        return Vec::new();
    };
    let file = source_map.get_by_path(path);
    errors
        .iter()
        .map(|e| {
            let mut err = LedgerError::error(format!("P{:04}", e.kind_code()), e.message())
                .with_phase("parse");
            err.hint.clone_from(&e.hint);
            err.blocking_load = failure.blocks_queries();
            if let Some(file) = file {
                let (line, column) = file.line_col(e.span.start());
                err = err
                    .with_location(ErrorLocation {
                        file: file.display_path().to_path_buf(),
                        line,
                        column,
                    })
                    .with_source_span((e.span.start(), e.span.end()), file.id as u16);
            }
            err
        })
        .collect()
}

/// Apply a plugin's `Vec<PluginOp>` to `directives` in place.
///
/// Validates that the op set forms a complete partition of the input
/// indices (each input index appears in exactly one `Keep` / `Modify` /
/// `Delete` op). Protocol violations produce a `PLUGIN` error in
/// `errors` and leave `directives` untouched.
///
/// For `Keep(i)` / `Modify(i, w)`, the resulting `Spanned<Directive>`
/// inherits `directives[i]`'s span and `file_id` — this is the core of
/// the ops protocol's correctness guarantee (plugin-transformed
/// directives keep their original source identity for error reporting).
/// `Insert(w)` directives get `(Span::ZERO, SYNTHESIZED_FILE_ID)`.
///
/// Inner posting spans returned by plugins are sanitized against the
/// host's `SourceMap` (see [`sanitize_inner_posting_spans`]) so a
/// misbehaving plugin cannot smuggle out-of-bounds spans into the LSP.
///
/// Returns whether `directives` changed: `false` for the input kept whole
/// and in order, and for output it discards (see
/// [`run_plugins_reporting_change`]).
#[cfg(feature = "plugins")]
fn apply_plugin_ops(
    directives: &mut Vec<Spanned<Directive>>,
    ops: Vec<rustledger_plugin::PluginOp>,
    errors: &mut Vec<LedgerError>,
    source_map: &SourceMap,
    stated_totals: bool,
) -> Result<bool, ProcessError> {
    use rustledger_plugin::PluginOp;

    // Validate the op set forms a complete cover of the input — the contract is
    // single-sourced in `rustledger-plugin` so the loader and FFI surfaces stay
    // in lock-step. On violation, surface the error and leave directives as-is.
    if let Err(msg) = rustledger_plugin::validate_op_coverage(directives.len(), &ops) {
        errors.push(
            LedgerError::error("PLUGIN", msg)
                .with_phase("plugin")
                .with_plugin_failure(),
        );
        return Ok(false);
    }

    // The input kept whole and in order (a plugin that only checks): the
    // stream is unchanged, so there is nothing to rebuild, and booking's
    // record of it still holds (`run_plugins_reporting_change`).
    if ops.len() == directives.len()
        && ops
            .iter()
            .enumerate()
            .all(|(k, op)| matches!(op, PluginOp::Keep(i) if *i == k))
    {
        return Ok(false);
    }

    // Booking's recorded decisions (`Posting::booking`, #2390) hold only
    // against the stream booking realized. A plugin that drops, adds, rewrites
    // or reorders a cost-bearing transaction changes the inventory every
    // later posting is realized against, so the decisions kept on the
    // untouched transactions no longer describe it: forget them all, and the
    // validator and every later realization ask each posting of the
    // inventory they reach, as they did before decisions were recorded.
    let stale_decisions = plugin_ops_move_lots(directives, &ops);

    // Materialize new directives, preserving spans for Keep/Modify.
    let mut new_directives = Vec::with_capacity(ops.len());
    for op in ops {
        match op {
            PluginOp::Keep(i) => {
                new_directives.push(directives[i].clone());
            }
            PluginOp::Modify(i, wrapper) => {
                let Some(mut directive) = convert_plugin_entry(&wrapper, errors, stated_totals)
                else {
                    return Ok(false);
                };
                // Plugins are not trusted to return well-formed inner
                // posting spans — a misbehaving plugin can synthesize a
                // file_id pointing at a nonexistent source or a span
                // that runs past EOF. The LSP later builds TextEdits
                // from these spans, so an out-of-bounds posting span
                // would produce a corrupt edit. Reset any inner posting
                // span that doesn't refer to a real loaded file or that
                // exceeds the file's length to `Spanned::synthesized`.
                sanitize_inner_posting_spans(&mut directive, source_map);
                new_directives.push(Spanned {
                    value: directive,
                    span: directives[i].span,
                    file_id: directives[i].file_id,
                });
            }
            PluginOp::Insert(wrapper) => {
                // Same trust caveat as Modify: don't let an Insert smuggle
                // bogus inner-posting spans through.
                // (Wrapper-derived outer span is validated below.)
                // Resolve the wrapper's filename + line number, if set,
                // into a real (file_id, span) when the filename
                // corresponds to a loaded source file and the line is in
                // it. Any other location is a placeholder, such as
                // beancount's `<check_closing>:0` or a found document's
                // main file at line 0 (a line no file has): it gets a
                // placeholder id, so an error on the directive is reported
                // there, as `bean-check` reports it, instead of with no
                // location (#2713). With no location at all, it is
                // SYNTHESIZED_FILE_ID + zero span.
                let (span, file_id) = match (&wrapper.filename, wrapper.lineno) {
                    (Some(filename), Some(lineno)) => {
                        let path = std::path::Path::new(filename);
                        match source_map
                            .get_by_path(path)
                            .and_then(|file| Some((file, file.line_start(lineno as usize)?)))
                        {
                            Some((file, span_start)) => (
                                rustledger_parser::Span::new(span_start, span_start),
                                file.id as u16,
                            ),
                            None => (
                                rustledger_parser::Span::ZERO,
                                source_map.placeholder_file_id(path, lineno),
                            ),
                        }
                    }
                    _ => (
                        rustledger_parser::Span::ZERO,
                        rustledger_parser::SYNTHESIZED_FILE_ID,
                    ),
                };
                let Some(mut directive) = convert_plugin_entry(&wrapper, errors, stated_totals)
                else {
                    return Ok(false);
                };
                sanitize_inner_posting_spans(&mut directive, source_map);
                new_directives.push(Spanned::new(directive, span).with_file_id(file_id as usize));
            }
            PluginOp::Delete(_) => {}
        }
    }

    if stale_decisions {
        for spanned in &mut new_directives {
            if let Directive::Transaction(txn) = &mut spanned.value {
                txn.forget_booking();
            }
        }
    }
    *directives = new_directives;
    Ok(true)
}

/// Whether a plugin's `ops` change which lots the booked stream holds when:
/// they delete, rewrite or insert a transaction with a cost spec, or keep
/// the input out of its order. Booking's recorded decisions then no longer
/// describe the stream (see `apply_plugin_ops`). Conservative: rewriting a
/// cost-bearing transaction counts even if the plugin only added metadata.
#[cfg(feature = "plugins")]
fn plugin_ops_move_lots(
    directives: &[Spanned<Directive>],
    ops: &[rustledger_plugin::PluginOp],
) -> bool {
    use rustledger_plugin::PluginOp;

    let carries_cost = |directive: &Directive| {
        matches!(directive, Directive::Transaction(txn)
            if txn.postings.iter().any(|p| p.cost.is_some()))
    };
    let wrapper_carries_cost = |wrapper: &rustledger_plugin::DirectiveWrapper| {
        matches!(&wrapper.data, rustledger_plugin::types::DirectiveData::Transaction(txn)
            if txn.postings.iter().any(|p| p.cost.is_some()))
    };
    let mut last: Option<usize> = None;
    for op in ops {
        match op {
            PluginOp::Keep(i) => {
                if last.is_some_and(|l| *i <= l) {
                    return true;
                }
                last = Some(*i);
            }
            PluginOp::Modify(i, wrapper) => {
                if carries_cost(&directives[*i].value) || wrapper_carries_cost(wrapper) {
                    return true;
                }
                if last.is_some_and(|l| *i <= l) {
                    return true;
                }
                last = Some(*i);
            }
            PluginOp::Delete(i) => {
                if carries_cost(&directives[*i].value) {
                    return true;
                }
            }
            PluginOp::Insert(wrapper) => {
                if wrapper_carries_cost(wrapper) {
                    return true;
                }
            }
        }
    }
    false
}

/// `wrapper` as a directive, or `None` after reporting why it cannot be
/// one. A plugin is not trusted to return well-formed entries: before
/// #2500's second review one bad date from a WASM or Python plugin
/// aborted the whole load (`processing pipeline failed`, exit 2, every
/// other diagnostic lost). Now the plugin's changes are discarded, as
/// for an op set that does not cover its input, and the load goes on.
#[cfg(feature = "plugins")]
/// `stated_totals` is the ledger's `use_total_cost_lot_matching`: only then
/// is a booked cost whose total is the one the author stated accepted.
fn convert_plugin_entry(
    wrapper: &rustledger_plugin::DirectiveWrapper,
    errors: &mut Vec<LedgerError>,
    stated_totals: bool,
) -> Option<Directive> {
    match rustledger_plugin::wrapper_to_directive_with(wrapper, stated_totals) {
        Ok(directive) => Some(directive),
        Err(e) => {
            errors.push(
                LedgerError::error(
                    "PLUGIN",
                    // The reason quotes the plugin's value (a date, say).
                    format!(
                        "plugin returned an entry that is not valid ({}); \
                         its changes were discarded",
                        rustledger_plugin::escape_untrusted_text(&e.to_string())
                    ),
                )
                .with_phase("plugin")
                .with_plugin_failure(),
            );
            None
        }
    }
}

/// Reset any inner `Spanned<Posting>` whose location does not refer to a
/// real loaded source range to [`Spanned::synthesized`]. Plugins are not
/// trusted to return well-formed `file_id` + byte ranges; without this,
/// a misbehaving plugin could induce out-of-bounds LSP text edits.
///
/// A span is considered valid when:
/// - `file_id == SYNTHESIZED_FILE_ID` (genuine synthesis), OR
/// - the `file_id` resolves in `SourceMap` AND `0 <= start <= end <= len`
///   for that file's source.
///
/// Everything else collapses to `Spanned::synthesized(posting)`. As a
/// final pass, synthesized postings that arrived with a non-zero span
/// are normalized to `Span::ZERO` so the in-memory state matches the
/// `Spanned::synthesized` constructor's contract (`file_id` +
/// `Span::ZERO`).
#[cfg(feature = "plugins")]
fn sanitize_inner_posting_spans(directive: &mut Directive, source_map: &SourceMap) {
    use rustledger_core::Span;
    use rustledger_parser::SYNTHESIZED_FILE_ID;
    if let Directive::Transaction(txn) = directive {
        for p in &mut txn.postings {
            let ok = if p.file_id == SYNTHESIZED_FILE_ID {
                true
            } else {
                source_map.get(p.file_id as usize).is_some_and(|f| {
                    p.span.start() <= p.span.end() && p.span.end() <= f.source.len()
                })
            };
            if !ok {
                let inner = std::mem::replace(
                    &mut p.value,
                    rustledger_core::Posting::auto(rustledger_core::InternedStr::from("")),
                );
                *p = rustledger_core::Spanned::synthesized(inner);
            } else if p.file_id == SYNTHESIZED_FILE_ID && p.span != Span::ZERO {
                // Synthesized → span is meaningless; normalize so the
                // state is consistent with `Spanned::synthesized`.
                p.span = Span::ZERO;
            }
        }
    }
}

/// Map loader [`Options`] to [`rustledger_validate::ValidationOptions`].
///
/// The single source of truth for the *option-derived* validation settings:
/// custom account-type names (`name_*`) and the tolerance options
/// (`inferred_tolerance_default`, `inferred_tolerance_multiplier`,
/// `infer_tolerance_from_cost`). Path-relative settings (document directories)
/// and the effective booking method are layered on by callers that hold the
/// necessary context — see `build_validation_options`.
///
/// Both `rledger check` (via `build_validation_options`) and the LSP/MCP
/// diagnostics path call this, so the two cannot drift. Issue #1648 was exactly
/// that drift: the LSP built its own `ValidationOptions` that dropped the
/// tolerance options, so it reported residual errors `check` did not.
#[cfg(feature = "validation")]
#[must_use]
pub fn validation_options_from_options(
    options: &Options,
) -> rustledger_validate::ValidationOptions {
    rustledger_validate::ValidationOptions::default()
        .with_account_types(
            options
                .account_types()
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
        )
        .with_infer_tolerance_from_cost(options.infer_tolerance_from_cost)
        .with_tolerance_multiplier(options.inferred_tolerance_multiplier)
        .with_inferred_tolerance_default(options.inferred_tolerance_default.clone())
        // The effective method, by the one rule `process` uses, against the
        // default `LoadOptions` (callers without a `LoadOptions` of their own,
        // the LSP, load with it). `build_validation_options` overrides this
        // with the effective method for the caller's `LoadOptions`. The LSP
        // books with this value too, so it must not be a second copy of the
        // rule that could drift from `check` (#2386).
        .with_default_booking_method(
            options.effective_booking_method(LoadOptions::default().booking_method),
        )
        // Not read by the validator: the LSP books with it, as `check` does.
        .with_total_cost_lot_matching(options.use_total_cost_lot_matching)
        // Raw mode and declared built-ins (#3239): the checks of beancount's
        // built-in plugins.
        .with_builtin_plugins(options.builtin_plugins())
}

/// Resolve `documents` option directories to filesystem paths.
///
/// Absolute entries pass through; relative entries join onto `base_dir` when it
/// is `Some`, otherwise are kept as-is (single-file buffers without an on-disk
/// path). Shared so `check` and the LSP resolve document directories identically.
///
/// NOT gated on the `validation` feature. It used to be, which is half of why
/// the E7006 existence check in `options.rs` grew its own `Path::new(value)`
/// instead of calling this — and that resolved against the process CWD (#1999).
/// A path helper with no validation dependency has no reason to be unavailable
/// to the loader.
#[must_use]
pub fn resolve_document_dirs(
    documents: &[String],
    base_dir: Option<&std::path::Path>,
) -> Vec<std::path::PathBuf> {
    documents
        .iter()
        .map(|d| {
            let path = std::path::Path::new(d);
            if path.is_absolute() {
                path.to_path_buf()
            } else if let Some(base) = base_dir {
                base.join(path)
            } else {
                path.to_path_buf()
            }
        })
        .collect()
}

/// E7006 warnings for `option "documents"` roots that do not exist on disk.
///
/// The single source of truth for the check. `Loader::load` calls it with the
/// ledger's directory; the LSP's single-file fallback calls it with the open
/// buffer's directory. It deliberately does NOT live in `Options::set`, which
/// has no base dir and so could only ever ask about the process CWD — that was
/// #1999, where `rledger check sub/ledger.bean` reported a document root that
/// was sitting right next to the ledger.
///
/// A `None` `base_dir` (an unsaved buffer with no path) checks only absolute
/// roots. Relative ones are skipped rather than guessed at, because the only
/// thing left to resolve them against is the CWD, and that is the bug.
///
/// Probing goes through `fs` rather than [`std::path::Path::exists`] so the
/// check honors the loader's injected filesystem instead of reaching past it
/// to the host. That matters for in-memory loads: a [`VirtualFileSystem`] has
/// no directory entries, and a raw host probe would warn on every one.
///
/// [`VirtualFileSystem`]: crate::VirtualFileSystem
#[must_use]
pub fn document_root_warnings(
    documents: &[String],
    base_dir: Option<&std::path::Path>,
    fs: &dyn crate::vfs::FileSystem,
) -> Vec<crate::options::OptionWarning> {
    documents
        .iter()
        .zip(resolve_document_dirs(documents, base_dir))
        .filter(|(value, _)| base_dir.is_some() || std::path::Path::new(value).is_absolute())
        .filter(|(_, resolved)| !fs.dir_exists(resolved))
        .map(|(value, resolved)| crate::options::OptionWarning {
            code: "E7006",
            message: format!(
                "Document root '{value}' does not exist (resolved to '{}')",
                resolved.display()
            ),
            option: "documents".to_string(),
            value: value.clone(),
            // Located by `Options::locate`, which knows where each value was
            // written; this function sees only the values.
            site: None,
        })
        .collect()
}

/// Each directive's place in beancount's entry order: its line, as
/// beancount numbers it, and its file's place in the load.
///
/// For the validator's
/// [`rustledger_validate::ValidationOptions::source_lines`]. A loaded
/// file's directive has the line of its byte offset, whichever file it is
/// in (#2901), ranked by its file's place in beancount's breadth-first
/// parse order ([`SourceMap::parse_ranks`], #2936). A plugin's directive
/// has the line the plugin gave it ([`SourceMap::placeholder`]:
/// `auto_accounts` numbers its `open`s by the account's place in its
/// sorted list), ranked ahead of every file, and one with no location at
/// all (a synthesized directive) has line 0. See
/// [`rustledger_booking::SourcePosition`].
///
/// Cheap to take: no line table is built or copied until a lookup needs
/// it (the validator only looks when the ledger has a `pad`), and the
/// placeholders a plugin adds later are seen.
#[cfg(feature = "validation")]
#[must_use]
pub fn source_lines(source_map: &SourceMap) -> rustledger_validate::SourceLines {
    source_lines_overlaid(source_map, [])
}

/// [`source_lines`], with the lines of each `(file_id, text)` in `buffers`
/// read from that text instead of the map's.
///
/// For an editor's buffers, whose unsaved edits moved the lines the
/// directives validated from them sit on.
#[cfg(feature = "validation")]
#[must_use]
pub fn source_lines_overlaid<'a>(
    source_map: &SourceMap,
    buffers: impl IntoIterator<Item = (u16, &'a str)>,
) -> rustledger_validate::SourceLines {
    let mut files: Vec<crate::source_map::DetachedLines> = source_map
        .files()
        .iter()
        .map(crate::SourceFile::detached_lines)
        .collect();
    for (file_id, text) in buffers {
        if let Some(lines) = files.get_mut(usize::from(file_id)) {
            *lines = crate::source_map::DetachedLines::of_text(text);
        }
    }
    detached_source_lines(
        files,
        source_map.parse_ranks(),
        Some(source_map.placeholder_lines()),
    )
    .with_parse_errors(source_map.parse_error_starts().to_vec())
}

/// [`source_lines`] for one text standing alone as file 0: an editor's
/// buffer validated outside any loaded ledger, which has no [`SourceMap`].
#[cfg(feature = "validation")]
#[must_use]
pub fn source_lines_of_text(text: &str) -> rustledger_validate::SourceLines {
    detached_source_lines(
        vec![crate::source_map::DetachedLines::of_text(text)],
        vec![0],
        None,
    )
}

/// The positions, and the text (for the validator's error-recovery check,
/// #2954), of `files` by file id, each ranked by its place in `ranks`
/// (by file id; [`SourceMap::parse_ranks`]); any other id is a placeholder
/// location.
#[cfg(feature = "validation")]
fn detached_source_lines(
    files: Vec<crate::source_map::DetachedLines>,
    ranks: Vec<usize>,
    placeholders: Option<crate::source_map::PlaceholderLines>,
) -> rustledger_validate::SourceLines {
    use rustledger_booking::SourcePosition;
    let files = std::sync::Arc::new(files);
    let texts = std::sync::Arc::clone(&files);
    rustledger_validate::SourceLines::new(move |file_id, offset| {
        if let Some(lines) = files.get(usize::from(file_id)) {
            let rank = ranks
                .get(usize::from(file_id))
                .copied()
                .unwrap_or(usize::from(file_id));
            SourcePosition::in_parsed_file(lines.line(offset), rank)
        } else {
            let line = placeholders
                .as_ref()
                .and_then(|p| p.line(file_id))
                .map_or(0, |line| line as usize);
            SourcePosition::from_plugin(line)
        }
    })
    .with_text(move |file_id, range| {
        texts
            .get(usize::from(file_id))
            .and_then(|lines| lines.text(range))
            .map(str::to_string)
    })
}

/// Per-`file_id` source-file directories, parallel to `source_map.files()`.
///
/// Lets the validator resolve a relative `document` path against its own
/// directive's file (matching Beancount and `include`) instead of the CWD:
/// the directory the file was opened from, symlinks kept (#2635).
#[cfg(feature = "validation")]
#[must_use]
pub fn document_source_dirs(source_map: &SourceMap) -> Vec<std::path::PathBuf> {
    source_map
        .files()
        .iter()
        .map(|f| f.dir().to_path_buf())
        .collect()
}

/// Build a [`rustledger_validate::ValidationOptions`] from loader-level file options.
///
/// Layers the per-file document source directories and the *effective* booking
/// method onto [`validation_options_from_options`] (the shared option-derived
/// core). Factored out of the old `run_validation` so both the early and late
/// phases in `process()` share the same `ValidationSession` configuration.
#[cfg(feature = "validation")]
fn build_validation_options(
    file_options: &Options,
    source_map: &SourceMap,
    filesystem: &std::sync::Arc<dyn crate::FileSystem>,
    default_booking_method: BookingMethod,
) -> rustledger_validate::ValidationOptions {
    // A relative `document` path resolves against its own directive's file,
    // never against an `option "documents"` root (#2650); the roots only feed
    // E8001's hint, resolved as discovery resolves them.
    let base_dir = source_map
        .files()
        .first()
        .map_or_else(|| std::path::Path::new("."), crate::SourceFile::dir);
    validation_options_from_options(file_options)
        .with_document_source_dirs(document_source_dirs(source_map))
        // Every `document` path was resolved as its file was read
        // (`resolve_document_path`, #3482) or built resolved (discovery):
        // none is joined onto its file's directory a second time.
        .with_document_paths_resolved(true)
        // A `document`'s file is looked for where the ledger's files were
        // read: the disk for `rledger check`, the file map or the host's
        // callbacks for WASM. `Path::exists` reached past the loader's
        // filesystem to the process's, which on wasm32-unknown-unknown
        // answers "no" to every path (#3621).
        .with_document_exists({
            let fs = std::sync::Arc::clone(filesystem);
            rustledger_validate::DocumentExists::new(move |path| fs.exists(path))
        })
        .with_document_roots(resolve_document_dirs(
            &file_options.documents,
            Some(base_dir),
        ))
        .with_default_booking_method(default_booking_method)
        .with_source_lines(source_lines(source_map))
}

/// Convert a batch of [`rustledger_validate::ValidationError`]s into
/// loader-level [`LedgerError`]s (with resolved `file:line:column`
/// locations) and append to the existing list.
///
/// Factored out so both validation phases in `process()` share the
/// same conversion path, [`validation_error_to_ledger_error`].
#[cfg(feature = "validation")]
fn ledger_errors_extend(
    errors: &mut Vec<LedgerError>,
    validation_errors: &[rustledger_validate::ValidationError],
    source_map: &SourceMap,
) {
    errors.extend(
        validation_errors
            .iter()
            .map(|err| validation_error_to_ledger_error(err, source_map)),
    );
}

/// A validation finding as the [`LedgerError`] `rledger check` reports.
///
/// The one rule for what a finding's `ValidationError` fields become on the
/// wire:
///
/// - `message`: the finding's text, with its advisory `note` (if any) folded
///   in as `"{message}\n  note: {note}"`, so the note reaches every format
///   (JSON diagnostic, CLI report) without a field of its own;
/// - `hint`: the finding's `hint` (a suggested fix, which `check` prints as
///   `help:`), and only that. Neither the `note` nor the `context` becomes a
///   hint;
/// - `context` is not carried;
/// - `code`, `severity` (a warning code is a warning), and `phase` (`parse`
///   for a parse-phase code, else `validate`);
/// - the location: the start of the span, located in its file by
///   [`SourceMap::locate`], and the span itself in `source_span`.
///
/// `process` converts every finding through this, so `rledger check` reports
/// what it gives. WASM's single-source surfaces (`validateSource`,
/// `ParsedLedger`) call it too (`validation_error_to_wasm` in
/// `rustledger-wasm/src/helpers.rs`), keep its message, code, phase, hint and
/// severity, and place the finding by their own rule. They used to promote the
/// `note`, else the `context`, into `hint`, so a failing balance carried a
/// hint (`difference: 1, tolerance: 0`) that `check` does not give (#2972);
/// `test_validation_findings_match_the_loaders` in
/// `rustledger-wasm/src/helpers.rs` pins the two to agree.
#[cfg(feature = "validation")]
#[must_use]
pub fn validation_error_to_ledger_error(
    err: &rustledger_validate::ValidationError,
    source_map: &SourceMap,
) -> LedgerError {
    let phase = if err.code.is_parse_phase() {
        "parse"
    } else {
        "validate"
    };
    let severity_level = if err.code.is_warning() {
        ErrorSeverity::Warning
    } else {
        ErrorSeverity::Error
    };
    // Fold the advisory note (if any) into the message so it propagates
    // through every downstream format (LedgerError, JSON diagnostic, CLI
    // report) without each one needing a dedicated field.
    let message = match &err.note {
        Some(note) => format!("{err}\n  note: {note}"),
        None => err.to_string(),
    };
    // Resolve span + file_id into a file/line/column triple so CLI and
    // LSP consumers can render `file:line:col` headers without having
    // to do the lookup themselves (issue #901).
    let location = err
        .span
        .and_then(|span| source_map.locate(err.file_id?, span.start()));
    LedgerError {
        severity: severity_level,
        code: err.code.code().to_string(),
        message,
        location,
        source_span: err.span.map(|s| (s.start(), s.end())),
        file_id: err.file_id,
        phase: phase.to_string(),
        hint: err.hint.clone(),
        booking_failure: false,
        plugin_failure: false,
        blocking_load: false,
        load_error: false,
        option_refusal: false,
        validation_finding: true,
        restates_e3002: false,
    }
}

/// Load and fully process a beancount file.
///
/// This is the main entry point, equivalent to Python's `loader.load_file()`.
/// It performs: parse → sort → synth-plugins → Early → book → regular-plugins → Late → finalize.
///
/// # Example
///
/// ```ignore
/// use rustledger_loader::{load, LoadOptions};
/// use std::path::Path;
///
/// let ledger = load(Path::new("ledger.beancount"), LoadOptions::default())?;
/// for error in &ledger.errors {
///     eprintln!("{}: {}", error.code, error.message);
/// }
/// ```
pub fn load(path: &Path, options: &LoadOptions) -> Result<Ledger, ProcessError> {
    let mut loader = crate::Loader::new();

    if options.path_security {
        loader = loader.with_path_security(true);
    }

    let raw = loader.load(path)?;
    process(raw, options)
}

/// Like [`load`], but with a caller-provided [`FileSystem`](crate::FileSystem).
///
/// Lets the WASI component inject a filesystem whose
/// [`decrypt`](crate::FileSystem::decrypt) delegates to a host capability, so
/// GPG-encrypted ledgers load in the sandbox (a WASI guest can neither spawn
/// `gpg` nor reach the keyring) — #1667.
///
/// # Errors
///
/// Returns a [`ProcessError`] if loading or processing fails.
pub fn load_with_fs(
    path: &Path,
    options: &LoadOptions,
    fs: Box<dyn crate::FileSystem>,
) -> Result<Ledger, ProcessError> {
    let mut loader = crate::Loader::new().with_filesystem(fs);

    if options.path_security {
        loader = loader.with_path_security(true);
    }

    let raw = loader.load(path)?;
    process(raw, options)
}

/// Load a beancount file without processing.
///
/// This returns raw directives without sorting, booking, or plugins.
/// Use this when you need the original parse output.
pub fn load_raw(path: &Path) -> Result<LoadResult, LoadError> {
    crate::Loader::new().load(path)
}

/// Actionable error for a Python plugin referenced by module name. `file` is the
/// module's resolved source path when system Python could find it. The raw
/// "module not found" reads as a venv/PYTHONPATH problem, so name the
/// unsupported form and point at the file path instead. (#1432)
#[cfg(feature = "plugins")]
fn module_ref_message(raw_name: &str, file: Option<&str>) -> String {
    match file {
        Some(path) => format!(
            "Python plugin \"{raw_name}\" is not supported by module name; \
             reference the file directly: plugin \"{path}\""
        ),
        None => format!(
            "Python plugin \"{raw_name}\" is not supported by module name; \
             reference the file directly, e.g. plugin \"/path/to/plugin.py\". \
             The plugin sandbox cannot see the host venv, so the plugin must be \
             self-contained (stdlib plus the beancount compat shim)."
        ),
    }
}

/// Map a typed [`rustledger_plugin::PluginResolveError`] to a host `LedgerError`,
/// preserving the loader's plugin error codes (`E8001`/`E8004`/`E8005`/`PLUGIN`)
/// and messages. The `rustledger-plugin` dispatcher is runtime-knowledge-pure
/// and does not own these codes; this is where the host convention is applied.
/// Appended to the "requires the ... feature" errors: rledger's release
/// binaries are built without the plugin runtimes on purpose, so the user
/// needs to know which build has them (#2541). The phrase before it is
/// what `rustledger-ffi-component-tests`' corpus skip matches; keep it.
#[cfg(feature = "plugins")]
const NO_RUNTIMES_HINT: &str = ", which this build lacks: rledger's release binaries ship \
     without the WASM and Python plugin runtimes; `cargo install rustledger` includes them";

#[cfg(feature = "plugins")]
fn resolve_error_to_ledger(e: &rustledger_plugin::PluginResolveError) -> LedgerError {
    use rustledger_plugin::PluginResolveError as Re;
    match e {
        Re::PathOutsideBase { name } => LedgerError::error(
            "PLUGIN",
            format!("plugin path '{name}' is outside the ledger directory"),
        )
        .with_phase("plugin"),
        Re::WasmFeatureDisabled { name } => LedgerError::error(
            "PLUGIN",
            format!("WASM plugin '{name}' requires the wasm-plugins feature{NO_RUNTIMES_HINT}"),
        )
        .with_phase("plugin"),
        Re::PythonFeatureDisabled { name } => LedgerError::error(
            "E8005",
            format!(
                "Python plugin \"{name}\" requires the python-plugins feature{NO_RUNTIMES_HINT}"
            ),
        )
        .with_phase("plugin"),
        Re::PythonModuleName {
            name,
            suggested_file,
        } => LedgerError::error("E8004", module_ref_message(name, suggested_file.as_deref()))
            .with_phase("plugin"),
        Re::NotFound {
            name,
            suggested_file,
        } => match suggested_file {
            Some(path) => LedgerError::error("E8004", module_ref_message(name, Some(path)))
                .with_phase("plugin"),
            None => {
                LedgerError::error("E8001", plugin_not_found_message(name)).with_phase("plugin")
            }
        },
    }
}

/// E8001's message.
///
/// A `beancount.plugins.<name>` that beancount 3 does not
/// ship, for a plugin rledger runs natively, names the bare name that runs it
/// (#3230): it used to run the native plugin, so a ledger written that way
/// needs the one-word fix.
#[cfg(feature = "plugins")]
fn plugin_not_found_message(name: &str) -> String {
    match rustledger_plugin::unshipped_beancount_module(name) {
        Some(bare) => format!(
            "Plugin not found: \"{name}\": beancount 3 ships no such module; \
             name the native plugin by its bare name: plugin \"{bare}\""
        ),
        None => format!("Plugin not found: \"{name}\""),
    }
}

/// Map a typed [`rustledger_plugin::PluginRunError`] to a host `LedgerError`.
#[cfg(feature = "plugins")]
fn run_error_to_ledger(e: &rustledger_plugin::PluginRunError) -> LedgerError {
    use rustledger_plugin::PluginRunError as Rn;
    // The message can carry guest-chosen text (a Python exception's
    // message, a WASM module's function names in a backtrace).
    match e {
        Rn::WasmFailed { path, message } => LedgerError::error(
            "PLUGIN",
            format!(
                "WASM plugin {} failed: {}",
                path.display(),
                rustledger_plugin::escape_untrusted_text(message)
            ),
        )
        .with_phase("plugin"),
        Rn::PythonFailed { message } => LedgerError::error(
            "E8002",
            rustledger_plugin::escape_untrusted_text(message).into_owned(),
        )
        .with_phase("plugin"),
    }
}

#[cfg(all(test, feature = "validation"))]
mod finalize_price_tests {
    use rustledger_core::{Directive, PriceKind};

    /// `finalize` normalizes `@@` (total) prices to per-unit (`@`), so every
    /// loaded `Ledger` carries normalized prices by construction — the FFI
    /// component and `rledger check` cannot disagree. Regression guard for #1462,
    /// where the FFI surface lost the normalization that lived only in the CLI
    /// `check` path and so exposed the raw `@@` total.
    #[test]
    fn finalize_normalizes_total_at_at_price_to_per_unit() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("main.bean");
        std::fs::write(
            &path,
            "2024-01-01 open Assets:Cash USD\n\
             2024-01-01 open Assets:Other EUR\n\
             2024-01-02 * \"total price\"\n  \
               Assets:Cash   7 USD @@ 10 EUR\n  \
               Assets:Other  -10 EUR\n",
        )
        .unwrap();

        let ledger =
            super::load(&path, &super::LoadOptions::default()).expect("ledger should load");
        let price = ledger
            .directives
            .iter()
            .find_map(|s| match &s.value {
                Directive::Transaction(t) => t.postings.iter().find_map(|p| p.price.as_deref()),
                _ => None,
            })
            .expect("the `@@` posting should carry a price");

        assert_eq!(
            price.kind,
            PriceKind::Unit,
            "`@@` must be normalized to a per-unit price, not left as a total"
        );
        let amount = price
            .amount
            .as_ref()
            .and_then(|a| a.as_amount())
            .expect("normalized per-unit amount present");
        // 10 EUR / 7 USD = 1.4285714… per unit — NOT the raw total `10`.
        assert!(
            amount.number.to_string().starts_with("1.42857"),
            "per-unit price should be 10/7, got {}",
            amount.number
        );
    }
}

#[cfg(all(test, feature = "validation"))]
mod validation_options_tests {
    use super::validation_options_from_options;
    use crate::Options;
    use rust_decimal_macros::dec;

    /// The shared converter must carry the per-currency tolerance override
    /// (`inferred_tolerance_default`) and `name_*` account types. This is the
    /// single source of truth both `check` and the LSP/MCP go through, so they
    /// cannot drift — issue #1648, where the LSP dropped the tolerance options
    /// and reported residual errors `check` did not.
    #[test]
    fn maps_inferred_tolerance_default_and_account_types() {
        let mut opts = Options::new();
        opts.set("inferred_tolerance_default", "CLP:0.5");
        opts.set("name_assets", "Activos");

        let vo = validation_options_from_options(&opts);

        assert_eq!(vo.inferred_tolerance_default.get("CLP"), Some(&dec!(0.5)));
        assert_eq!(vo.account_types[0], "Activos");
    }
}

/// What a finding's fields become in the `LedgerError` `rledger check`
/// reports (#2972).
#[cfg(all(test, feature = "validation"))]
mod validation_error_to_ledger_error_tests {
    use super::{ErrorSeverity, SourceMap, validation_error_to_ledger_error};
    use rustledger_parser::Span;
    use rustledger_validate::{ErrorCode, ValidationError};
    use std::path::PathBuf;

    #[test]
    fn test_validation_error_to_ledger_error_folds_the_note_drops_the_context_keeps_the_hint() {
        let source = "2024-01-01 open Assets:A\n2024-01-03 balance Assets:A 2 USD\n";
        let mut map = SourceMap::new();
        let file_id = map.add_file(PathBuf::from("main.beancount"), source.into());
        let start = source.find("2024-01-03").expect("balance line");
        let mut finding = ValidationError::new(
            ErrorCode::BalanceAssertionFailed,
            "Balance failed",
            rustledger_core::naive_date(2024, 1, 3).expect("date"),
        )
        .with_context("difference: 1, tolerance: 0")
        .with_note("directive was synthesized by a plugin")
        .with_hint("assert 1 USD");
        finding.span = Some(Span::new(start, source.len()));
        finding.file_id = Some(u16::try_from(file_id).expect("file id"));

        let e = validation_error_to_ledger_error(&finding, &map);
        assert_eq!(
            e.message,
            "Balance failed\n  note: directive was synthesized by a plugin"
        );
        assert_eq!(e.hint.as_deref(), Some("assert 1 USD"));
        assert!(
            !format!("{e:?}").contains("difference: 1"),
            "the context is not carried: {e:?}"
        );
        assert_eq!(e.code, "E2001");
        assert_eq!(e.phase, "validate");
        assert_eq!(e.severity, ErrorSeverity::Error);
        assert!(e.is_validation_finding());
        assert_eq!(e.source_span, Some((start, source.len())));
        let location = e.location.expect("located");
        assert_eq!(
            (location.file, location.line, location.column),
            (PathBuf::from("main.beancount"), 2, 1)
        );

        // No note: the message is the finding's own; no hint: none is made
        // up from the context. A parse-phase code is `phase: "parse"`.
        let bare = ValidationError::new(
            ErrorCode::InvalidAccountName,
            "Invalid account name",
            rustledger_core::naive_date(2024, 1, 1).expect("date"),
        )
        .with_context("Foo:Bar");
        let e = validation_error_to_ledger_error(&bare, &map);
        assert_eq!(
            (
                e.message.as_str(),
                e.hint,
                e.phase.as_str(),
                e.location.is_none()
            ),
            ("Invalid account name", None, "parse", true)
        );
    }
}

#[cfg(test)]
mod option_errors_tests {
    use super::{ErrorSeverity, option_warnings_to_errors};
    use crate::Options;

    /// The shared mapping (#2929) reads severity, code and phase off each
    /// warning and keeps its message: an E7002 (error) and an E7003
    /// (warning, last value wins) come out as `rledger check` prints them,
    /// with no location, since one set through `Options::set` has none.
    #[test]
    fn test_option_warnings_to_errors_reads_each_warning() {
        let mut opts = Options::new();
        opts.set("booking_method", "fifo");
        opts.set("title", "A");
        opts.set("title", "B");
        assert_eq!(opts.warnings.len(), 2, "{:?}", opts.warnings);

        let errors = option_warnings_to_errors(&opts.warnings);

        assert_eq!(errors.len(), opts.warnings.len());
        for (err, warning) in errors.iter().zip(&opts.warnings) {
            assert_eq!(err.code, warning.code);
            assert_eq!(err.message, warning.message);
            assert_eq!(err.phase, warning.phase());
            let expected = if warning.is_error() {
                ErrorSeverity::Error
            } else {
                ErrorSeverity::Warning
            };
            assert_eq!(err.severity, expected, "{}", warning.code);
            assert!(err.location.is_none(), "{}", warning.code);
            assert!(!err.is_validation_finding());
            assert!(!err.blocks_queries());
        }
        assert_eq!(errors[0].code, "E7002");
        assert_eq!(errors[0].severity, ErrorSeverity::Error);
        assert_eq!(errors[1].code, "E7003");
        assert_eq!(errors[1].severity, ErrorSeverity::Warning);
    }

    /// `is_validation_finding` holds for what the validator reported (a
    /// failed `balance`) and not for a booking failure, though booking raises
    /// the validator's codes: the FFI's host plugins are gated on the second
    /// and must not be on the first (#2935).
    #[cfg(feature = "validation")]
    #[test]
    fn test_is_validation_finding_marks_the_validators_errors_only() {
        let mut vfs = crate::VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            "2024-01-01 open Assets:A USD\n\
             2024-01-01 open Assets:B\n\
             2024-01-02 balance Assets:A 5 USD\n\
             2024-01-03 * \"sell what is not held\"\n  Assets:B  -1 HOOL {}\n  Assets:A\n",
        );
        let raw = crate::Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(std::path::Path::new("main.beancount"))
            .expect("loads");
        let options = super::LoadOptions {
            validate: true,
            ..Default::default()
        };
        let ledger = super::process(raw, &options).expect("processes");

        let balance = ledger
            .errors
            .iter()
            .find(|e| e.code == "E2001")
            .unwrap_or_else(|| panic!("a failed balance: {:?}", ledger.errors));
        assert!(balance.is_validation_finding());
        let booking = ledger
            .errors
            .iter()
            .find(|e| e.is_booking_failure())
            .unwrap_or_else(|| panic!("a booking failure: {:?}", ledger.errors));
        assert!(!booking.is_validation_finding(), "{booking:?}");
    }

    /// A query surface lists the refusal where the rejected `booking_method`'s
    /// E7002 is, once, and every other option diagnostic as a load lists it
    /// (#2911, #2929).
    #[test]
    fn test_query_option_errors_replaces_the_refused_e7002() {
        let mut vfs = crate::VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            "option \"title\" \"A\"\n\
             option \"booking_method\" \"fifo\"\n\
             option \"title\" \"B\"\n\
             2024-01-01 open Assets:A\n",
        );
        let raw = crate::Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(std::path::Path::new("main.beancount"))
            .expect("loads");
        let ledger = super::process(raw, &super::LoadOptions::default()).expect("processes");

        let load: Vec<_> = option_warnings_to_errors(&ledger.options.warnings);
        let query = ledger.query_option_errors();
        assert_eq!(load.len(), 2, "{load:?}");
        assert_eq!(query.len(), 2, "{query:?}");
        let refusal = ledger.query_refusal().expect("fifo refuses");
        let e7002 = load
            .iter()
            .position(|e| e.code == "E7002")
            .expect("the E7002");
        assert!(load[e7002].message.starts_with("Invalid value \"fifo\""));
        assert_eq!(query[e7002].message, refusal.message);
        assert!(query[e7002].blocks_queries());
        assert_eq!(
            query[e7002].location.as_ref().map(|l| l.line),
            load[e7002].location.as_ref().map(|l| l.line),
            "at the option's line"
        );
        let other = 1 - e7002;
        assert_eq!(query[other].message, load[other].message);
    }

    /// The refusal replaces the E7002 of the rejection it is about, matched
    /// by its site too: with the same bad `booking_method` in the main file
    /// and in an include, the refusal is at the main file's line, and the
    /// include's E7002 is listed as it is.
    #[test]
    fn test_query_option_errors_replaces_the_e7002_at_the_refusals_site() {
        let mut vfs = crate::VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            "option \"booking_method\" \"fifo\"\n\
             include \"inc.beancount\"\n\
             2024-01-01 open Assets:A\n",
        );
        vfs.add_file("inc.beancount", "option \"booking_method\" \"fifo\"\n");
        let raw = crate::Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(std::path::Path::new("main.beancount"))
            .expect("loads");
        let ledger = super::process(raw, &super::LoadOptions::default()).expect("processes");
        let refusal = ledger.query_refusal().expect("fifo refuses");

        let at = |e: &super::LedgerError| {
            e.location.as_ref().map(|l| {
                (
                    l.file
                        .file_name()
                        .and_then(|n| n.to_str())
                        .unwrap_or("")
                        .to_string(),
                    l.line,
                )
            })
        };
        let query: Vec<_> = ledger
            .query_option_errors()
            .iter()
            .filter(|e| e.code == "E7002")
            .map(|e| (at(e), e.message == refusal.message))
            .collect();
        assert_eq!(
            query,
            vec![
                (Some(("main.beancount".to_string(), 1)), true),
                (Some(("inc.beancount".to_string(), 1)), false),
            ],
            "{:?}",
            ledger.options.warnings
        );
    }
}

#[cfg(all(test, feature = "plugins"))]
mod sanitize_tests {
    use super::sanitize_inner_posting_spans;
    use crate::source_map::SourceMap;
    use rust_decimal_macros::dec;
    use rustledger_core::{
        Amount, Directive, IncompleteAmount, Posting, SYNTHESIZED_FILE_ID, Span, Spanned,
        Transaction,
    };
    use std::path::PathBuf;

    fn txn_with_postings(postings: Vec<Spanned<Posting>>) -> Directive {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let mut txn = Transaction::new(date, "x");
        txn.postings = postings;
        Directive::Transaction(txn)
    }

    fn posting_at(file_id: u16, span: Span) -> Spanned<Posting> {
        let p = Posting::with_incomplete(
            "Assets:Cash",
            IncompleteAmount::Complete(Amount::new(dec!(1), "USD")),
        );
        Spanned::new(p, span).with_file_id(file_id as usize)
    }

    fn source_map_with_one_file(source: &str) -> (SourceMap, u16) {
        let mut sm = SourceMap::new();
        let id = sm.add_file(PathBuf::from("test.bean"), source.into());
        (sm, id as u16)
    }

    #[test]
    fn span_within_real_file_is_preserved() {
        let (sm, fid) = source_map_with_one_file("0123456789");
        let mut d = txn_with_postings(vec![posting_at(fid, Span::new(2, 6))]);
        sanitize_inner_posting_spans(&mut d, &sm);
        let Directive::Transaction(t) = &d else {
            unreachable!()
        };
        assert_eq!(t.postings[0].file_id, fid);
        assert_eq!(t.postings[0].span, Span::new(2, 6));
    }

    #[test]
    fn span_past_eof_is_reset_to_synthesized() {
        // Bug case: a misbehaving plugin claims the posting extends past
        // the file's actual length. The sanitizer must reject it so the
        // LSP can't be tricked into producing an out-of-bounds TextEdit.
        let (sm, fid) = source_map_with_one_file("0123456789"); // 10 bytes
        let mut d = txn_with_postings(vec![posting_at(fid, Span::new(0, 9999))]);
        sanitize_inner_posting_spans(&mut d, &sm);
        let Directive::Transaction(t) = &d else {
            unreachable!()
        };
        assert_eq!(t.postings[0].file_id, SYNTHESIZED_FILE_ID);
        assert_eq!(t.postings[0].span, Span::ZERO);
    }

    #[test]
    fn unknown_file_id_is_reset_to_synthesized() {
        // Plugin claims a file_id that the host's SourceMap doesn't know.
        let (sm, _real) = source_map_with_one_file("hello");
        let mut d = txn_with_postings(vec![posting_at(123, Span::new(0, 5))]);
        sanitize_inner_posting_spans(&mut d, &sm);
        let Directive::Transaction(t) = &d else {
            unreachable!()
        };
        assert_eq!(t.postings[0].file_id, SYNTHESIZED_FILE_ID);
        assert_eq!(t.postings[0].span, Span::ZERO);
    }

    #[test]
    fn start_after_end_is_reset_to_synthesized() {
        let (sm, fid) = source_map_with_one_file("abcdef");
        let mut d = txn_with_postings(vec![posting_at(fid, Span::new(5, 2))]);
        sanitize_inner_posting_spans(&mut d, &sm);
        let Directive::Transaction(t) = &d else {
            unreachable!()
        };
        assert_eq!(t.postings[0].file_id, SYNTHESIZED_FILE_ID);
        assert_eq!(t.postings[0].span, Span::ZERO);
    }

    #[test]
    fn synthesized_file_id_is_left_alone_but_span_normalized() {
        // file_id == SYNTHESIZED_FILE_ID with a non-zero span: the
        // sanitizer leaves it synthesized (span is meaningless for
        // synth postings) but normalizes to Span::ZERO for tidy state.
        let (sm, _fid) = source_map_with_one_file("x");
        let mut d = txn_with_postings(vec![posting_at(SYNTHESIZED_FILE_ID, Span::new(100, 200))]);
        sanitize_inner_posting_spans(&mut d, &sm);
        let Directive::Transaction(t) = &d else {
            unreachable!()
        };
        assert_eq!(t.postings[0].file_id, SYNTHESIZED_FILE_ID);
        assert_eq!(t.postings[0].span, Span::ZERO, "synth span normalized");
    }

    #[test]
    fn boundary_span_eq_source_len_is_valid() {
        // end == source.len() is the canonical "to-end-of-file" span;
        // must not be rejected.
        let (sm, fid) = source_map_with_one_file("abcd");
        let mut d = txn_with_postings(vec![posting_at(fid, Span::new(0, 4))]);
        sanitize_inner_posting_spans(&mut d, &sm);
        let Directive::Transaction(t) = &d else {
            unreachable!()
        };
        assert_eq!(t.postings[0].file_id, fid);
        assert_eq!(t.postings[0].span, Span::new(0, 4));
    }

    #[test]
    fn non_transaction_directive_is_left_alone() {
        // Sanitizer only walks transactions; other directive types have
        // no inner posting spans.
        let (sm, _fid) = source_map_with_one_file("x");
        let mut d = Directive::Open(rustledger_core::Open {
            date: rustledger_core::naive_date(2024, 1, 1).unwrap(),
            account: "Assets:Bank".into(),
            currencies: vec![],
            booking: None,
            meta: Default::default(),
        });
        sanitize_inner_posting_spans(&mut d, &sm); // no panic, no change
        assert!(matches!(d, Directive::Open(_)));
    }
}

/// Booking's recorded decisions survive a plugin that leaves the booked
/// stream's lots alone, and are forgotten by one that moves them (#2390).
#[cfg(all(test, feature = "plugins"))]
mod plugin_decision_tests {
    use super::apply_plugin_ops;
    use crate::source_map::SourceMap;
    use rust_decimal_macros::dec;
    use rustledger_core::{
        Amount, BookingDecision, CostNumber, CostSpec, Directive, Posting, Spanned, Transaction,
    };
    use rustledger_plugin::PluginOp;

    fn txn(units: rust_decimal::Decimal, decision: BookingDecision) -> Directive {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let mut stock = Posting::new("Assets:Stock", Amount::new(units, "X")).with_cost(
            CostSpec::empty()
                .with_number(CostNumber::PerUnit { value: dec!(100) })
                .with_currency("USD"),
        );
        stock.booking = decision;
        Directive::Transaction(
            Transaction::new(date, "x")
                .with_synthesized_posting(stock)
                .with_synthesized_posting(Posting::new(
                    "Assets:Cash",
                    Amount::new(units * dec!(-100), "USD"),
                )),
        )
    }

    fn cash_only() -> Directive {
        let date = rustledger_core::naive_date(2024, 1, 16).unwrap();
        Directive::Transaction(
            Transaction::new(date, "fee")
                .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-1), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Expenses:Fees",
                    Amount::new(dec!(1), "USD"),
                )),
        )
    }

    fn wrapper(d: &Directive) -> rustledger_plugin::DirectiveWrapper {
        rustledger_plugin::directive_to_wrapper_with_location(d, None, None)
    }

    /// The decision on each kept stock posting after applying `ops` to a
    /// booked buy and sale.
    fn after(ops: impl FnOnce(&[Spanned<Directive>]) -> Vec<PluginOp>) -> Vec<BookingDecision> {
        let mut directives: Vec<Spanned<Directive>> = [
            txn(dec!(5), BookingDecision::Augment),
            txn(dec!(-2), BookingDecision::Reduce),
        ]
        .into_iter()
        .map(Spanned::synthesized)
        .collect();
        let ops = ops(&directives);
        let mut errors = Vec::new();
        apply_plugin_ops(&mut directives, ops, &mut errors, &SourceMap::new(), false).unwrap();
        assert!(errors.is_empty(), "{errors:?}");
        directives
            .iter()
            .filter_map(|d| match &d.value {
                Directive::Transaction(t) => t
                    .postings
                    .iter()
                    .find(|p| p.account.as_str() == "Assets:Stock")
                    .map(|p| p.booking),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn decisions_survive_a_plugin_that_moves_no_lots() {
        use BookingDecision::{Augment, Reduce};
        assert_eq!(
            after(|_| vec![PluginOp::Keep(0), PluginOp::Keep(1)]),
            [Augment, Reduce]
        );
        // Adding a transaction without a cost moves no lot.
        assert_eq!(
            after(|_| vec![
                PluginOp::Keep(0),
                PluginOp::Insert(wrapper(&cash_only())),
                PluginOp::Keep(1),
            ]),
            [Augment, Reduce]
        );
    }

    #[test]
    fn decisions_are_forgotten_when_a_plugin_moves_lots() {
        use BookingDecision::Undecided;
        // The buy is gone, so the sale's "reduce" describes lots that are not
        // in the stream any more.
        assert_eq!(
            after(|_| vec![PluginOp::Delete(0), PluginOp::Keep(1)]),
            [Undecided]
        );
        // A new lot, which every later posting is realized against.
        assert_eq!(
            after(|_| vec![
                PluginOp::Insert(wrapper(&txn(dec!(3), BookingDecision::Undecided))),
                PluginOp::Keep(0),
                PluginOp::Keep(1),
            ]),
            [Undecided, Undecided, Undecided]
        );
        // A rewritten cost-bearing transaction, and a reordered stream.
        assert_eq!(
            after(|d| vec![PluginOp::Modify(0, wrapper(&d[0].value)), PluginOp::Keep(1)]),
            [Undecided, Undecided]
        );
        assert_eq!(
            after(|_| vec![PluginOp::Keep(1), PluginOp::Keep(0)]),
            [Undecided, Undecided]
        );
    }

    /// `apply_plugin_ops` says the stream changed for every op set but the
    /// input kept whole and in order (or one it discards), so booking's
    /// record (`rustledger_booking::BookingRecord`) reaches the validator
    /// only for the stream booking produced.
    #[test]
    fn test_apply_plugin_ops_reports_whether_the_stream_changed() {
        let changed = |ops: fn(&[Spanned<Directive>]) -> Vec<PluginOp>| {
            let mut directives: Vec<Spanned<Directive>> = [
                txn(dec!(5), BookingDecision::Augment),
                txn(dec!(-2), BookingDecision::Reduce),
            ]
            .into_iter()
            .map(Spanned::synthesized)
            .collect();
            let before = format!("{directives:?}");
            let ops = ops(&directives);
            let mut errors = Vec::new();
            let changed =
                apply_plugin_ops(&mut directives, ops, &mut errors, &SourceMap::new(), false)
                    .unwrap();
            if !changed {
                assert_eq!(format!("{directives:?}"), before, "unchanged, it said");
            }
            changed
        };
        assert!(!changed(|_| vec![PluginOp::Keep(0), PluginOp::Keep(1)]));
        // Discarded (not a cover of the input): left as it was.
        assert!(!changed(|_| vec![PluginOp::Keep(0)]));
        let changing: [fn(&[Spanned<Directive>]) -> Vec<PluginOp>; 4] = [
            |_| vec![PluginOp::Keep(1), PluginOp::Keep(0)],
            |_| vec![PluginOp::Keep(0), PluginOp::Delete(1)],
            |_| {
                vec![
                    PluginOp::Keep(0),
                    PluginOp::Insert(wrapper(&cash_only())),
                    PluginOp::Keep(1),
                ]
            },
            |d| vec![PluginOp::Keep(0), PluginOp::Modify(1, wrapper(&d[1].value))],
        ];
        for ops in changing {
            assert!(changed(ops));
        }
    }

    /// The two sites in `apply_plugin_ops` that discard a plugin's output
    /// mark the error as a plugin failure: an op set that does not cover the
    /// input, and an entry that is not valid.
    #[test]
    fn test_apply_plugin_ops_discarded_output_is_a_plugin_failure() {
        let run = |ops: Vec<PluginOp>| {
            let mut directives: Vec<Spanned<Directive>> = vec![
                Spanned::synthesized(cash_only()),
                Spanned::synthesized(cash_only()),
            ];
            let mut errors = Vec::new();
            apply_plugin_ops(&mut directives, ops, &mut errors, &SourceMap::new(), false).unwrap();
            errors
        };
        // Index 1 is neither kept, modified nor deleted.
        let errors = run(vec![PluginOp::Keep(0)]);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].is_plugin_failure(), "{errors:?}");
        let mut bad = wrapper(&cash_only());
        bad.date = "not-a-date".to_string();
        let errors = run(vec![
            PluginOp::Keep(0),
            PluginOp::Keep(1),
            PluginOp::Insert(bad),
        ]);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].is_plugin_failure(), "{errors:?}");
    }

    /// A native plugin's error marked `failed` is a plugin failure; an
    /// unmarked one is a finding.
    #[test]
    fn test_record_plugin_errors_maps_failed_to_a_plugin_failure() {
        let mut errors = Vec::new();
        super::record_plugin_errors(
            &mut errors,
            &[
                rustledger_plugin::PluginError::error("cannot use the config").mark_failed(),
                rustledger_plugin::PluginError::error("a finding"),
            ],
            &SourceMap::new(),
            None,
        );
        assert!(errors[0].is_plugin_failure(), "{errors:?}");
        assert!(!errors[1].is_plugin_failure(), "{errors:?}");
    }
}

// The `is_python_module_name` classifier moved with dispatch into
// `rustledger-plugin`; its tests live there now. `module_ref_message` (the host's
// E8004 wording) stays here, so its tests do too.
#[cfg(all(test, feature = "plugins"))]
mod module_ref_message_tests {
    use super::module_ref_message;

    #[test]
    fn message_uses_resolved_path_when_known() {
        let msg = module_ref_message("pkg.mod", Some("/abs/pkg/mod.py"));
        assert!(msg.contains("is not supported by module name"));
        assert!(msg.contains("plugin \"/abs/pkg/mod.py\""));
    }

    #[test]
    fn message_falls_back_to_guidance_when_unresolved() {
        let msg = module_ref_message("pkg.mod", None);
        assert!(msg.contains("reference the file directly"));
        assert!(msg.contains("self-contained"));
    }
}

#[cfg(test)]
mod canonical_sort_key_tests {
    use super::canonical_sort_key;
    use rustledger_core::{Directive, Open, SYNTHESIZED_FILE_ID, Span, Spanned};

    fn open_at(account: &str, file_id: u16, start: usize) -> Spanned<Directive> {
        let date = rustledger_core::naive_date(2024, 1, 1).unwrap();
        Spanned::new(
            Directive::Open(Open::new(date, account)),
            Span::new(start, start),
        )
        .with_file_id(file_id as usize)
    }

    /// #2553: an entry with no source location sorts FIRST among same
    /// `(date, priority)` entries, as beancount's lineno-0 synthesized
    /// entries do, while entries with a real location keep file order
    /// `(file_id, span.start)`: file 0 before file 1 whatever the offsets.
    #[test]
    fn synthesized_first_then_file_order() {
        let mut v = [
            open_at("Assets:F1Early", 1, 0),
            open_at("Assets:F0Late", 0, 50),
            open_at("Assets:Synth", SYNTHESIZED_FILE_ID, 0),
            open_at("Assets:F0Early", 0, 10),
        ];
        v.sort_by_key(canonical_sort_key);
        let order: Vec<String> = v
            .iter()
            .map(|d| match &d.value {
                Directive::Open(o) => o.account.to_string(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            order,
            [
                "Assets:Synth",
                "Assets:F0Early",
                "Assets:F0Late",
                "Assets:F1Early"
            ]
        );
    }
}

#[cfg(all(test, feature = "validation"))]
mod source_lines_tests {
    use super::{SourceMap, source_lines, source_lines_of_text, source_lines_overlaid};
    use rustledger_booking::SourcePosition;
    use std::path::{Path, PathBuf};

    /// A file's directives are at their lines, ranked by file id after the
    /// plugins' (#2901); a placeholder a plugin adds AFTER the lookup was
    /// taken is at the line it was given; a synthesized directive at 0.
    #[test]
    fn test_source_lines_positions_files_and_later_placeholders() {
        let mut map = SourceMap::new();
        map.add_file(PathBuf::from("a.beancount"), "x\ny\nz\n".into());
        map.add_file(PathBuf::from("b.beancount"), "p\nq\n".into());
        let lines = source_lines(&map);
        let placeholder = map.placeholder_file_id(Path::new("<auto_accounts>"), 7);
        assert_eq!(lines.position(0, 4), SourcePosition::new(3, 1));
        assert_eq!(lines.position(1, 2), SourcePosition::new(2, 2));
        assert_eq!(lines.position(placeholder, 0), SourcePosition::new(7, 0));
        assert_eq!(
            lines.position(rustledger_parser::SYNTHESIZED_FILE_ID, 0),
            SourcePosition::new(0, 0)
        );
    }

    /// A map whose text was dropped still answers lines, from the table the
    /// drop kept; an overlaid buffer's lines come from its own text.
    #[test]
    fn test_source_lines_after_drop_text_and_from_a_buffer() {
        let mut map = SourceMap::new();
        map.add_file(PathBuf::from("a.beancount"), "x\ny\nz\n".into());
        map.drop_text();
        assert_eq!(source_lines(&map).position(0, 4), SourcePosition::new(3, 1));
        let overlaid = source_lines_overlaid(&map, [(0, "\n\n\n\nx\n")]);
        assert_eq!(overlaid.position(0, 4), SourcePosition::new(5, 1));
    }

    /// The text the validator's error-recovery check reads (#2954): a file's
    /// from the map, an overlaid buffer's from the buffer as it is now, and a
    /// lone buffer's as file 0. None once the map's text was dropped, for a
    /// range outside the text, or for a file that is not there.
    #[test]
    fn test_source_lines_text_from_the_map_a_buffer_and_a_lone_text() {
        let mut map = SourceMap::new();
        map.add_file(PathBuf::from("a.beancount"), "x\ny\nz\n".into());
        map.add_file(PathBuf::from("b.beancount"), "p\nq\n".into());
        let lines = source_lines(&map);
        assert_eq!(lines.text(0, 2..3).as_deref(), Some("y"));
        assert_eq!(lines.text(1, 0..4).as_deref(), Some("p\nq\n"));
        assert_eq!(lines.text(1, 3..9), None);
        assert_eq!(lines.text(2, 0..1), None);
        let overlaid = source_lines_overlaid(&map, [(1, "edited\n")]);
        assert_eq!(overlaid.text(1, 0..6).as_deref(), Some("edited"));
        assert_eq!(overlaid.text(0, 0..1).as_deref(), Some("x"));
        let lone = source_lines_of_text("a\nb\n");
        assert_eq!(lone.text(0, 2..3).as_deref(), Some("b"));
        assert_eq!(lone.position(0, 2), SourcePosition::new(2, 1));
        map.drop_text();
        assert_eq!(source_lines(&map).text(0, 0..1), None);
    }
}

#[cfg(all(test, feature = "plugins"))]
mod plugin_location_tests {
    use super::build_wrappers;
    use crate::SourceMap;
    use rustledger_core::{Directive, Open, Span, Spanned};
    use std::path::PathBuf;

    /// #3494: a plugin sees a directive's `filename` as the path its file was
    /// opened by (`SourceFile::display_path`), as beancount's plugins see it,
    /// not the symlink's target the file's identity resolves to.
    #[test]
    fn test_build_wrappers_names_the_opened_path() {
        let mut map = SourceMap::new();
        let id = map.add_opened_file(
            PathBuf::from("/real/main.beancount"),
            PathBuf::from("/l/link.beancount"),
            "\n2024-01-01 open Assets:A\n".into(),
        );
        let date = rustledger_core::naive_date(2024, 1, 1).unwrap();
        let open = Spanned::new(
            Directive::Open(Open::new(date, "Assets:A")),
            Span::new(1, 1),
        )
        .with_file_id(id);
        let wrappers = build_wrappers(&[open], &map);
        assert_eq!(wrappers[0].filename.as_deref(), Some("/l/link.beancount"));
        assert_eq!(wrappers[0].lineno, Some(2));
    }
}
