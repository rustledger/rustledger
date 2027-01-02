//! Beancount validation rules.
//!
//! This crate implements validation checks for beancount ledgers:
//!
//! - Account lifecycle (opened before use, not used after close)
//! - Balance assertions
//! - Transaction balancing
//! - Currency constraints
//! - Booking validation (lot matching, sufficient units)
//!
//! # Error Codes
//!
//! All error codes follow the spec in `spec/core/validation.md`:
//!
//! | Code | Description |
//! |------|-------------|
//! | E1001 | Account not opened |
//! | E1002 | Account already open |
//! | E1003 | Account already closed |
//! | E1004 | Account close with non-zero balance |
//! | E1005 | Invalid account name |
//! | E2001 | Balance assertion failed |
//! | E2002 | Balance exceeds explicit tolerance |
//! | E2003 | Pad without subsequent balance |
//! | E2004 | Retired in 0.25.0 (was: multiple pads for one balance) |
//! | E2005 | Pad of a currency held at cost |
//! | E2006 | Duplicate balance assertion with different amounts |
//! | E3001 | Transaction does not balance |
//! | E3002 | Multiple missing amounts in transaction |
//! | E3003 | Transaction has no postings |
//! | E3004 | Transaction has single posting (warning) |
//! | E4001 | No matching lot for reduction |
//! | E4002 | Insufficient units in lot |
//! | E4003 | Ambiguous lot match |
//! | E4004 | Arithmetic exceeded the representable decimal range |
//! | E4005 | Negative cost amount |
//! | E4006 | Zero units held at a cost |
//! | E5001 | Currency not declared |
//! | E5002 | Currency not allowed in account |
//! | E5003 | Invalid `precision` metadata on commodity directive (warning) |
//! | E5004 | Duplicate commodity directive |
//! | E7001 | Unknown option |
//! | E7002 | Invalid option value |
//! | E7003 | Duplicate option |
//! | E8001 | Document file not found |
//! | E10002 | Entry dated in the future (warning) |
//! | E11001 | Malformed `custom "budget"` directive (warning) |

#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod error;
mod validators;

#[cfg(test)]
mod booking_record_tests;
#[cfg(test)]
mod booking_reuse_tests;

pub use error::{ErrorCode, Severity, ValidationError, is_advisory_only_code};

/// Which phase of two-phase validation to run.
///
/// The loader pipeline splits validation around booking and the regular
/// plugin pass.
///
/// [`Phase::Early`] runs AFTER the synthesizer plugin (`document_discovery`)
/// but BEFORE booking, on a stream that also holds the `open`s
/// `auto_accounts` will insert after booking (the loader's
/// `early_validation_view`), and holds only what must see
/// the pre-booking stream: transaction structure (posting count, multiple
/// elided amounts, negative costs), future-date warnings, and a provisional
/// judgment of each transaction's posting accounts. Those posting errors
/// are HELD, not reported: booking drops zero-value interpolations and the
/// loader sets aside transactions booking refuses, so early is the only
/// phase that sees those postings (the elided-zero-to-unopened-account case
/// Python misses, #877).
///
/// [`Phase::Late`] runs AFTER booking AND after the regular plugin pass, on
/// what the plugins produced — beancount's order (plugins, then
/// validation). Everything that depends on account names or on directives
/// a plugin may insert runs here: `open` (E1005, duplicate E1002), `close`,
/// `commodity`, `pad`, `balance` (presence, currency constraint, the
/// assertion itself), `note`, `document`, `custom "budget"`, and every
/// posting's presence, open/close dates and currency constraint, then the
/// balance residual and inventory updates. A `rename_accounts` or
/// `close_tree` plugin is therefore validated under the names and closes it
/// produced (#2648), and a plugin-inserted `balance` gets the open's
/// currency check a written one gets (#2651). Late drops the held error of
/// every posting it judges itself; [`ValidationSession::finalize`] reports
/// the ones of transactions booking refused, which it never saw, and drops
/// the ones of transactions a plugin deleted or replaced (#2686).
///
/// The pipeline is therefore:
///     sort → synth-plugins → Early → book → regular-plugins → Late → finalize
///
/// Standalone callers (LSP, tests, FFI) that don't run booking between
/// phases typically chain `Early` → `Late` → [`ValidationSession::finalize`]
/// through a single session — there is no shortcut entry point anymore.
///
/// See the "Python Compatibility Policy" section in `AGENTS.md` for the
/// rationale on why we deliberately catch elided-zero-to-unopened-account
/// references that Python beancount silently accepts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// Pre-booking checks: transaction structure, future-date warnings,
    /// and the held (provisional) posting-account judgments.
    Early,
    /// Post-booking, post-plugin checks: every account-name-dependent
    /// directive check, posting presence / lifecycle / currency
    /// constraints, transaction balance, balance assertions, inventory
    /// updates with lot matching / capital gains.
    Late,
}

use validators::{
    validate_balance_account, validate_balance_duplicate, validate_balance_late, validate_close,
    validate_close_late, validate_document, validate_note, validate_open, validate_pad,
    validate_transaction_early, validate_transaction_late,
};

use rayon::prelude::*;
use rustledger_core::NaiveDate;

/// Threshold for using parallel sort. For small collections, sequential sort
/// is faster due to reduced threading overhead.
const PARALLEL_SORT_THRESHOLD: usize = 5000;

/// Threshold for fanning the per-Document `Path::exists()` pre-pass
/// out via rayon. Below this, the dispatch overhead outweighs the
/// per-syscall savings.
const PARALLEL_DOC_EXISTS_THRESHOLD: usize = 64;
use rust_decimal::Decimal;
use rustc_hash::{FxHashMap, FxHashSet};
use rustledger_core::fast_paths::{self, FastPath};
use rustledger_core::{Account, BookingMethod, Commodity, Currency, Directive, Inventory};
use rustledger_parser::{SYNTHESIZED_FILE_ID, Spanned};
use std::collections::BTreeSet;

/// Account state for tracking lifecycle.
#[derive(Debug, Clone)]
struct AccountState {
    /// Date opened.
    opened: NaiveDate,
    /// Date closed (if closed).
    closed: Option<NaiveDate>,
    /// Allowed currencies (empty = any).
    currencies: FxHashSet<rustledger_core::Currency>,
    /// Booking method for this account (from `open` directive).
    /// Used by `update_inventories()` for lot matching during validation.
    booking: BookingMethod,
}

/// Validation options.
#[non_exhaustive]
#[derive(Debug, Clone)]
pub struct ValidationOptions {
    /// Whether to require commodity declarations.
    pub require_commodities: bool,
    /// Whether to check if document files exist.
    pub check_documents: bool,
    /// Whether to warn about future-dated entries.
    pub warn_future_dates: bool,
    /// Base directory for resolving relative document paths. When set, it
    /// overrides [`Self::document_source_dirs`] for every directive; meant for
    /// callers validating a single buffer whose directives all come from one
    /// file in this directory.
    pub document_base: Option<std::path::PathBuf>,
    /// Directory of each source file, indexed by `file_id` (the `u16` carried
    /// by `Spanned<Directive>`). A relative `document` path is resolved against
    /// its own directive's source-file directory — matching Beancount, which
    /// normalizes the path at parse time, and `include`, which resolves
    /// relative to the including file.
    ///
    /// There is no working-directory fallback: a relative path whose
    /// directive has no known file (no entry here and no
    /// [`Self::document_base`]) cannot be resolved, and is reported missing
    /// (E8001) rather than looked up wherever the process happens to run.
    ///
    /// `option "documents"` plays NO part in this. Beancount uses those
    /// roots only to discover documents, never to resolve a `document`
    /// directive's path, so a relative path that exists only under a
    /// documents root is "File does not exist" in `bean-check` as well. A
    /// former `document_dirs` search path did consult them, which reported a
    /// path that resolved next to its file as missing whenever the option
    /// was set (#2650).
    pub document_source_dirs: Vec<std::path::PathBuf>,
    /// The resolved `option "documents"` roots. Used ONLY to suggest a fix:
    /// when a relative `document` path is missing next to its file but
    /// exists under one of these roots, E8001 carries a hint naming the path
    /// to write instead (#2650). Never consulted to resolve a path.
    pub document_roots: Vec<std::path::PathBuf>,
    /// Whether the `document` paths were already resolved next to their
    /// files, as the loader resolves them (`rustledger_loader::resolve_document_path`,
    /// #3482). A resolved path is not joined onto its file's directory again:
    /// on an in-memory filesystem the resolved path is relative to the file
    /// map's root, as the files' directories are, and a second join would
    /// name a file under the directive's own directory. (On disk a resolved
    /// path is absolute, and a relative one, which the loader could not
    /// spell or a plugin wrote, is still joined.) The directories still serve
    /// E8001's hint, which reads a resolved path back relative to them.
    ///
    /// Off (the default) for a caller handing the validator directives as
    /// parsed, whose relative paths it resolves itself.
    pub document_paths_resolved: bool,
    /// Asks whether the file at a resolved `document` path exists: the
    /// filesystem the ledger was loaded from, which is not always the
    /// process's. `None` asks the process's own filesystem
    /// ([`std::path::Path::exists`]), right for a caller on a real disk.
    ///
    /// The loader sets it to its `FileSystem`'s `exists`, so a file map, or
    /// the host callbacks of `validateWithHost`, is asked, not the disk
    /// (#3621): on `wasm32-unknown-unknown`, `Path::exists` is always false,
    /// and every existing document was reported missing (E8001). A surface
    /// with no filesystem at all (a WASM source string) does not look for
    /// documents ([`Self::check_documents`] off) rather than answer for one.
    pub document_exists: Option<DocumentExists>,
    /// Valid account type prefixes (from options like `name_assets`, `name_liabilities`, etc.).
    /// Defaults to `["Assets", "Liabilities", "Equity", "Income", "Expenses"]`.
    pub account_types: Vec<String>,
    /// Whether to infer tolerance from cost (matches Python beancount's `infer_tolerance_from_cost`).
    /// When true, tolerance for cost-based postings is calculated as: `units_quantum * cost_per_unit`.
    pub infer_tolerance_from_cost: bool,
    /// Tolerance multiplier (matches Python beancount's `inferred_tolerance_multiplier`).
    /// Default is 0.5.
    pub tolerance_multiplier: Decimal,
    /// Per-currency default tolerances (matches Python beancount's `inferred_tolerance_default`).
    /// e.g., `{"GBP": 0.004}` means GBP transactions tolerate up to 0.004 residual.
    pub inferred_tolerance_default: FxHashMap<String, Decimal>,
    /// Default booking method for accounts without an explicit method on
    /// their `open` directive. Sourced from the file-level
    /// `option "booking_method"` (or the API-level `LoadOptions`
    /// default). Mirrors the resolved `effective_method` the booking
    /// engine sees — without this, the validator's per-account
    /// lot-matching pass falls back to `BookingMethod::default()`
    /// (i.e., STRICT) regardless of the file's stated method,
    /// re-raising the very `NoMatchingLot`/`AmbiguousMatch` errors
    /// the booker just decided to skip under `NONE` (issue #1182).
    pub default_booking_method: BookingMethod,
    /// The experimental `use_total_cost_lot_matching` option (beancount#1055).
    /// The validator does not read it: it is carried, as
    /// [`Self::default_booking_method`] is, for a caller that books from these
    /// options (the LSP), so it books a total-only reduction as `rledger
    /// check` does. See
    /// `rustledger_booking::BookingEngine::with_total_cost_lot_matching`.
    pub total_cost_lot_matching: bool,
    /// Where a located directive comes in beancount's entry order, from its
    /// file id and byte offset: its line (`(date, type, lineno)`) and its
    /// file's place in the load, which breaks a tie on the line. The order
    /// decides the order a pad group meets its accounts, and so the order of
    /// tied positions in an "Attempt to pad an entry with cost" (#2901).
    ///
    /// Without it, a source directive's byte offset stands in for its line
    /// (it orders one file's directives as their lines do), and a plugin's
    /// directive is line 0: the line a plugin gave it is kept in the source
    /// map, which this crate does not see.
    pub source_lines: Option<SourceLines>,
    /// How many times the load runs each of the checks beancount implements
    /// as plugins: `beancount.ops.pad`, `beancount.ops.balance` and
    /// `beancount.ops.documents` (default: once each, beancount's default
    /// `plugin_processing_mode`).
    ///
    /// With `option "plugin_processing_mode" "raw"` beancount runs only the
    /// plugins the file declares, so none of them runs unless declared, and
    /// a built-in the default mode runs anyway runs again when declared
    /// (#3239); `rustledger_core::BuiltinPlugins::for_mode` counts the runs.
    /// Each count does here what that many runs do in bean-check 3.2.3:
    ///
    /// - no `pad` run: a `pad` inserts no padding, and is not reported
    ///   unused (E2003) or padding a currency held at cost (E2005). Each
    ///   run after the first reports every `pad` unused once more.
    /// - each `balance` run compares every balance with its account
    ///   (E2001, E2002), unpadded when it runs before the first `pad` run;
    ///   none compares nothing.
    /// - each `documents` run reports a missing `document` file (E8001);
    ///   none looks for none, whatever [`Self::check_documents`] says.
    ///
    /// Everything beancount's validation checks still runs: the accounts a
    /// `pad`, `balance` or `document` names, a balance's currency against
    /// its account's, and duplicate balance assertions (E2006).
    pub builtin_plugins: rustledger_core::BuiltinPlugins,
}

/// Answers whether a file exists at a resolved `document` path; see
/// [`ValidationOptions::document_exists`].
#[derive(Clone)]
pub struct DocumentExists(std::sync::Arc<dyn Fn(&std::path::Path) -> bool + Send + Sync>);

impl DocumentExists {
    /// Look documents up with `exists`, typically a loader filesystem's
    /// `exists`.
    pub fn new(exists: impl Fn(&std::path::Path) -> bool + Send + Sync + 'static) -> Self {
        Self(std::sync::Arc::new(exists))
    }

    /// Whether a file exists at `path`.
    #[must_use]
    pub fn exists(&self, path: &std::path::Path) -> bool {
        (self.0)(path)
    }
}

impl std::fmt::Debug for DocumentExists {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("DocumentExists(..)")
    }
}

/// A located directive's place in beancount's entry order from its file id
/// and byte offset; see [`ValidationOptions::source_lines`].
///
/// It can also hand out the source text itself ([`Self::with_text`]), which
/// the balance check reads to tell a transaction kept under error recovery
/// (#2954), and where each file's parse errors start
/// ([`Self::with_parse_errors`]), so only a directive holding one is read.
#[derive(Clone)]
pub struct SourceLines {
    position_of:
        std::sync::Arc<dyn Fn(u16, usize) -> rustledger_booking::SourcePosition + Send + Sync>,
    text_of: Option<TextOf>,
    /// By file id, the sorted start offsets of the file's parse errors.
    parse_errors: Option<std::sync::Arc<Vec<Vec<usize>>>>,
}

/// Gives the text of bytes `range` of file `file_id`, if it is at hand.
type TextOf = std::sync::Arc<dyn Fn(u16, std::ops::Range<usize>) -> Option<String> + Send + Sync>;

impl SourceLines {
    /// Wrap `position_of`, which gives the position of byte `offset` of file
    /// `file_id`.
    pub fn new(
        position_of: impl Fn(u16, usize) -> rustledger_booking::SourcePosition + Send + Sync + 'static,
    ) -> Self {
        Self {
            position_of: std::sync::Arc::new(position_of),
            text_of: None,
            parse_errors: None,
        }
    }

    /// With where each file's parse errors start: `by_file[file_id]` holds
    /// the byte offsets of that file's, in any order. A file past the end of
    /// `by_file` has none.
    #[must_use]
    pub fn with_parse_errors(mut self, mut by_file: Vec<Vec<usize>>) -> Self {
        for starts in &mut by_file {
            starts.sort_unstable();
        }
        self.parse_errors = Some(std::sync::Arc::new(by_file));
        self
    }

    /// With `starts` (byte offsets, in any order) as where file `file_id`'s
    /// parse errors start, in place of what [`Self::with_parse_errors`] gave
    /// for it: an editor's buffer, parsed again since the ledger was loaded.
    /// Files are known to have none until one is given.
    #[must_use]
    pub fn with_file_parse_errors(mut self, file_id: u16, mut starts: Vec<usize>) -> Self {
        starts.sort_unstable();
        let by_file = std::sync::Arc::make_mut(self.parse_errors.get_or_insert_default());
        let i = usize::from(file_id);
        if by_file.len() <= i {
            by_file.resize_with(i + 1, Vec::new);
        }
        by_file[i] = starts;
        self
    }

    /// Whether a parse error of file `file_id` starts in `range`, or `None`
    /// when where its parse errors are was not given.
    #[must_use]
    pub fn parse_error_in(&self, file_id: u16, range: std::ops::Range<usize>) -> Option<bool> {
        let by_file = self.parse_errors.as_ref()?;
        let starts = by_file
            .get(usize::from(file_id))
            .map_or(&[][..], Vec::as_slice);
        let k = starts.partition_point(|&s| s < range.start);
        Some(starts.get(k).is_some_and(|&s| s < range.end))
    }

    /// With `text_of`, which gives the text of bytes `range` of file
    /// `file_id`, or `None` when that text is not at hand (it was dropped,
    /// or the range is not in it).
    #[must_use]
    pub fn with_text(
        mut self,
        text_of: impl Fn(u16, std::ops::Range<usize>) -> Option<String> + Send + Sync + 'static,
    ) -> Self {
        self.text_of = Some(std::sync::Arc::new(text_of));
        self
    }

    /// The position of byte `offset` of file `file_id`.
    #[must_use]
    pub fn position(&self, file_id: u16, offset: usize) -> rustledger_booking::SourcePosition {
        (self.position_of)(file_id, offset)
    }

    /// The text of bytes `range` of file `file_id`, when it was given
    /// ([`Self::with_text`]) and is at hand.
    #[must_use]
    pub fn text(&self, file_id: u16, range: std::ops::Range<usize>) -> Option<String> {
        self.text_of
            .as_ref()
            .and_then(|text_of| text_of(file_id, range))
    }
}

#[cfg(test)]
mod source_lines_tests {
    use super::SourceLines;

    fn lines() -> SourceLines {
        SourceLines::new(|_, offset| rustledger_booking::SourcePosition::in_parsed_file(offset, 0))
    }

    #[test]
    fn test_parse_error_in_is_unknown_until_given() {
        assert_eq!(lines().parse_error_in(0, 0..10), None);
    }

    #[test]
    fn test_parse_error_in_finds_a_start_in_the_range() {
        let lines = lines().with_parse_errors(vec![vec![30, 5], vec![]]);
        assert_eq!(lines.parse_error_in(0, 0..5), Some(false));
        assert_eq!(lines.parse_error_in(0, 0..6), Some(true));
        assert_eq!(lines.parse_error_in(0, 6..30), Some(false));
        assert_eq!(lines.parse_error_in(0, 30..31), Some(true));
        assert_eq!(lines.parse_error_in(1, 0..100), Some(false));
        // A file past the list has none.
        assert_eq!(lines.parse_error_in(7, 0..100), Some(false));
    }

    #[test]
    fn test_with_file_parse_errors_replaces_one_file() {
        let lines = lines()
            .with_parse_errors(vec![vec![5]])
            .with_file_parse_errors(0, vec![50])
            .with_file_parse_errors(2, vec![1]);
        assert_eq!(lines.parse_error_in(0, 0..10), Some(false));
        assert_eq!(lines.parse_error_in(0, 40..60), Some(true));
        assert_eq!(lines.parse_error_in(1, 0..100), Some(false));
        assert_eq!(lines.parse_error_in(2, 0..2), Some(true));
        // Given for one file alone, the others are known to have none.
        let alone = super::SourceLines::new(|_, o| {
            rustledger_booking::SourcePosition::in_parsed_file(o, 0)
        })
        .with_file_parse_errors(1, vec![3]);
        assert_eq!(alone.parse_error_in(0, 0..100), Some(false));
        assert_eq!(alone.parse_error_in(1, 0..4), Some(true));
    }
}

impl std::fmt::Debug for SourceLines {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SourceLines(..)")
    }
}

impl Default for ValidationOptions {
    fn default() -> Self {
        Self {
            require_commodities: false,
            check_documents: true, // Python beancount validates document files by default
            warn_future_dates: false,
            document_base: None,
            document_source_dirs: Vec::new(),
            document_roots: Vec::new(),
            document_paths_resolved: false,
            document_exists: None,
            account_types: vec![
                "Assets".to_string(),
                "Liabilities".to_string(),
                "Equity".to_string(),
                "Income".to_string(),
                "Expenses".to_string(),
            ],
            // Match Python beancount defaults
            infer_tolerance_from_cost: false,
            tolerance_multiplier: Decimal::new(5, 1), // 0.5
            inferred_tolerance_default: FxHashMap::default(),
            default_booking_method: BookingMethod::default(),
            total_cost_lot_matching: false,
            source_lines: None,
            builtin_plugins: rustledger_core::BuiltinPlugins::DEFAULT,
        }
    }
}

impl ValidationOptions {
    /// Set account types.
    #[must_use]
    pub fn with_account_types(mut self, types: Vec<String>) -> Self {
        self.account_types = types;
        self
    }

    /// Set whether to require commodity declarations.
    #[must_use]
    pub const fn with_require_commodities(mut self, require: bool) -> Self {
        self.require_commodities = require;
        self
    }

    /// Set whether to check if document files exist.
    #[must_use]
    pub const fn with_check_documents(mut self, check: bool) -> Self {
        self.check_documents = check;
        self
    }

    /// Set how many times the checks of beancount's built-in plugins run;
    /// see [`Self::builtin_plugins`].
    #[must_use]
    pub const fn with_builtin_plugins(mut self, runs: rustledger_core::BuiltinPlugins) -> Self {
        self.builtin_plugins = runs;
        self
    }

    /// Whether a `document`'s file is looked for: [`Self::check_documents`],
    /// and only when the built-in `documents` plugin runs
    /// ([`Self::builtin_plugins`]).
    #[must_use]
    pub const fn looks_for_documents(&self) -> bool {
        self.check_documents && self.builtin_plugins.handles_documents()
    }

    /// Set whether to warn about future-dated entries.
    #[must_use]
    pub const fn with_warn_future_dates(mut self, warn: bool) -> Self {
        self.warn_future_dates = warn;
        self
    }

    /// Set the base directory every relative `document` path resolves against
    /// (see [`ValidationOptions::document_base`]).
    #[must_use]
    pub fn with_document_base(mut self, base: impl Into<std::path::PathBuf>) -> Self {
        self.document_base = Some(base.into());
        self
    }

    /// Set the resolved `option "documents"` roots, used only for E8001's
    /// hint (see [`ValidationOptions::document_roots`]).
    #[must_use]
    pub fn with_document_roots(mut self, roots: Vec<std::path::PathBuf>) -> Self {
        self.document_roots = roots;
        self
    }

    /// Set per-`file_id` source-file directories, used to resolve relative
    /// `document` paths against their own directive's file (see the field doc
    /// on [`ValidationOptions::document_source_dirs`]).
    #[must_use]
    pub fn with_document_source_dirs(mut self, dirs: Vec<std::path::PathBuf>) -> Self {
        self.document_source_dirs = dirs;
        self
    }

    /// Say whether every `document` path was already resolved next to its
    /// file (see [`ValidationOptions::document_paths_resolved`]).
    #[must_use]
    pub const fn with_document_paths_resolved(mut self, resolved: bool) -> Self {
        self.document_paths_resolved = resolved;
        self
    }

    /// Set how a resolved `document` path is looked up (see
    /// [`ValidationOptions::document_exists`]).
    #[must_use]
    pub fn with_document_exists(mut self, exists: DocumentExists) -> Self {
        self.document_exists = Some(exists);
        self
    }

    /// Whether the file at a resolved `document` path exists, asked of
    /// [`Self::document_exists`] when set, else of the process's filesystem.
    #[must_use]
    pub fn document_file_exists_at(&self, path: &std::path::Path) -> bool {
        self.document_exists
            .as_ref()
            .map_or_else(|| path.exists(), |exists| exists.exists(path))
    }

    /// Set whether to infer tolerance from cost.
    #[must_use]
    pub const fn with_infer_tolerance_from_cost(mut self, infer: bool) -> Self {
        self.infer_tolerance_from_cost = infer;
        self
    }

    /// Set tolerance multiplier.
    #[must_use]
    pub const fn with_tolerance_multiplier(mut self, multiplier: Decimal) -> Self {
        self.tolerance_multiplier = multiplier;
        self
    }

    /// Set per-currency default tolerances.
    #[must_use]
    pub fn with_inferred_tolerance_default(mut self, defaults: FxHashMap<String, Decimal>) -> Self {
        self.inferred_tolerance_default = defaults;
        self
    }

    /// Set the default booking method (file-level
    /// `option "booking_method"`). Accounts without an explicit method
    /// on their `open` directive inherit this rather than falling
    /// through to `BookingMethod::default()`.
    #[must_use]
    pub const fn with_default_booking_method(mut self, method: BookingMethod) -> Self {
        self.default_booking_method = method;
        self
    }

    /// Set [`Self::total_cost_lot_matching`] (the experimental
    /// `use_total_cost_lot_matching` option).
    #[must_use]
    pub const fn with_total_cost_lot_matching(mut self, on: bool) -> Self {
        self.total_cost_lot_matching = on;
        self
    }

    /// Set [`Self::source_lines`].
    #[must_use]
    pub fn with_source_lines(mut self, source_lines: SourceLines) -> Self {
        self.source_lines = Some(source_lines);
        self
    }
}

/// The padding the late walk applies: `rustledger_booking::plan_pads` over
/// the late stream, by the index of the `pad` each entry belongs to.
///
/// The validator does not decide padding itself. It once did, a second copy
/// of `process_pads`' rule over its own inventories, and the two drifted
/// (#2896). Now both read one plan: `process_pads` writes it out as the
/// padding transactions the loader's balance view, BQL and the reports
/// read, and the walk adds it to the validator's booked inventories at each
/// `pad`, where beancount inserts its padding entry. The `pad_parity_test`
/// drift guard compares the two end to end; what can still differ is only
/// the inventories each one sums.
#[derive(Debug, Default)]
pub(crate) struct PadState {
    /// The padding entries of each `pad`, by its index in the late stream.
    padding: FxHashMap<usize, Vec<rustledger_booking::PlannedPadding>>,
    /// The `pad`s that insert no padding, by index.
    unused: FxHashSet<usize>,
    /// Beancount's "pad an entry with cost" for each `balance` the plan
    /// padded a currency held at cost for, with the padded account, by the
    /// balance's index in the late stream. The plan derives it from each pad
    /// group's own inventory (`rustledger_booking::PaddedAtCost`); the walk
    /// only reports it, at the balance.
    at_cost: FxHashMap<usize, Vec<(Account, rustledger_booking::PaddedAtCost)>>,
    /// Pad amounts that could not be computed or applied, by the index of
    /// the `balance` they were for.
    failed: FxHashMap<usize, rustledger_booking::PadError>,
    /// The unused `pad`s the walk has reached, for `check_unused_pads`.
    pub(crate) unused_found: Vec<UnusedPadFound>,
    /// The padding the walk has applied so far, per account and currency,
    /// kept only when a `balance` run compares unpadded
    /// (`BuiltinPlugins::unpadded_balance_runs`), which takes it back out.
    pub(crate) applied: FxHashMap<(Account, Currency), Decimal>,
}

/// An unused `pad` the late walk reached (E2003).
#[derive(Debug)]
pub(crate) struct UnusedPadFound {
    pub(crate) date: NaiveDate,
    pub(crate) target: Account,
    pub(crate) source: Account,
    /// Source span + file id of the `pad` directive, when validating
    /// `Spanned` directives. Carried so `check_unused_pads` can anchor the
    /// deferred E2003 to the pad's own line instead of `<unknown>`.
    pub(crate) location: Option<(rustledger_parser::Span, u16)>,
}

impl PadState {
    /// Load `plan`. Its running-balance errors are dropped: the walk reports
    /// those from the validator's own inventories.
    fn load(&mut self, plan: rustledger_booking::PadPlan) {
        self.padding.clear();
        self.at_cost.clear();
        for mut padding in plan.paddings {
            // Moved, not copied: the padding entry keeps no use for it.
            if let Some(at_cost) = padding.at_cost.take() {
                self.at_cost
                    .entry(padding.origin.balance)
                    .or_default()
                    .push((padding.target.clone(), at_cost));
            }
            self.padding
                .entry(padding.origin.pad)
                .or_default()
                .push(padding);
        }
        self.unused = plan.unused.iter().map(|u| u.pad).collect();
        self.failed = plan.failed.into_iter().collect();
    }

    /// The pad amount that could not be computed or applied for the
    /// `balance` at `index` (#1863), if any.
    pub(crate) fn failure_of(&self, index: usize) -> Option<&rustledger_booking::PadError> {
        self.failed.get(&index)
    }

    /// The "pad an entry with cost" of the padding inserted for the
    /// `balance` at `index`, one per pad group that padded a currency it
    /// held at cost.
    pub(crate) fn at_cost_of(
        &self,
        index: usize,
    ) -> &[(Account, rustledger_booking::PaddedAtCost)] {
        self.at_cost.get(&index).map_or(&[], Vec::as_slice)
    }

    /// The padding entries of the `pad` at `index`.
    pub(crate) fn padding_of(&self, index: usize) -> &[rustledger_booking::PlannedPadding] {
        self.padding.get(&index).map_or(&[], Vec::as_slice)
    }

    /// Whether the `pad` at `index` inserts no padding.
    pub(crate) fn is_unused(&self, index: usize) -> bool {
        self.unused.contains(&index)
    }
}

/// One posting account error held by the early phase until late decides
/// whether it still applies (see [`LedgerState::pending_posting_errors`]).
#[derive(Debug, Clone)]
pub(crate) struct PendingPostingError {
    /// The posting's own source identity `(file_id, span)`.
    pub(crate) posting: (u16, rustledger_core::Span),
    /// The posting's account as early saw it.
    pub(crate) account: Account,
    /// Whether the posting's amount was incomplete before booking (no units,
    /// or a currency with no number). Only such a posting can vanish from a
    /// transaction booking kept (interpolated to zero and dropped), so only
    /// its error can outlive late's check of that transaction.
    pub(crate) elided: bool,
    /// The error, already anchored to the transaction's location.
    pub(crate) error: ValidationError,
}

/// The computed result of a `balance` assertion, recorded during Late
/// validation (#1663).
///
/// `diff` is `computed − asserted` in the asserted currency — zero means the
/// assertion matched exactly. Exposed via [`ValidationSession::balance_actuals`]
/// so the FFI `load` surface (and any consumer) can render per-assertion
/// pass/fail without re-deriving the balance from scratch.
#[derive(Debug, Clone)]
pub struct BalanceActual {
    /// The source identity `(file_id, span)` of the asserted directive, when
    /// validation received spanned input. It is the same location used to
    /// anchor the check diagnostic.
    pub source: Option<(u16, rustledger_core::Span)>,
    /// The `balance` directive's date.
    pub date: NaiveDate,
    /// The asserted account.
    pub account: Account,
    /// The asserted currency.
    pub currency: rustledger_core::Currency,
    /// The asserted number, i.e. the `balance` directive's own amount.
    ///
    /// Recorded so a consumer can tell two assertions apart. `(date, account,
    /// currency)` is NOT unique -- a ledger may assert the same account and
    /// currency twice on one date, with different amounts and therefore
    /// different differences (#2180).
    pub asserted: rustledger_core::Decimal,
    /// `computed − asserted` in `currency` (zero = exact match).
    pub diff: rustledger_core::Decimal,
    /// Whether `diff` was outside the assertion's tolerance, i.e. whether
    /// this assertion FAILED.
    ///
    /// Not derivable from `diff`: a small non-zero difference is a pass when
    /// it falls within the tolerance, explicit or inferred. Recorded from the
    /// same comparison that raises the error, so a consumer never re-derives
    /// the tolerance rule (#2180). `#balances.discrepancy` reports `diff`
    /// only where this is true, matching beancount's `diff_amount`, which its
    /// checker sets only on a failing entry.
    pub exceeds_tolerance: bool,
}

/// Ledger state for validation.
#[derive(Debug, Default)]
pub struct LedgerState {
    /// Account states.
    accounts: FxHashMap<rustledger_core::Account, AccountState>,
    /// Account inventories.
    inventories: FxHashMap<rustledger_core::Account, Inventory>,
    /// Lexically-sorted view of the `inventories` keys — the sub-account prefix
    /// index. Kept in lockstep with `inventories` (both gain a key in
    /// `validate_open`, or through [`account_inventory`] when a posting or
    /// padding reaches an account with no `open`; keys are never removed). Lets
    /// [`sum_account_subtree`] answer a balance assertion with a range query over
    /// just the target's subtree, instead of an O(all-accounts) scan per
    /// assertion (`Account`'s `Ord`/`Borrow<str>` are lexical).
    inventory_accounts: BTreeSet<Account>,
    /// Declared commodities. A `commodity` whose currency is already here is
    /// a duplicate (E5004).
    commodities: FxHashSet<rustledger_core::Currency>,
    /// The first `balance` assertion's number for each `(account, currency,
    /// date)`, as the late walk reached them. A later assertion on the same
    /// key with a different number is a duplicate (E2006).
    balance_assertions: FxHashMap<(Account, Currency, NaiveDate), Decimal>,
    /// The padding the late walk applies, and the unused pads it reached.
    pads: PadState,
    /// Validation options.
    options: ValidationOptions,
    /// `(account, close_date)` pairs whose late-phase Close check has
    /// already fired. Guards against duplicate same-day Close
    /// directives running the non-empty-balance check twice (the early
    /// phase only rejects the duplicate with `AccountClosed`; without
    /// this set, `validate_close_late`'s `closed == Some(close.date)`
    /// guard would let both through).
    ///
    /// Keyed by `(account, date)` rather than account alone so that if
    /// reopen-after-close is ever supported, a legitimate later close on
    /// the same account still runs the inventory check.
    pub(crate) late_close_processed: FxHashSet<(rustledger_core::Account, NaiveDate)>,
    /// The PROVISIONAL account table the early phase builds from the
    /// pre-booking, pre-regular-plugin stream: `account -> (open date, close
    /// date)` (the first of each in booking order, as `validate_open` /
    /// `validate_close` keep), with no diagnostics of its own.
    ///
    /// It exists only to judge the postings of transactions the late phase
    /// may never see (see [`Self::pending_posting_errors`]). The authoritative
    /// table is `accounts`, which the late phase builds from the stream the
    /// regular plugins produced — beancount validates what its plugins
    /// produce, so an `open`, `close`, `pad` or `balance` renamed or inserted
    /// by a plugin is judged under its final name (#2648, #2651).
    pub(crate) early_accounts: FxHashMap<Account, (NaiveDate, Option<NaiveDate>)>,
    /// Account errors (E1001 / E1003 / E1005) the early phase found on a
    /// transaction's postings, keyed by the transaction's source identity
    /// `(file_id, span)`, HELD rather than reported.
    ///
    /// The late phase is the authority on every posting it sees: it checks
    /// presence and the open/close dates against the post-plugin `accounts`,
    /// so a posting a regular plugin renamed (`rename_accounts`) or whose
    /// account a plugin closed (`close_tree`) is judged by what the plugin
    /// produced. When late reaches a transaction it removes that
    /// transaction's entry and drops it — except for an ELIDED posting that
    /// booking removed (a zero-value interpolation: the Python
    /// #877-equivalent case rustledger deliberately catches), which late
    /// cannot see, so its held error is reported then.
    ///
    /// Whatever is still here at [`ValidationSession::finalize`] belongs to a
    /// transaction late never saw. That is either one booking refused (the
    /// loader and the LSP set those aside before late), or one a regular
    /// plugin deleted or replaced with copies at another location
    /// (`forecast`'s templates, a Python filter plugin). `finalize` reports
    /// the first kind only, the ones listed in [`Self::refused_by_booking`]:
    /// those transactions never went through the regular plugins, so the
    /// pre-plugin table they were judged against is the right one for them,
    /// and reporting their account errors beside the booking error lets a
    /// user fix both in one pass. The second kind is dropped, because
    /// beancount validates only what its plugins return (#2686).
    ///
    /// Only transactions with a real source identity are held: synthesized
    /// ones share the `(SYNTHESIZED_FILE_ID, Span::ZERO)` sentinel, and an
    /// unspanned caller has no identity at all. Those callers (LSP-style
    /// standalone use, tests, FFI) hand late the same list, so late's own
    /// check covers them.
    pub(crate) pending_posting_errors:
        FxHashMap<(u16, rustledger_core::Span), Vec<PendingPostingError>>,
    /// The transactions booking refused, by source identity `(file_id,
    /// span)`, as the caller that ran booking recorded them with
    /// [`ValidationSession::note_refused_by_booking`]. The only transactions
    /// whose [held errors](Self::pending_posting_errors) `finalize` reports.
    pub(crate) refused_by_booking: FxHashSet<(u16, rustledger_core::Span)>,
    /// Per-`balance`-assertion computed result recorded during Late validation:
    /// `diff = computed − asserted`. Lets consumers render per-assertion pass/fail
    /// without re-deriving the balance (#1663).
    pub(crate) balance_actuals: Vec<BalanceActual>,
    /// Accounts an `open` registered whose name is invalid under this
    /// ledger's roots. Beancount checks every account token as it reads it,
    /// so it reports `Invalid account name` at each directive or posting
    /// naming one, not only at its `open`; the late walk reports those
    /// references from here (see [`validators::helpers::push_invalid_opened_references`]).
    /// Empty for any ordinary ledger, which then pays nothing for the check.
    pub(crate) invalid_opened: FxHashSet<Account>,
    /// What booking established about the stream the late phase validates,
    /// when the caller ran booking on exactly that stream and handed it over
    /// ([`ValidationSession::reuse_booking`]). `None` (every caller but the
    /// loader, and the loader after a plugin changed the stream) recomputes
    /// everything.
    pub(crate) booking: Option<BookingReuse>,
}

/// The late phase's use of a [`rustledger_booking::BookingRecord`].
///
/// Two things late used to recompute, which booking had already computed on
/// the same directives in the same order (see the record's module docs):
///
/// - **The balance residual** of a transaction booking found balanced
///   exactly ([`rustledger_booking::BookingRecord::residual_zero`]): the
///   check would find every currency's fast-tier residual zero and report
///   nothing, so it is skipped (`validators::transaction::validate_transaction_late`).
/// - **The inventory updates of the accounts nothing reads.** Late reads an
///   account's inventory only for a `balance` on it or an ancestor (the
///   subtree sum), a `close` of it (the non-empty check) and a `pad` naming
///   it (the padding lands in it). Every other account's updates can only
///   report an error, and booking's engine already made the same `Inventory`
///   calls for it in the same order and refused every transaction one failed
///   for. So only [`TrackedAccounts`] are replayed
///   (`validators::transaction::update_inventories`), and a tracked
///   account's inventory still receives every posting, so what is read is
///   computed exactly as before.
///
/// Both have debug-build drift guards that recompute what was skipped and
/// assert it would have reported nothing: the residual through
/// `rustledger_booking::calculate_residual`, the skipped accounts' updates
/// into [`Self::shadow`]. Every debug test run and debug fuzz run replays
/// them. The LSP, which validates without booking's record, is compared with
/// `rledger check` on the whole corpus by `surface_parity`, in release
/// builds too.
#[derive(Debug)]
pub(crate) struct BookingReuse {
    pub(crate) record: rustledger_booking::BookingRecord,
    pub(crate) tracked: TrackedAccounts,
    /// When the drift guards run (debug builds, and verify mode): the
    /// inventories of the accounts late does not replay, realized as late
    /// would have, so that the skipped updates are checked to report nothing.
    pub(crate) shadow: FxHashMap<Account, Inventory>,
    pub(crate) shadow_index: BTreeSet<Account>,
    /// Whether the drift guards run (`rustledger_core::fast_paths::checking`),
    /// read once.
    pub(crate) checking: bool,
}

impl BookingReuse {
    fn new(record: rustledger_booking::BookingRecord) -> Self {
        Self {
            record,
            tracked: TrackedAccounts::default(),
            shadow: FxHashMap::default(),
            shadow_index: BTreeSet::new(),
            checking: fast_paths::checking(),
        }
    }
}

/// The accounts whose inventory the late walk reads, so must replay: those
/// a `close` or a `pad` names, and every account at or under one a `balance`
/// asserts. Gathered from the late stream before the walk.
#[derive(Debug, Default)]
pub(crate) struct TrackedAccounts {
    /// Accounts a `balance` asserts: each one's whole subtree is read.
    subtree_roots: FxHashSet<Account>,
    /// Accounts a `close` or `pad` names: read on their own.
    named: FxHashSet<Account>,
    /// The answer per account asked, so each posting costs one lookup.
    answers: FxHashMap<Account, bool>,
}

impl TrackedAccounts {
    /// Whether no account is read at all: then no inventory is replayed.
    pub(crate) fn is_empty(&self) -> bool {
        self.subtree_roots.is_empty() && self.named.is_empty()
    }

    /// Whether `account`'s inventory is read, so must be replayed.
    pub(crate) fn tracks(&mut self, account: &Account) -> bool {
        if self.is_empty() {
            return false;
        }
        if let Some(&answer) = self.answers.get(account) {
            return answer;
        }
        let name = account.as_str();
        // The account and each ancestor, `A:B:C`, `A:B`, `A`: the subtree
        // roots it falls under (`rustledger_core::is_subaccount_or_equal`).
        let answer = self.named.contains(name)
            || std::iter::once(name)
                .chain(name.rmatch_indices(':').map(|(i, _)| &name[..i]))
                .any(|prefix| self.subtree_roots.contains(prefix));
        self.answers.insert(account.clone(), answer);
        answer
    }
}

impl LedgerState {
    /// Create a new ledger state.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a new ledger state with options.
    #[must_use]
    pub fn with_options(options: ValidationOptions) -> Self {
        Self {
            options,
            ..Default::default()
        }
    }

    /// Set whether to require commodity declarations.
    pub const fn set_require_commodities(&mut self, require: bool) {
        self.options.require_commodities = require;
    }

    /// Set whether to check document files.
    pub const fn set_check_documents(&mut self, check: bool) {
        self.options.check_documents = check;
    }

    /// Set whether to warn about future dates.
    pub const fn set_warn_future_dates(&mut self, warn: bool) {
        self.options.warn_future_dates = warn;
    }

    /// Set the document base directory.
    pub fn set_document_base(&mut self, base: impl Into<std::path::PathBuf>) {
        self.options.document_base = Some(base.into());
    }

    /// Get the inventory for an account.
    ///
    /// After a late phase that read booking's record
    /// ([`ValidationSession::reuse_booking`]) only the accounts the walk reads
    /// (`TrackedAccounts`) are realized here; booking's engine holds the rest.
    #[must_use]
    pub fn inventory(&self, account: &str) -> Option<&Inventory> {
        self.inventories.get(account)
    }

    /// Get all account names.
    pub fn accounts(&self) -> impl Iterator<Item = &str> {
        self.accounts.keys().map(rustledger_core::Account::as_str)
    }

    /// Import option warnings from the loader and convert them to validation errors.
    ///
    /// The loader collects option warnings (E7001 unknown option, E7002 invalid value,
    /// E7003 duplicate option) during option processing. Call this method to include
    /// those warnings as validation errors.
    ///
    /// Each tuple is `(code, message)` where code is "E7001", "E7002", or "E7003".
    pub fn import_option_warnings(
        &self,
        warnings: &[(&str, &str)],
        errors: &mut Vec<ValidationError>,
    ) {
        for &(code, message) in warnings {
            let error_code = match code {
                "E7001" => ErrorCode::UnknownOption,
                "E7002" => ErrorCode::InvalidOptionValue,
                "E7003" => ErrorCode::DuplicateOption,
                _ => continue,
            };
            errors.push(ValidationError::new(
                error_code,
                message.to_string(),
                // Options don't have dates — use epoch as sentinel
                NaiveDate::default(),
            ));
        }
    }
}

/// Internal trait that lets [`validate_phase_inner`] operate over both plain
/// `Directive`s and `Spanned<Directive>`s without duplicating the loop
/// body. The two inputs differ only in whether errors get a span/file
/// stamp at the end of each iteration — encoded here as the return of
/// [`Self::span_info`].
///
/// `Sync` bound: needed so `&D` is `Send`, which `rayon::par_sort_by`
/// requires for the large-collection sort path.
trait ValidatableDirective: Sync {
    fn directive(&self) -> &Directive;
    /// Span + file id for this directive's source location, if any.
    /// Plain `Directive` always returns `None`; `Spanned<Directive>`
    /// returns the carried info.
    fn span_info(&self) -> Option<(rustledger_parser::Span, u16)>;
}

impl ValidatableDirective for Directive {
    fn directive(&self) -> &Directive {
        self
    }
    fn span_info(&self) -> Option<(rustledger_parser::Span, u16)> {
        None
    }
}

impl ValidatableDirective for Spanned<Directive> {
    fn directive(&self) -> &Directive {
        &self.value
    }
    fn span_info(&self) -> Option<(rustledger_parser::Span, u16)> {
        Some((self.span, self.file_id))
    }
}

/// Sum the units of `currency` across `account` and all of its sub-accounts —
/// the value a `balance` assertion checks (beancount includes sub-accounts).
///
/// Uses the `inventory_accounts` prefix index instead of scanning every account:
/// the subtree of `Assets:Bank` is `Assets:Bank` itself plus the keys in the
/// half-open range `["Assets:Bank:", "Assets:Bank;")` (`;` is the byte after
/// `:`), which captures every `Assets:Bank:*` and nothing else — equivalent to
/// [`rustledger_core::is_subaccount_or_equal`], answered by a `BTreeSet` range
/// query in O(log A + subtree) rather than O(A) per assertion. Equivalence to
/// the unindexed [`rustledger_core::sum_account_and_subaccounts`] is pinned by a
/// parity test. Takes the two fields directly (not `&self`) so callers can hold
/// a disjoint `&mut` borrow of another `LedgerState` field (e.g. `pads`)
/// at the same time.
fn sum_account_subtree(
    inventories: &FxHashMap<Account, Inventory>,
    index: &BTreeSet<Account>,
    account: &Account,
    currency: &Currency,
) -> Decimal {
    // The account itself (the `== A` arm of `is_subaccount_or_equal`).
    let mut total = inventories
        .get(account)
        .map_or(Decimal::ZERO, |inv| inv.units(currency));
    // Its sub-accounts, by the shared range query.
    rustledger_core::for_each_strict_subaccount(index, account.as_str(), |sub| {
        if let Some(inv) = inventories.get(sub) {
            total += inv.units(currency);
        }
    });
    total
}

/// The inventory of `account`, created empty (and added to the prefix
/// `index`) on first use.
///
/// An account with no `open` gets one too. Beancount books and sums every
/// posting whatever the account's state, so its balance check and its
/// padding see an unopened account's postings: a `balance` on it is still
/// compared (`Balance failed`), and a pad into it is measured from what it
/// holds (#2896). The `E1001` for the account is reported separately.
/// Takes the two fields directly, as [`sum_account_subtree`] does.
fn account_inventory<'a>(
    inventories: &'a mut FxHashMap<Account, Inventory>,
    index: &mut BTreeSet<Account>,
    account: &Account,
) -> &'a mut Inventory {
    // One lookup; the key clone is a reference-count bump (`Account` is
    // interned).
    match inventories.entry(account.clone()) {
        std::collections::hash_map::Entry::Occupied(inv) => inv.into_mut(),
        std::collections::hash_map::Entry::Vacant(slot) => {
            index.insert(account.clone());
            slot.insert(Inventory::new())
        }
    }
}

/// Internal: run ONE validation phase over a sorted view of `directives`,
/// reading from / writing to `state`.
///
/// The same `state` is threaded through `Early` then `Late` so the
/// posting errors `Early` holds reach `Late` (which drops the ones it
/// judges itself) and `finalize` (which reports the rest).
///
/// The future-date check runs only in `Early` (date is independent of
/// booking), so callers running both phases don't get duplicate
/// `FutureDate` warnings.
fn validate_phase_inner<D: ValidatableDirective>(
    directives: &[D],
    state: &mut LedgerState,
    phase: Phase,
    today: NaiveDate,
) -> Vec<ValidationError> {
    // Document existence is checked in the Late phase (it is an
    // account-dependent directive, and `document_discovery` output is
    // already in the stream); skip the I/O pre-pass in Early.
    let document_exists_cache = if phase == Phase::Late {
        build_document_exists_cache(directives, &state.options)
    } else {
        FxHashMap::default()
    };

    let mut errors = Vec::new();

    // Sort directives into canonical booking order: date, then type
    // priority (e.g., balance assertions before transactions on the same
    // day) — the `booking_sort_key` tuple, shared with the loader, booking
    // engine, and LSP. Parallel sort only for large collections (threading
    // overhead otherwise).
    // Decorate-sort-undecorate: compute the key ONCE per directive (O(n))
    // rather than per comparison. The key is two cheap field reads since
    // #2093 dropped its cost-reduction component, so this now buys much
    // less than it did; it is kept because it also keeps the parallel and
    // serial paths keyed identically. Both sorts are stable, so equal-key
    // directives keep source order — which since #2093 is also the order
    // they book in.
    // Each directive carries its index in `directives`, the index
    // `rustledger_booking::plan_pads` reports its padding by.
    let mut keyed: Vec<(_, usize, &D)> = directives
        .iter()
        .enumerate()
        .map(|(i, d)| (rustledger_core::booking_sort_key(d.directive()), i, d))
        .collect();
    // Not when the directives are in this order already, which is how the
    // loader hands them over (its canonical order starts with this key) to
    // both phases unless a regular plugin appended something: a stable sort
    // of a sorted slice leaves it as it is, and the parallel one still split,
    // sorted and merged it (about 1.5% of `rledger check`). A fast path
    // (`FastPath::ValidateSortedSkip`): off, the stream is always sorted, and
    // under verify mode the skipped sort runs on the indices and must leave
    // them as they are.
    if fast_paths::on(FastPath::ValidateSortedSkip) && keyed.is_sorted_by_key(|k| k.0) {
        if fast_paths::verifying() {
            verify_sorted_skip(keyed.iter().map(|k| k.0).collect());
        }
    } else if keyed.len() >= PARALLEL_SORT_THRESHOLD {
        keyed.par_sort_by_key(|k| k.0);
    } else {
        keyed.sort_by_key(|k| k.0);
    }
    // The skip below is a fast path (`FastPath::ValidateAnchorSkip`): off,
    // every directive is anchored. As a bound, not a second test: a
    // directive is anchored when it reported at least `anchor_from` errors.
    let anchor_from = usize::from(fast_paths::on(FastPath::ValidateAnchorSkip));

    // Register every `open`, `close` and `commodity` before the
    // date-ordered walk, so the walk judges a posting's dates against the
    // whole ledger's opens and closes ("inactive on D (not opened until O)",
    // not "never opened"), and the commodity check sees every declaration.
    // These are a small fraction of the directives, and the loop reads only
    // the enum tag of the rest, so this costs far less than the walk.
    //
    // Late registers into the authoritative table, with diagnostics, from
    // the stream the regular plugins produced. This used to happen in
    // Early, on the stream BEFORE the regular plugins, which validated a
    // renamed `open`/`close` under its old name and never saw a
    // plugin-inserted one (#2648). Early now builds only the provisional
    // table its held posting judgments use, silently.
    // Booking's record describes the stream booking produced, index by
    // index. One that does not even have this stream's length was handed the
    // wrong stream: recompute everything rather than trust it.
    if phase == Phase::Late
        && state
            .booking
            .as_ref()
            .is_some_and(|reuse| reuse.record.len() != directives.len())
    {
        state.booking = None;
    }
    let mut tracked = state.booking.as_ref().map(|_| TrackedAccounts::default());

    for (_, _, d) in &keyed {
        // The accounts whose inventory the walk reads (`TrackedAccounts`),
        // when booking's record lets it replay only those.
        if let (Phase::Late, Some(tracked)) = (phase, tracked.as_mut()) {
            match d.directive() {
                Directive::Balance(bal) => {
                    tracked.subtree_roots.insert(bal.account.clone());
                }
                Directive::Close(close) => {
                    tracked.named.insert(close.account.clone());
                }
                Directive::Pad(pad) => {
                    tracked.named.insert(pad.account.clone());
                    tracked.named.insert(pad.source_account.clone());
                }
                _ => {}
            }
        }
        let error_count_before = errors.len();
        match (phase, d.directive()) {
            (Phase::Early, Directive::Open(open)) => {
                state
                    .early_accounts
                    .entry(open.account.clone())
                    .or_insert((open.date, None));
            }
            (Phase::Early, Directive::Close(close)) => {
                if let Some((_, closed @ None)) = state.early_accounts.get_mut(&close.account) {
                    *closed = Some(close.date);
                }
            }
            (Phase::Late, Directive::Open(open)) => {
                validate_open(state, open, from_source(d.span_info()), &mut errors);
            }
            (Phase::Late, Directive::Close(close)) => validate_close(state, close, &mut errors),
            (Phase::Late, Directive::Commodity(comm)) => {
                // Every declaration after the first is a duplicate, whatever
                // its date or metadata, as in beancount
                // (`validate_duplicate_commodities`). The walk is in
                // booking order, beancount's entry order, so the first is the
                // one beancount keeps. Checked here, on the stream the
                // regular plugins produced, as beancount checks after its
                // plugins.
                if !state.commodities.insert(comm.currency.clone()) {
                    errors.push(ValidationError::new(
                        ErrorCode::DuplicateCommodity,
                        format!("Duplicate commodity directives for '{}'", comm.currency),
                        comm.date,
                    ));
                }
                validate_commodity_precision_meta(comm, &mut errors);
            }
            _ => continue,
        }
        anchor_errors(&mut errors, error_count_before, d.span_info());
    }
    if let (Some(reuse), Some(tracked)) = (state.booking.as_mut(), tracked) {
        reuse.tracked = tracked;
    }

    // The padding beancount inserts, computed by the one pad computation
    // (`rustledger_booking::plan_pads`, which `process_pads` builds the
    // balance view's padding transactions from) over this same stream in
    // this same order. The walk applies each padding entry at its `pad`,
    // where beancount inserts it, so a balance on the source account between
    // the pad and the balance it satisfies sees it too, as in beancount. Only
    // when the stream has a pad: the plan is a second pass over it.
    //
    // Not when the built-in `pad` plugin does not run (raw mode, #3239,
    // unless the file declares it): beancount inserts no padding then, and
    // the walk applies none.
    if phase == Phase::Late
        && state.options.builtin_plugins.pads()
        && keyed
            .iter()
            .any(|(_, _, d)| matches!(d.directive(), Directive::Pad(_)))
    {
        // Each directive's place in beancount's entry order
        // (`ValidationOptions::source_lines`). Without the source map's
        // positions, a source directive's byte offset stands in for its line
        // (it orders one file as its lines do) and any other located
        // directive (a plugin's) is line 0; one with no location keeps its
        // place. Looked up only when the plan reads them: a line table per
        // file and a lookup per directive is work a ledger with no lot at
        // cost under a pad would pay for nothing.
        let lines = state.options.source_lines.clone();
        let reads_positions = rustledger_booking::pad_plan_reads_positions(
            keyed.iter().map(|(_, _, d)| d.directive()),
        );
        let plan = rustledger_booking::plan_pads(
            keyed.iter().map(|(_, i, d)| {
                if !reads_positions {
                    return (
                        *i,
                        d.directive(),
                        rustledger_booking::SourcePosition::at_index(*i),
                    );
                }
                let position = d.span_info().map_or(
                    rustledger_booking::SourcePosition::at_index(*i),
                    |(span, file_id)| {
                        lines.as_ref().map_or_else(
                            || {
                                if rustledger_core::is_source_file_id(file_id) {
                                    // After line 0, as any source line is.
                                    rustledger_booking::SourcePosition::in_file(
                                        span.start() + 1,
                                        file_id,
                                    )
                                } else {
                                    rustledger_booking::SourcePosition::from_plugin(0)
                                }
                            },
                            |lines| lines.position(file_id, span.start()),
                        )
                    },
                );
                (*i, d.directive(), position)
            }),
            state.options.tolerance_multiplier,
        );
        state.pads.load(plan);
    }

    // Early judges each directive on its own (`early_findings`), so it has
    // a walk of its own, which can run on several threads.
    if phase == Phase::Early {
        let parallel = keyed.len() >= PARALLEL_VALIDATION_THRESHOLD
            && fast_paths::on(FastPath::ParallelValidation);
        early_walk(&keyed, state, today, anchor_from, parallel, &mut errors);
        return errors;
    }

    for (_, index, d) in keyed {
        let directive = d.directive();
        let date = directive.date();

        // Snapshot before ANY errors are pushed for this directive so the
        // downstream patching loop can enrich every error tied to this
        // directive, not just the ones produced by the per-kind validators
        // (issue #896). No cost for the unspanned path; the skip-then-
        // patch loop is bypassed when `span_info()` returns `None`.
        let error_count_before = errors.len();

        match (phase, directive) {
            // ── Late: everything account-dependent, on the post-plugin
            //    stream. `open`/`close`/`commodity` registration ran above. ──
            (Phase::Late, Directive::Close(close)) => {
                validate_close_late(state, close, &mut errors);
            }
            (Phase::Late, Directive::Pad(pad)) => {
                validate_pad(state, pad, index, d.span_info(), &mut errors);
            }
            (Phase::Late, Directive::Document(doc)) => {
                let file_id = d.span_info().map(|(_, fid)| fid);
                validate_document(state, doc, file_id, &document_exists_cache, &mut errors);
            }
            (Phase::Late, Directive::Note(note)) => {
                validate_note(state, note, &mut errors);
            }
            (Phase::Late, Directive::Custom(custom)) => {
                validators::helpers::push_invalid_custom_accounts(state, custom, &mut errors);
                validate_budget_custom(custom, &mut errors);
            }
            (Phase::Late, Directive::Transaction(txn)) => {
                validate_transaction_late(state, txn, index, d.span_info(), &mut errors);
            }
            (Phase::Late, Directive::Balance(bal)) => {
                validate_balance_account(state, bal, &mut errors);
                let before = errors.len();
                // The `pad` and `balance` plugins' findings at a balance, as
                // many times as each runs (raw mode, #3239).
                validate_balance_late(state, bal, index, d.span_info(), &mut errors);
                // A `balance` beancount's grammar discards (`1 USD ~ 0.1`,
                // the tolerance after the currency) is checked nowhere
                // there: its comparison here would be a finding about a
                // directive beancount never built, beside the parse error
                // already reported for it.
                if errors.len() > before
                    && validators::transaction::dropped_by_beancount(&state.options, d.span_info())
                {
                    errors.truncate(before);
                }
                validate_balance_duplicate(state, bal, &mut errors);
            }
            // ── Everything else: skipped in this phase ──
            _ => {}
        }
        // An invalid account name an `open` registered is reported where the
        // ledger names it, as beancount reports it at each token: a posting
        // on the posting's own line. Not on a directive a plugin made, which
        // has no token to report.
        if phase == Phase::Late && !state.invalid_opened.is_empty() && from_source(d.span_info()) {
            validators::helpers::push_invalid_opened_references(state, directive, &mut errors);
        }
        // An account-valued metadata entry is checked against the roots, on
        // every directive and posting (#2813).
        if phase == Phase::Late {
            validators::helpers::push_invalid_meta_accounts(
                state,
                directive.meta(),
                date,
                &mut errors,
            );
            if let Directive::Transaction(txn) = directive {
                for posting in &txn.postings {
                    validators::helpers::push_invalid_meta_accounts(
                        state,
                        &posting.meta,
                        date,
                        &mut errors,
                    );
                }
            }
        }

        // Only when this directive reported something: with nothing to anchor
        // the call is a no-op, and it was a call per directive (`anchor_from`,
        // above, is 1).
        if errors.len() >= error_count_before + anchor_from {
            anchor_errors(&mut errors, error_count_before, d.span_info());
        }
    }

    errors
}

/// What the early walk finds at one directive ([`early_findings`]).
#[derive(Debug)]
struct EarlyFindings {
    /// The errors it reports, anchored to the directive.
    errors: Vec<ValidationError>,
    /// The posting judgments it holds, under the transaction's source
    /// identity, for `LedgerState::pending_posting_errors`.
    held: Option<((u16, rustledger_parser::Span), Vec<PendingPostingError>)>,
}

impl EarlyFindings {
    const fn is_empty(&self) -> bool {
        self.errors.is_empty() && self.held.is_none()
    }
}

/// The early phase's checks of one directive: the future-date warning, and a
/// transaction's structure and held posting judgments
/// ([`validate_transaction_early`]). It reads `state` and writes nothing, so
/// the walk can judge many directives at once ([`early_walk`]).
fn early_findings<D: ValidatableDirective>(
    state: &LedgerState,
    d: &D,
    today: NaiveDate,
    anchor_from: usize,
) -> EarlyFindings {
    let directive = d.directive();
    let date = directive.date();
    let mut errors = Vec::new();
    // The future-date check only runs in Early. Date is independent of
    // booking, and we don't want duplicate errors when both phases iterate.
    //
    // There was a date-ORDERING check here too, emitting E10001. It could
    // never fire: the walk is in `booking_sort_key` order (date first), so
    // `date < last` was unreachable. Removed with the code (#1970).
    //
    // The ONE read of `today`: `ValidationSession::reads_today` says whether
    // it happens, so a caller can skip computing it. A second read must be
    // added there too.
    if state.options.warn_future_dates && date > today {
        errors.push(ValidationError::new(
            ErrorCode::FutureDate,
            format!("Entry dated in the future: {date}"),
            date,
        ));
    }
    // Transaction structure and the held posting judgments. No account
    // diagnostics.
    let held = match directive {
        Directive::Transaction(txn) => {
            validate_transaction_early(state, txn, d.span_info(), &mut errors)
        }
        _ => None,
    };
    // Anchored only when it reported something (`anchor_from` is 1 unless
    // `FastPath::ValidateAnchorSkip` is off).
    if errors.len() >= anchor_from {
        anchor_errors(&mut errors, 0, d.span_info());
    }
    EarlyFindings { errors, held }
}

/// From this many directives, the early walk judges them on several threads
/// (`FastPath::ParallelValidation`). Below it, handing the work out costs
/// more than it saves.
const PARALLEL_VALIDATION_THRESHOLD: usize = 4096;

/// The directives one thread of the early walk judges at least, so a task
/// is worth its scheduling.
const PARALLEL_VALIDATION_MIN_LEN: usize = 1024;

/// The early phase's walk: [`early_findings`] for each directive of `keyed`,
/// in its order, the errors appended to `errors` and the held judgments
/// added to `state`.
///
/// Each directive's findings depend on `state` and that directive alone, so
/// when `parallel` (from [`PARALLEL_VALIDATION_THRESHOLD`] directives) they
/// are computed on several threads and applied afterwards, in the stream's
/// order: the same errors in the same order, and the same held judgments,
/// as one thread gives. A fast path (`FastPath::ParallelValidation`): off,
/// one thread walks; under verify mode the walk runs on one thread too and
/// must find exactly the same.
fn early_walk<K: Sync, D: ValidatableDirective>(
    keyed: &[(K, usize, &D)],
    state: &mut LedgerState,
    today: NaiveDate,
    anchor_from: usize,
    parallel: bool,
    errors: &mut Vec<ValidationError>,
) {
    let mut apply = |found: EarlyFindings, state: &mut LedgerState| {
        errors.extend(found.errors);
        if let Some((identity, held)) = found.held {
            state
                .pending_posting_errors
                .entry(identity)
                .or_default()
                .extend(held);
        }
    };
    if !parallel {
        for (_, _, d) in keyed {
            let found = early_findings(state, *d, today, anchor_from);
            if !found.is_empty() {
                apply(found, state);
            }
        }
        return;
    }
    let shared: &LedgerState = state;
    let found: Vec<EarlyFindings> = keyed
        .par_iter()
        .with_min_len(PARALLEL_VALIDATION_MIN_LEN)
        .map(|(_, _, d)| early_findings(shared, *d, today, anchor_from))
        .filter(|found| !found.is_empty())
        .collect();
    if fast_paths::verifying() {
        verify_parallel_early(&found, keyed, shared, today, anchor_from);
    }
    for found in found {
        apply(found, state);
    }
}

/// Verify mode: the early walk's findings on several threads (`parallel`)
/// are exactly what one thread finds, in the same order
/// (`FastPath::ParallelValidation`).
#[cold]
#[inline(never)]
fn verify_parallel_early<K, D: ValidatableDirective>(
    parallel: &[EarlyFindings],
    keyed: &[(K, usize, &D)],
    state: &LedgerState,
    today: NaiveDate,
    anchor_from: usize,
) {
    let sequential: Vec<EarlyFindings> = keyed
        .iter()
        .map(|(_, _, d)| early_findings(state, *d, today, anchor_from))
        .filter(|found| !found.is_empty())
        .collect();
    let render =
        |found: &[EarlyFindings]| found.iter().map(|f| format!("{f:?}")).collect::<Vec<_>>();
    let (parallel, sequential) = (render(parallel), render(&sequential));
    let first =
        (0..parallel.len().max(sequential.len())).find(|&i| parallel.get(i) != sequential.get(i));
    rustledger_core::verify_assert!(
        FastPath::ParallelValidation,
        first.is_none(),
        "the early walk on several threads and on one differ at finding {first:?}:\n  \
         one thread: {:?}\n  several:    {:?}",
        first.and_then(|i| sequential.get(i)),
        first.and_then(|i| parallel.get(i))
    );
}

/// Verify mode: sorting `keys`, a stream's booking keys found in order, moves
/// nothing (`FastPath::ValidateSortedSkip`, whose skip of the sort this
/// checks).
#[cold]
#[inline(never)]
fn verify_sorted_skip<K: Ord + Copy>(keys: Vec<K>) {
    let mut order: Vec<(K, usize)> = keys.into_iter().zip(0..).collect();
    order.sort_by_key(|k| k.0);
    let moved = order.iter().enumerate().find(|(n, k)| k.1 != *n);
    rustledger_core::verify_assert!(
        FastPath::ValidateSortedSkip,
        moved.is_none(),
        "sorting a stream found in booking order moved directive {:?}",
        moved.map(|(n, k)| (k.1, n))
    );
}

/// Whether a directive at `span_info` is one the user wrote: in a source
/// file, or with no location at all (an unspanned caller, which cannot tell
/// and so keeps every check). A plugin's directive (synthesized, or at a
/// placeholder such as `<auto_accounts>`) is not.
fn from_source(span_info: Option<(rustledger_parser::Span, u16)>) -> bool {
    span_info.is_none_or(|(_, file_id)| rustledger_core::is_source_file_id(file_id))
}

/// Anchor the errors pushed since `from` to their directive's location, and
/// tag errors on a plugin-synthesized directive with an advisory note so
/// users can trace errors that don't correspond to anything in their source
/// files back to a plugin (see issue #896). A no-op for unspanned input
/// (`span_info` is `None`), i.e. the CLI / unspanned callers.
fn anchor_errors(
    errors: &mut [ValidationError],
    from: usize,
    span_info: Option<(rustledger_parser::Span, u16)>,
) {
    let Some((span, file_id)) = span_info else {
        return;
    };
    for error in errors.iter_mut().skip(from) {
        if error.span.is_none() {
            error.span = Some(span);
            error.file_id = Some(file_id);
        }
        if error.note.is_none() && file_id == SYNTHESIZED_FILE_ID {
            error.note = Some(SYNTHESIZED_DIRECTIVE_NOTE.to_string());
        }
    }
}

/// Advisory note attached to errors anchored to a plugin-synthesized directive
/// (`file_id == SYNTHESIZED_FILE_ID`), so the user can trace an error that maps
/// to nothing in their source files back to a plugin. Shared by the
/// per-directive patching loop and the deferred [`check_unused_pads`].
const SYNTHESIZED_DIRECTIVE_NOTE: &str = "directive was synthesized by a plugin (no source location \
     in your files); the responsible plugin is either an \
     enabled auto-plugin (e.g. `auto_accounts`, or document \
     discovery via `option \"documents\"`) or one of your \
     `plugin \"…\"` declarations";

/// Collect unused-pad errors (E2003). Called once after both phases have
/// run, from [`ValidationSession::finalize`].
fn check_unused_pads(state: &LedgerState) -> Vec<ValidationError> {
    let mut errors = Vec::new();
    // A pad is unused when it never inserted padding: no balance after it, a
    // balance it already held (a zero difference), or a later pad
    // superseded it (`rustledger_booking::plan_pads`, beancount's rule).
    for pad in &state.pads.unused_found {
        let mut error = ValidationError::new(
            ErrorCode::PadWithoutBalance,
            "Unused Pad entry".to_string(),
            pad.date,
        )
        .with_context(format!("   {} pad {} {}", pad.date, pad.target, pad.source));
        // Anchor the deferred error to the pad's own line (when known)
        // so it renders with a location instead of `<unknown>:`. A pad
        // synthesized by a plugin gets the same advisory note the
        // per-directive patching loop attaches to in-phase errors, so
        // deferred and in-phase errors stay consistent.
        if let Some((span, file_id)) = pad.location {
            error.span = Some(span);
            error.file_id = Some(file_id);
            if file_id == SYNTHESIZED_FILE_ID {
                error.note = Some(SYNTHESIZED_DIRECTIVE_NOTE.to_string());
            }
        }
        errors.push(error);
    }
    errors
}

/// Pre-resolve each unique `Document` directive's path so the main
/// per-directive loop can answer "does this document exist?" with a
/// hashmap lookup instead of a syscall.
///
/// Returns a `(doc.path, file_id) -> found` map. Resolution is
/// [`document_file_exists`], shared with
/// [`validators::document::validate_document`].
///
/// The per-document resolutions run via `rayon`'s `par_iter` above
/// [`PARALLEL_DOC_EXISTS_THRESHOLD`]; below that, the dispatch
/// overhead outweighs the I/O parallelism.
///
/// When documents are not looked for
/// ([`ValidationOptions::looks_for_documents`]) the function short-circuits
/// to an empty map.
fn build_document_exists_cache<'a, D: ValidatableDirective>(
    directives: &'a [D],
    options: &ValidationOptions,
) -> FxHashMap<(&'a str, Option<u16>), bool> {
    if !options.looks_for_documents() {
        return FxHashMap::default();
    }

    // Collect unique (doc.path, file_id) pairs. Resolution depends on the
    // directive's source file (see `document_file_exists`), so the key
    // includes `file_id` — the same relative path in two differently-located
    // files can resolve to different files. Deduping still saves syscalls
    // when one (path, file) pair is referenced by multiple directives.
    let mut keys: FxHashSet<(&str, Option<u16>)> = FxHashSet::default();
    for d in directives {
        if let Directive::Document(doc) = d.directive() {
            let file_id = d.span_info().map(|(_, fid)| fid);
            keys.insert((doc.path.as_str(), file_id));
        }
    }
    let keys: Vec<(&str, Option<u16>)> = keys.into_iter().collect();

    // One closure-per-key resolves it through the same rule the validator
    // uses (see `document_file_exists`): one syscall per key. Keys borrow `&'a str` from the `directives` slice, so neither the cache
    // build nor the validator lookup allocates a `String`.
    let resolve = |(s, file_id): (&'a str, Option<u16>)| {
        ((s, file_id), document_file_exists(s, file_id, options))
    };

    if keys.len() >= PARALLEL_DOC_EXISTS_THRESHOLD {
        keys.into_par_iter().map(resolve).collect()
    } else {
        keys.into_iter().map(resolve).collect()
    }
}

/// Resolve whether a `document` directive's file exists, using one rule
/// shared by the pre-pass cache and the validator (see
/// [`resolve_document_path`]). A path that cannot be resolved does not exist.
///
/// The file is looked for on the filesystem the ledger came from
/// ([`ValidationOptions::document_exists`]), never by reaching past it to the
/// process's: on `wasm32-unknown-unknown` that answers "no" to every path,
/// which reported every existing document missing in WASM (#3621).
fn document_file_exists(path: &str, file_id: Option<u16>, options: &ValidationOptions) -> bool {
    resolve_document_path(path, file_id, options)
        .is_some_and(|p| options.document_file_exists_at(&p))
}

/// The directory a relative `document` path in `file_id`'s file resolves
/// against: `document_base` when set, else that file's own directory.
fn document_dir(file_id: Option<u16>, options: &ValidationOptions) -> Option<&std::path::Path> {
    options.document_base.as_deref().or_else(|| {
        file_id
            .and_then(|id| options.document_source_dirs.get(id as usize))
            .map(std::path::PathBuf::as_path)
    })
}

/// Where a `document` directive's path points:
///   1. absolute path, or a path already resolved
///      ([`ValidationOptions::document_paths_resolved`]) → as-is;
///   2. `document_base` set → joined onto it;
///   3. otherwise → joined onto the directive's own source-file directory
///      (matching Beancount, which normalizes at parse time, and `include`).
///
/// The loader resolves every path itself (`rustledger_loader::resolve_document_path`,
/// #3482), so for a loaded ledger this is case 1. Cases 2 and 3 serve a
/// caller validating directives as parsed.
///
/// `None` for a relative path whose directive has no known file: there is
/// nothing to resolve it against, and the process's working directory is
/// deliberately not used (#2650). `option "documents"` is deliberately absent
/// too: beancount never resolves a `document` path against a documents root.
pub(crate) fn resolve_document_path(
    path: &str,
    file_id: Option<u16>,
    options: &ValidationOptions,
) -> Option<std::path::PathBuf> {
    let doc_path = std::path::Path::new(path);
    if doc_path.is_absolute() {
        return Some(doc_path.to_path_buf());
    }
    let dir = document_dir(file_id, options)?;
    Some(if is_resolved(doc_path, dir, options) {
        doc_path.to_path_buf()
    } else {
        dir.join(doc_path)
    })
}

/// Whether `doc_path`, in a file whose directory is `dir`, is a path the
/// loader already resolved ([`ValidationOptions::document_paths_resolved`]).
///
/// On disk the loader's resolved paths are absolute. A relative one there is
/// a path it could not spell (a directory whose name is not UTF-8, kept as
/// written) or one a plugin wrote, and is still joined onto its file's
/// directory. On an in-memory filesystem (a file map, `HostFs`) the files'
/// directories are relative too, and the resolved path is relative to the
/// same root: joining it again would name a file under the directive's
/// directory.
fn is_resolved(
    doc_path: &std::path::Path,
    dir: &std::path::Path,
    options: &ValidationOptions,
) -> bool {
    options.document_paths_resolved && (doc_path.is_absolute() || !dir.has_root())
}

/// A `document` directive's `path` relative to its own file's directory
/// `dir`: as written for a path as parsed, or, for one the loader resolved
/// ([`is_resolved`]), read back relative to `dir` (`../x.pdf` for a file
/// beside the directive's directory), which is what was written up to `.`
/// and `..`.
///
/// `None` for an absolute path as written, and for a resolved path that
/// shares no directory with `dir` below the filesystem root.
fn document_path_relative_to_its_file(
    path: &str,
    dir: &std::path::Path,
    options: &ValidationOptions,
) -> Option<std::path::PathBuf> {
    let doc_path = std::path::Path::new(path);
    if !is_resolved(doc_path, dir, options) {
        return (!doc_path.is_absolute()).then(|| doc_path.to_path_buf());
    }
    let relative = std::path::PathBuf::from(relative_from(&lexical(dir), &lexical(doc_path)));
    (!relative.has_root()).then_some(relative)
}

/// E8001's hint for a relative `document` path missing next to its file: the
/// first `option "documents"` root holding a file at that relative path, as
/// the path to write instead, relative to the directive's own file (#2650).
/// A path the loader resolved is read back relative to that file first
/// ([`document_path_relative_to_its_file`]), since that is what was written,
/// up to `.` and `..`, which the hint collapses anyway.
///
/// The suggestion is relative whenever the documents root and the file share
/// a directory below the filesystem root (`../receipts/x.pdf` for a root
/// beside the ledger's folder), because a relative path keeps working when
/// the ledger and its documents move together, which is the usual reason to
/// keep them side by side. When the only common ancestor is the filesystem
/// root itself (or, on Windows, the two are on different drives), it is the
/// absolute path: a chain of `../` up to `/` is longer, breaks on any move,
/// and says nothing an absolute path does not.
pub(crate) fn document_hint(
    path: &str,
    file_id: Option<u16>,
    options: &ValidationOptions,
) -> Option<String> {
    let dir = lexical(document_dir(file_id, options)?);
    let doc_path = document_path_relative_to_its_file(path, &dir, options)?;
    let found = options
        .document_roots
        .iter()
        .map(|root| lexical(&root.join(&doc_path)))
        // The same filesystem the document was looked for on; the process's
        // own, a file rather than a directory, when none was given.
        .find(|candidate| {
            options
                .document_exists
                .as_ref()
                .map_or_else(|| candidate.is_file(), |exists| exists.exists(candidate))
        })?;
    let suggested = relative_from(&dir, &found);
    Some(format!(
        "a file with that name is in {suggested}; document paths are relative to the file \
         they are written in, not to the documents folder, so write \"{suggested}\""
    ))
}

/// `path` with `.` dropped and `..` popping the previous component, textually.
fn lexical(path: &std::path::Path) -> std::path::PathBuf {
    let mut out = std::path::PathBuf::new();
    for c in path.components() {
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// `target` as written from `dir` (both lexically normalized): a `/`-joined
/// relative path when the two share a directory below the filesystem root,
/// else `target` itself. See [`document_hint`] for why.
fn relative_from(dir: &std::path::Path, target: &std::path::Path) -> String {
    use std::path::Component;
    let a: Vec<Component<'_>> = dir.components().collect();
    let b: Vec<Component<'_>> = target.components().collect();
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let shares_a_directory = a[..common]
        .iter()
        .any(|c| matches!(c, Component::Normal(_)));
    if !shares_a_directory {
        return target.display().to_string();
    }
    let ups = std::iter::repeat_n("..".to_string(), a.len() - common);
    let downs = b[common..]
        .iter()
        .map(|c| c.as_os_str().to_string_lossy().into_owned());
    ups.chain(downs).collect::<Vec<_>>().join("/")
}

// ── Validation entry: [`ValidationSession`] ──────────────────────────────
//
// The single supported entry to the validator is [`ValidationSession`].
// Callers that just want "validate this list of directives, give me all
// errors" wire four calls: `ValidationSession::new(options)` (constructs
// `Pending`), `run_early(_, today)` (consumes `Pending`, produces
// `EarlyDone`), `run_late(_, today)` (consumes `EarlyDone`, produces
// `LateDone`), `finalize()` (consumes `LateDone`). The visible verbosity
// is deliberate: it surfaces the phase split so callers can choose
// where to insert booking between phases (the loader does this) or run
// all four back-to-back on already-booked input (LSP / FFI / tests do
// this).
//
// Prior versions of this crate exposed `validate()`, `validate_with_options()`,
// `validate_with_today()`, and spanned variants as free-function
// shortcuts. They were removed in the validate-phase-split refactor
// (#1115 / #1116). The runtime phase-ordering bitmask + `debug_assert!`
// were then replaced with the typestate-driven `Pending` / `EarlyDone`
// / `LateDone` markers (#1236) so the phase invariant is checked at
// compile time rather than at runtime.

/// Phantom-typed phase markers for [`ValidationSession`].
///
/// These markers track the session's lifecycle position at the type
/// level. The phase transitions [`ValidationSession::run_early`],
/// [`ValidationSession::run_late`], and [`ValidationSession::finalize`]
/// consume the session by value and produce one bound to the next
/// marker. A caller cannot call `run_late` before `run_early`, cannot
/// call either phase twice, and cannot call `finalize` before `run_late`
/// because the relevant method does not exist on the wrong-phase type.
///
/// Pre-#1236 the same invariant was enforced at runtime via a bitmask
/// on `ValidationSession` (`debug_assert!` in debug builds, silent
/// no-op in release). Compile-time enforcement closes the release-mode
/// gap and makes the contract self-documenting at call sites.
///
/// Known follow-up scope (see issue #1236): the typestate guards the
/// session lifecycle, but the directive list itself is still a plain
/// `&[Directive]` / `&[Spanned<Directive>]`. A caller can still pass
/// pre-booking directives to [`ValidationSession::<EarlyDone>::run_late`]
/// without a compile-time error. That gap requires phase markers on
/// the directive collection (mirroring `rustledger-loader`'s
/// `Directives<Phase>`), which would cross the validate/loader crate
/// boundary; deferred to a follow-up PR.
pub mod phase {
    mod sealed {
        pub trait Sealed {}
    }

    /// Marker trait for [`super::ValidationSession`] phase markers.
    /// Sealed: only the markers in this module implement it.
    pub trait SessionPhase: sealed::Sealed {}

    macro_rules! define_phase {
        ($name:ident, $doc:expr) => {
            #[doc = $doc]
            #[derive(Debug, Clone, Copy, PartialEq, Eq)]
            pub struct $name;
            impl sealed::Sealed for $name {}
            impl SessionPhase for $name {}
        };
    }

    define_phase!(
        Pending,
        "Neither phase has run yet; the session was just constructed by [`super::ValidationSession::new`]."
    );
    define_phase!(
        EarlyDone,
        "[`super::Phase::Early`] has run; [`super::ValidationSession::run_late`] is the only legal next step."
    );
    define_phase!(
        LateDone,
        "Both phases have run; [`super::ValidationSession::finalize`] is the only legal next step."
    );
}

pub use phase::{EarlyDone, LateDone, Pending, SessionPhase};

/// Stateful two-phase validation harness for callers (like the loader)
/// that need to interleave validation with other pipeline steps.
///
/// The session's phase is tracked at the type level via `P:`
/// [`SessionPhase`] (see the [`phase`] module for the marker types and
/// the rationale). The standard sequence is:
///
/// 1. [`ValidationSession::new`] returns `ValidationSession<Pending>`.
/// 2. [`run_early`](Self::run_early) consumes `Pending` and returns
///    `(ValidationSession<EarlyDone>, Vec<ValidationError>)`.
/// 3. Booking (and the post-booking plugin pass) runs externally on
///    the directive list.
/// 4. [`run_late`](Self::run_late) consumes `EarlyDone` and returns
///    `(ValidationSession<LateDone>, Vec<ValidationError>)`.
/// 5. [`finalize`](Self::finalize) consumes `LateDone` and returns the
///    deferred E2003 unused-pad warnings and the held posting errors of
///    the transactions booking refused (recorded with
///    [`note_refused_by_booking`](ValidationSession::<EarlyDone>::note_refused_by_booking)),
///    which late never saw.
///
/// Standalone callers that don't run booking between phases (LSP,
/// FFI, tests) run all four calls back-to-back against the same
/// directive list. The verbosity is intentional: it surfaces the
/// phase split so callers explicitly choose whether to interleave
/// booking between Early and Late.
///
/// # Spanned vs. unspanned
///
/// Each transition has a `_spanned` variant
/// ([`run_early_spanned`](ValidationSession::<Pending>::run_early_spanned),
/// [`run_late_spanned`](ValidationSession::<EarlyDone>::run_late_spanned))
/// for `&[Spanned<Directive>]` input. The spanned variants preserve
/// source-location info on emitted errors so callers (LSP, loader,
/// FFI) can render `file:line:column` diagnostics directly.
///
/// # Migration from pre-#1236
///
/// Replace:
///
/// ```ignore
/// let mut session = ValidationSession::new(options);
/// let mut errors = session.run_phase(&directives, Phase::Early, today);
/// errors.extend(session.run_phase(&directives, Phase::Late, today));
/// errors.extend(session.finalize());
/// ```
///
/// with:
///
/// ```ignore
/// let session = ValidationSession::new(options);
/// let (session, mut errors) = session.run_early(&directives, today);
/// let (session, late_errors) = session.run_late(&directives, today);
/// errors.extend(late_errors);
/// errors.extend(session.finalize());
/// ```
///
/// The compile-time enforcement replaces the pre-#1236 runtime
/// `debug_assert!` + release-mode no-op for phase ordering.
///
/// # Example
///
/// ```
/// use rustledger_validate::{ValidationOptions, ValidationSession};
/// use rustledger_core::{Directive, naive_date};
///
/// let directives: Vec<Directive> = vec![];
/// let today = naive_date(2030, 1, 1).unwrap();
///
/// let session = ValidationSession::new(ValidationOptions::default());
/// let (session, mut errors) = session.run_early(&directives, today);
/// // ... booking and the regular plugins run here ...
/// let (session, late_errors) = session.run_late(&directives, today);
/// errors.extend(late_errors);
/// errors.extend(session.finalize());
/// ```
pub struct ValidationSession<P: SessionPhase = Pending> {
    state: LedgerState,
    _phase: std::marker::PhantomData<P>,
}

impl<P: SessionPhase> ValidationSession<P> {
    /// The per-`balance`-assertion computed results recorded during Late
    /// validation (`diff = computed − asserted`). Populated by the Late balance
    /// check; call after `run_late`/`run_late_spanned`. Lets consumers (the FFI
    /// `load` surface) render per-assertion pass/fail without re-deriving the
    /// balance — #1663.
    #[must_use]
    pub fn balance_actuals(&self) -> &[BalanceActual] {
        &self.state.balance_actuals
    }
}

impl ValidationSession<Pending> {
    /// Create a new session with the given validation options. The
    /// returned session is bound to the [`Pending`] marker; the only
    /// legal next step is [`run_early`](Self::run_early) (or its
    /// spanned variant).
    #[must_use]
    pub fn new(options: ValidationOptions) -> Self {
        Self {
            state: LedgerState::with_options(options),
            _phase: std::marker::PhantomData,
        }
    }

    /// Whether the phases read the `today` they are given: only the
    /// future-date check does, and only with
    /// [`ValidationOptions::warn_future_dates`]. When this is `false`, any
    /// date gives the same result.
    ///
    /// The local date costs a load of the system time zone, which walks the
    /// whole zoneinfo database (2.5M instructions, ~0.7% of `rledger check`
    /// on a 10k-transaction ledger), so a caller can skip it when it is not
    /// read.
    #[must_use]
    pub const fn reads_today(&self) -> bool {
        self.state.options.warn_future_dates
    }

    /// Run [`Phase::Early`] over a slice of raw [`Directive`]s.
    ///
    /// `Early` runs the structural checks that need the pre-booking shape
    /// and holds its judgment of each transaction's posting accounts in the
    /// session, for [`run_late`](ValidationSession::<EarlyDone>::run_late)
    /// to drop and [`finalize`](ValidationSession::<LateDone>::finalize) to
    /// report what late never saw (see [`Phase`]).
    ///
    /// Consumes the session and returns it bound to [`EarlyDone`]
    /// alongside the errors collected during the phase. The new phase
    /// marker prevents a second `run_early` call at compile time.
    #[must_use = "ValidationSession::run_early returns the next-phase session; dropping it loses the LedgerState built up during Early and any deferred state for Late/finalize"]
    pub fn run_early(
        self,
        directives: &[Directive],
        today: NaiveDate,
    ) -> (ValidationSession<EarlyDone>, Vec<ValidationError>) {
        self.run_phase_internal(directives, Phase::Early, today)
    }

    /// Variant of [`run_early`](Self::run_early) for
    /// `Spanned<Directive>` slices. Preserves source-location info on
    /// emitted errors.
    #[must_use = "ValidationSession::run_early_spanned returns the next-phase session; dropping it loses the LedgerState built up during Early and any deferred state for Late/finalize"]
    pub fn run_early_spanned(
        self,
        directives: &[Spanned<Directive>],
        today: NaiveDate,
    ) -> (ValidationSession<EarlyDone>, Vec<ValidationError>) {
        self.run_phase_internal(directives, Phase::Early, today)
    }

    /// Internal: run a validation phase and advance to [`EarlyDone`].
    ///
    /// Threads the underlying `LedgerState` from `Pending` into
    /// `EarlyDone` through the shared `validate_phase_inner` engine.
    /// The `phase` parameter is always [`Phase::Early`] here; it's
    /// passed through so `validate_phase_inner` can dispatch per-phase
    /// validator selection inside.
    fn run_phase_internal<D: ValidatableDirective>(
        mut self,
        directives: &[D],
        phase: Phase,
        today: NaiveDate,
    ) -> (ValidationSession<EarlyDone>, Vec<ValidationError>) {
        let errors = validate_phase_inner(directives, &mut self.state, phase, today);
        (
            ValidationSession {
                state: self.state,
                _phase: std::marker::PhantomData,
            },
            errors,
        )
    }
}

impl ValidationSession<EarlyDone> {
    /// Record that booking refused `transaction`, so [`finalize`] reports the
    /// posting account errors the early phase held for it.
    ///
    /// A caller that runs booking between the phases and sets aside the
    /// transactions it refuses (the loader, the LSP) calls this once per
    /// refused transaction, with the directive as early saw it. Late never
    /// sees those transactions, so without this their account errors would
    /// be lost. Every other transaction late does not see was deleted or
    /// replaced by a plugin, and its held errors are dropped, because
    /// beancount validates only what its plugins return (#2686).
    ///
    /// [`finalize`]: ValidationSession::<LateDone>::finalize
    pub fn note_refused_by_booking(&mut self, transaction: &Spanned<Directive>) {
        self.state
            .refused_by_booking
            .insert((transaction.file_id, transaction.span));
    }

    /// Hand the late phase what booking established about the stream it is
    /// about to validate ([`rustledger_booking::BookingRecord`]), so it reads
    /// that instead of recomputing it: the residuals booking found zero, and
    /// the inventory updates of the accounts it never reads (see
    /// `BookingReuse`). Output is the same either way.
    ///
    /// Only for the exact stream booking produced, passed to
    /// [`run_late`](Self::run_late) /
    /// [`run_late_spanned`](Self::run_late_spanned) unchanged: the loader
    /// calls this only when no regular plugin changed it. A record whose
    /// length is not the stream's is ignored. A caller that did not book
    /// the stream itself (the LSP, the FFI's standalone validation) does not
    /// call this.
    pub fn reuse_booking(&mut self, record: rustledger_booking::BookingRecord) {
        self.state.booking = Some(BookingReuse::new(record));
    }

    /// Run [`Phase::Late`] over a slice of raw [`Directive`]s.
    ///
    /// `Late` runs every account-dependent check, the currency
    /// constraints and the balance / inventory checks that need filled-in
    /// amounts. Must be called AFTER booking has run on the directive list
    /// and after the post-booking plugin pass, if any: it validates what
    /// the plugins produced (see [`Phase`]).
    ///
    /// Consumes the session and returns it bound to [`LateDone`]
    /// alongside the errors collected during the phase. The new phase
    /// marker prevents a second `run_late` call at compile time.
    #[must_use = "ValidationSession::run_late returns the next-phase session; dropping it discards the deferred E2003 unused-pad warnings that `finalize` would surface"]
    pub fn run_late(
        self,
        directives: &[Directive],
        today: NaiveDate,
    ) -> (ValidationSession<LateDone>, Vec<ValidationError>) {
        self.run_phase_internal(directives, Phase::Late, today)
    }

    /// Variant of [`run_late`](Self::run_late) for
    /// `Spanned<Directive>` slices. Preserves source-location info on
    /// emitted errors.
    #[must_use = "ValidationSession::run_late_spanned returns the next-phase session; dropping it discards the deferred E2003 unused-pad warnings that `finalize` would surface"]
    pub fn run_late_spanned(
        self,
        directives: &[Spanned<Directive>],
        today: NaiveDate,
    ) -> (ValidationSession<LateDone>, Vec<ValidationError>) {
        self.run_phase_internal(directives, Phase::Late, today)
    }

    /// Internal: run a validation phase and advance to [`LateDone`].
    /// See [`ValidationSession::<Pending>::run_phase_internal`] for the
    /// rationale on the inner-engine dispatch shape.
    fn run_phase_internal<D: ValidatableDirective>(
        mut self,
        directives: &[D],
        phase: Phase,
        today: NaiveDate,
    ) -> (ValidationSession<LateDone>, Vec<ValidationError>) {
        let errors = validate_phase_inner(directives, &mut self.state, phase, today);
        (
            ValidationSession {
                state: self.state,
                _phase: std::marker::PhantomData,
            },
            errors,
        )
    }
}

impl ValidationSession<LateDone> {
    /// Flush deferred end-of-validation checks. Currently emits unused
    /// pad warnings (E2003). Consumes the session because deferred
    /// state is per-session.
    ///
    /// Also reports the posting account errors the early phase held for a
    /// transaction booking refused, which the late phase never saw (the
    /// loader and the LSP keep those out of late and record them with
    /// [`note_refused_by_booking`]). The held errors of a transaction a
    /// plugin deleted or replaced are dropped (#2686). See
    /// `LedgerState::pending_posting_errors`.
    ///
    /// [`note_refused_by_booking`]: ValidationSession::<EarlyDone>::note_refused_by_booking
    #[must_use]
    pub fn finalize(mut self) -> Vec<ValidationError> {
        let mut errors = check_unused_pads(&self.state);
        let refused = &self.state.refused_by_booking;
        // Source order, so the output does not depend on hash order.
        let mut held: Vec<_> = self
            .state
            .pending_posting_errors
            .drain()
            .filter(|(key, _)| refused.contains(key))
            .collect();
        held.sort_by_key(|((file_id, span), _)| (*file_id, span.start(), span.end()));
        errors.extend(
            held.into_iter()
                .flat_map(|(_, pending)| pending.into_iter().map(|p| p.error)),
        );
        errors
    }
}

/// Report a `custom "budget"` directive that cannot be read.
///
/// Budget directives were previously parsed only inside `report budget`, so a
/// typo'd interval was invisible to `rledger check`, the LSP, BQL and the FFI —
/// the user's budget silently did not apply, and the one place that would have
/// said so was the one report they had not run. Post-processing owned by a
/// single consumer instead of the shared pipeline is a defect category this
/// repo has hit before.
///
/// The verdict comes from [`rustledger_budget::read_budget`], the same reader
/// the report uses, so the two cannot disagree about what a valid budget is.
///
/// A WARNING, not an error: `custom` is beancount's open extension point, and
/// another tool may legitimately use the name "budget" with a different payload.
/// Failing such a ledger outright would be rustledger claiming an extension
/// point it does not own.
fn validate_budget_custom(custom: &rustledger_core::Custom, errors: &mut Vec<ValidationError>) {
    // ONLY the confident class. A `custom "budget"` that does not have Fava's
    // positional shape is reported by `report budget` — where the user asked —
    // but not here, because `custom` is beancount's open extension point and
    // the name is not ours alone. Claiming it made `rledger check` warn on
    // beancount's own documented example and on two fixtures in this repo, both
    // of which Python accepts silently.
    let confident = match rustledger_budget::read_budget(custom) {
        rustledger_budget::BudgetRead::Invalid(e) => Some(e),
        // A budget that WAS read but had something dropped from it is equally
        // confident — the shape matched, so this is ours to report.
        rustledger_budget::BudgetRead::Read { note, .. } => note,
        rustledger_budget::BudgetRead::NotABudget => None,
    };
    if let Some(e) = confident {
        errors.push(ValidationError::new(
            ErrorCode::MalformedBudget,
            e.reason,
            custom.date,
        ));
    }
}

/// Validate the rledger-specific `precision` metadata key on a commodity directive.
///
/// Per #991, `precision: N` on a `commodity` directive sets a fixed display
/// precision for that currency. The loader silently ignores invalid values;
/// this validator is the channel that surfaces the problem to the user.
fn validate_commodity_precision_meta(comm: &Commodity, errors: &mut Vec<ValidationError>) {
    let Some(value) = comm.meta.get("precision") else {
        return;
    };
    if let Err(reason) = rustledger_core::parse_precision_meta(value) {
        errors.push(ValidationError::new(
            ErrorCode::InvalidPrecisionMetadata,
            format!(
                "invalid `precision` metadata on commodity {}: {reason}; this declaration is ignored — display precision falls back to `option \"display_precision\"` if set, otherwise to inference",
                comm.currency
            ),
            comm.date,
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::{
        Amount, Balance, Close, Document, MetaValue, NaiveDate, Note, Open, Pad, Posting,
        Transaction,
    };

    fn date(year: i32, month: u32, day: u32) -> NaiveDate {
        rustledger_core::naive_date(year, month, day).unwrap()
    }

    /// Default "today" for tests that don't otherwise care. Set in the
    /// past relative to most fixtures so the future-date warning
    /// doesn't fire unexpectedly.
    fn test_today() -> NaiveDate {
        date(2030, 1, 1)
    }

    /// Test-only convenience: run both phases through a fresh
    /// `ValidationSession` and return the combined error list.
    /// Mirrors the deleted public `validate()` shortcut. Kept inside
    /// `mod tests` so it stays out of the crate's public API.
    fn validate(directives: &[Directive]) -> Vec<ValidationError> {
        validate_with_options(directives, ValidationOptions::default())
    }

    /// Test-only convenience: same as [`validate`] but with caller-
    /// supplied [`ValidationOptions`].
    fn validate_with_options(
        directives: &[Directive],
        options: ValidationOptions,
    ) -> Vec<ValidationError> {
        validate_with_today(directives, options, test_today())
    }

    /// Test-only convenience: same as [`validate_with_options`] but with
    /// caller-supplied "today" date (covers tests that exercise
    /// future-date / date-ordering behavior).
    fn validate_with_today(
        directives: &[Directive],
        options: ValidationOptions,
        today: NaiveDate,
    ) -> Vec<ValidationError> {
        let session = ValidationSession::new(options);
        let (session, mut errors) = session.run_early(directives, today);
        let (session, late_errors) = session.run_late(directives, today);
        errors.extend(late_errors);
        errors.extend(session.finalize());
        errors
    }

    #[test]
    fn sum_account_subtree_matches_scan_and_excludes_prefix_siblings() {
        // Build inventories + the prefix index exactly as `validate_open` does.
        let mut state = LedgerState::default();
        let fixture = [
            ("Assets:Bank", dec!(10)),
            ("Assets:Bank:Checking", dec!(40)),
            ("Assets:Bank:Savings", dec!(5)),
            ("Assets:BankAlias", dec!(99)), // prefix sibling — must be excluded
            ("Assets:Other", dec!(7)),
        ];
        for (name, amt) in fixture {
            let acct = Account::from(name);
            let mut inv = Inventory::new();
            inv.add(rustledger_core::Position::simple(Amount::new(amt, "USD")))
                .expect("fixture fits in Decimal");
            state.inventories.insert(acct.clone(), inv);
            state.inventory_accounts.insert(acct);
        }

        let cur = Currency::from("USD");
        // The indexed sum must equal the unindexed core scan for every target.
        for name in [
            "Assets:Bank",
            "Assets:Bank:Checking",
            "Assets:BankAlias",
            "Assets:Other",
            "Assets:Missing",
        ] {
            let acct = Account::from(name);
            let indexed =
                sum_account_subtree(&state.inventories, &state.inventory_accounts, &acct, &cur);
            let scan =
                rustledger_core::sum_account_and_subaccounts(state.inventories.iter(), name, &cur)
                    .expect("fixture fits in Decimal");
            assert_eq!(indexed, scan, "indexed vs scan disagree for {name}");
        }

        // Parent sums itself + sub-accounts (10 + 40 + 5 = 55), NOT BankAlias.
        let bank = sum_account_subtree(
            &state.inventories,
            &state.inventory_accounts,
            &Account::from("Assets:Bank"),
            &cur,
        );
        assert_eq!(
            bank,
            dec!(55),
            "Assets:Bank must sum its subtree, excluding the Assets:BankAlias prefix sibling"
        );
    }

    #[test]
    fn test_validate_account_lifecycle() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Test")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(100), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-100), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);

        // Should have error: Income:Salary not opened
        assert!(errors
            .iter()
            .any(|e| e.code == ErrorCode::AccountNotOpen && e.message.contains("Income:Salary")));
    }

    /// #2514: a reference to an unopened account whose root is not one of
    /// the ledger's roots reports E1005 "Invalid account name" (the fix is an
    /// option renaming a root), not E1001 "never opened" (whose fix, an
    /// `open`, is rejected too). Beancount says `Invalid account name` here.
    /// Every kind of reference goes through the same check.
    #[test]
    fn unopened_account_with_unknown_root_is_an_invalid_name() {
        let bad = "Actifs:CCM:Courant";
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 2), "posting")
                    .with_synthesized_posting(Posting::new(bad, Amount::new(dec!(10), "EUR")))
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-10), "EUR"),
                    )),
            ),
            Directive::Pad(Pad::new(date(2024, 1, 3), bad, "Assets:Cash")),
            Directive::Pad(Pad::new(date(2024, 1, 3), "Assets:Cash", bad)),
            Directive::Balance(Balance::new(
                date(2024, 1, 4),
                bad,
                Amount::new(dec!(10), "EUR"),
            )),
            Directive::Note(Note::new(date(2024, 1, 5), bad, "hi")),
            Directive::Document(Document::new(date(2024, 1, 5), bad, "r.pdf")),
            Directive::Close(Close::new(date(2024, 1, 6), bad)),
        ];
        let errors = validate(&directives);
        let about_bad: Vec<&ValidationError> =
            errors.iter().filter(|e| e.message.contains(bad)).collect();
        assert!(
            about_bad
                .iter()
                .all(|e| e.code != ErrorCode::AccountNotOpen),
            "no E1001 for an invalid name: {about_bad:#?}"
        );
        let invalid: Vec<&ValidationError> = about_bad
            .iter()
            .copied()
            .filter(|e| e.code == ErrorCode::InvalidAccountName)
            .collect();
        // posting, pad target, pad source, balance, note, document, close.
        assert_eq!(invalid.len(), 7, "{errors:#?}");
        assert!(
            invalid[0].message.contains("name_income"),
            "the message names the option that renames a root: {}",
            invalid[0].message
        );
    }

    /// With the root renamed by an option, the same name is valid and an
    /// unopened reference is plain E1001 again; so is an unopened account
    /// under a default root.
    #[test]
    fn unopened_account_with_known_root_is_still_never_opened() {
        let txn = |account: &str| {
            Directive::Transaction(
                Transaction::new(date(2024, 1, 2), "posting")
                    .with_synthesized_posting(Posting::new(account, Amount::new(dec!(10), "EUR")))
                    .with_synthesized_posting(Posting::new(
                        "Equity:Open",
                        Amount::new(dec!(-10), "EUR"),
                    )),
            )
        };
        let renamed = ValidationOptions::default().with_account_types(
            ["Actifs", "Liabilities", "Equity", "Income", "Expenses"]
                .iter()
                .map(ToString::to_string)
                .collect(),
        );
        let errors = validate_with_options(
            &[
                Directive::Open(Open::new(date(2024, 1, 1), "Equity:Open")),
                txn("Actifs:CCM:Courant"),
            ],
            renamed,
        );
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::AccountNotOpen),
            "{errors:#?}"
        );
        assert!(
            errors
                .iter()
                .all(|e| e.code != ErrorCode::InvalidAccountName),
            "{errors:#?}"
        );

        let errors = validate(&[
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Open")),
            txn("Assets:Never"),
        ]);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::AccountNotOpen),
            "{errors:#?}"
        );
        assert!(
            errors
                .iter()
                .all(|e| e.code != ErrorCode::InvalidAccountName),
            "{errors:#?}"
        );
    }

    #[test]
    fn test_validate_account_used_before_open() {
        let directives = vec![
            Directive::Transaction(
                Transaction::new(date(2024, 1, 1), "Test")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(100), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-100), "USD"),
                    )),
            ),
            Directive::Open(Open::new(date(2024, 1, 15), "Assets:Bank")),
        ];

        let errors = validate(&directives);

        assert!(errors.iter().any(|e| e.code == ErrorCode::AccountNotOpen));
    }

    #[test]
    fn test_validate_account_used_after_close() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Close(Close::new(date(2024, 6, 1), "Assets:Bank")),
            Directive::Transaction(
                Transaction::new(date(2024, 7, 1), "Test")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-50), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(50), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);

        assert!(errors.iter().any(|e| e.code == ErrorCode::AccountClosed));
    }

    #[test]
    fn test_validate_balance_assertion() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(1000.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-1000.00), "USD"),
                    )),
            ),
            Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(dec!(1000.00), "USD"),
            )),
        ];

        let errors = validate(&directives);
        assert!(errors.is_empty(), "{errors:?}");
    }

    #[test]
    fn test_validate_balance_assertion_failed() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(1000.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-1000.00), "USD"),
                    )),
            ),
            Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(dec!(500.00), "USD"), // Wrong!
            )),
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceAssertionFailed)
        );
    }

    #[test]
    fn test_balance_actual_retains_source_identity() {
        let today = test_today();
        let file_id = 7_u16;
        let open = rustledger_core::Spanned::new(
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            rustledger_core::Span::new(0, 10),
        )
        .with_file_id(usize::from(file_id));
        let span = rustledger_core::Span::new(11, 40);
        let balance = rustledger_core::Spanned::new(
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(1), "USD"),
            )),
            span,
        )
        .with_file_id(usize::from(file_id));
        let directives = [open, balance];

        let (session, _) = ValidationSession::new(ValidationOptions::default())
            .run_early_spanned(&directives, today);
        let (session, errors) = session.run_late_spanned(&directives, today);

        assert!(
            errors
                .iter()
                .any(|error| error.code == ErrorCode::BalanceAssertionFailed)
        );
        assert_eq!(session.balance_actuals()[0].source, Some((file_id, span)));
    }

    /// #3239: without beancount's built-in plugins (raw mode) a balance is
    /// not compared, a pad neither pads nor is reported unused, and a
    /// document's file is not looked for; the accounts they name are still
    /// checked, and a duplicate balance assertion is still reported.
    #[test]
    fn test_validate_without_builtin_plugins_skips_their_checks() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 2), "Assets:Bank", "Equity:Opening")),
            Directive::Document(Document::new(
                date(2024, 1, 2),
                "Assets:Bank",
                "/nonexistent/statement.pdf",
            )),
            Directive::Balance(Balance::new(
                date(2024, 1, 3),
                "Assets:Bank",
                Amount::new(dec!(500.00), "USD"),
            )),
            Directive::Balance(Balance::new(
                date(2024, 1, 3),
                "Assets:Bank",
                Amount::new(dec!(600.00), "USD"),
            )),
            Directive::Balance(Balance::new(
                date(2024, 1, 4),
                "Assets:Unopened",
                Amount::new(dec!(1.00), "USD"),
            )),
        ];
        let codes = |builtin| {
            let options = ValidationOptions::default().with_builtin_plugins(builtin);
            let mut codes: Vec<&str> = validate_with_options(&directives, options)
                .iter()
                .map(|e| e.code.code())
                .collect();
            codes.sort_unstable();
            codes
        };
        assert_eq!(
            codes(rustledger_core::BuiltinPlugins::NONE),
            ["E1001", "E2006"]
        );
        let with = codes(rustledger_core::BuiltinPlugins::DEFAULT);
        for code in ["E1001", "E2001", "E2006", "E8001"] {
            assert!(with.contains(&code), "{code} in {with:?}");
        }
    }

    /// Test that balance assertions use inferred tolerance (matching Python beancount).
    ///
    /// Tolerance is derived from the balance assertion amount's precision, then multiplied by 2.
    /// See: <https://github.com/beancount/beancount/blob/master/beancount/ops/balance.py>
    /// Balance assertion with 2 decimal places: tolerance = 0.5 * 2 * 10^(-2) = 0.01.
    #[test]
    fn test_validate_balance_assertion_within_tolerance() {
        // Actual balance is 70.538, assertion is 70.53 (2 decimal places)
        // Tolerance is derived from balance assertion: 0.5 * 2 * 10^(-2) = 0.01
        // Difference is 0.008, which is less than tolerance (0.01)
        // This should PASS (matching Python beancount behavior from issue #251)
        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Bank").with_currencies(vec!["ABC".into()]),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Misc")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(70.538), "ABC"), // 3 decimal places in transaction
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Misc",
                        Amount::new(dec!(-70.538), "ABC"),
                    )),
            ),
            Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(dec!(70.53), "ABC"), // 2 decimal places → tolerance = 0.01, diff = 0.008 < 0.01
            )),
        ];

        let errors = validate(&directives);
        assert!(
            errors.is_empty(),
            "Balance within tolerance should pass: {errors:?}"
        );
    }

    /// Test that balance assertions fail when exceeding tolerance.
    #[test]
    fn test_validate_balance_assertion_exceeds_tolerance() {
        // Actual balance is 70.538, assertion is 70.53 with explicit precision
        // Balance assertion has 2 decimal places: tolerance = 0.5 * 2 * 10^(-2) = 0.01
        // Difference is 0.012, which exceeds tolerance
        // This should FAIL
        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Bank").with_currencies(vec!["ABC".into()]),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Misc")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(70.542), "ABC"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Misc",
                        Amount::new(dec!(-70.542), "ABC"),
                    )),
            ),
            Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(dec!(70.53), "ABC"), // 2 decimal places → tolerance = 0.01, diff = 0.012 > 0.01
            )),
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceAssertionFailed),
            "Balance exceeding tolerance should fail"
        );
    }

    #[test]
    fn test_validate_unbalanced_transaction() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Unbalanced")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-50.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(40.00), "USD"),
                    )), // Missing $10
            ),
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::TransactionUnbalanced)
        );
    }

    #[test]
    fn test_validate_currency_not_allowed() {
        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Bank").with_currencies(vec!["USD".into()]),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Test")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(100.00), "EUR"),
                    )) // EUR not allowed!
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-100.00), "EUR"),
                    )),
            ),
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::CurrencyNotAllowed)
        );
    }

    #[test]
    fn test_validate_balance_wrong_currency() {
        // #1668: a balance asserted in a currency the account doesn't allow is
        // flagged with a dedicated diagnostic (not only "Balance failed").
        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Cash").with_currencies(vec!["USD".into()]),
            ),
            Directive::Balance(Balance::new(
                date(2024, 3, 1),
                "Assets:Cash",
                Amount::new(dec!(100), "EUR"),
            )),
        ];
        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::CurrencyNotAllowed
                    && e.message.contains("for Balance directive")),
            "balance in a non-allowed currency should be flagged (#1668); got: {:?}",
            errors.iter().map(|e| &e.message).collect::<Vec<_>>()
        );
    }

    #[test]
    fn test_validate_balance_currency_allowed_when_unconstrained() {
        // An account opened without a currency constraint allows any balance
        // currency — no false positive (#1668).
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            Directive::Balance(Balance::new(
                date(2024, 3, 1),
                "Assets:Cash",
                Amount::new(dec!(0), "EUR"),
            )),
        ];
        let errors = validate(&directives);
        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::CurrencyNotAllowed),
            "unconstrained account must not flag balance currency (#1668); got: {:?}",
            errors.iter().map(|e| &e.message).collect::<Vec<_>>()
        );
    }

    #[test]
    fn test_validate_future_date_warning() {
        // Anchor "today" so this test isn't time-dependent. The
        // directive is 30 days after the anchor — unambiguously in
        // the future from `today`'s perspective.
        let today = date(2024, 1, 1);
        let future_date = today.checked_add(jiff::ToSpan::days(30)).unwrap();

        let directives = vec![Directive::Open(Open {
            date: future_date,
            account: "Assets:Bank".into(),
            currencies: vec![],
            booking: None,
            meta: Default::default(),
        })];

        // Without warn_future_dates option, no warnings
        let errors = validate_with_today(&directives, ValidationOptions::default(), today);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::FutureDate),
            "Should not warn about future dates by default"
        );

        // With warn_future_dates option, should warn
        let options = ValidationOptions::default().with_warn_future_dates(true);
        let errors = validate_with_today(&directives, options, today);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::FutureDate),
            "Should warn about future dates when enabled"
        );
    }

    /// An entry dated `today` is not in the future; the day after is
    /// (v0.25 mutation audit: `date > today` read as `>=` went unnoticed).
    #[test]
    fn test_validate_future_date_warning_starts_the_day_after_today() {
        let today = date(2024, 1, 1);
        let open = |d| {
            vec![Directive::Open(Open {
                date: d,
                account: "Assets:Bank".into(),
                currencies: vec![],
                booking: None,
                meta: Default::default(),
            })]
        };
        let options = || ValidationOptions::default().with_warn_future_dates(true);
        let future = |d| {
            validate_with_today(&open(d), options(), today)
                .iter()
                .any(|e| e.code == ErrorCode::FutureDate)
        };
        assert!(!future(today), "today is not in the future");
        assert!(future(date(2024, 1, 2)), "tomorrow is");
    }

    /// `validate_with_today` is the LSP-friendly entry point that
    /// accepts the "today" date as a parameter instead of calling
    /// `jiff::ZonedDateTime::now()` internally. Verify it threads the parameter
    /// through correctly: with `today` set BEFORE the directive's date,
    /// the directive is in the future relative to `today`; with `today`
    /// set AFTER, the directive is in the past.
    #[test]
    fn test_validate_with_today_threads_today_parameter() {
        let directives = vec![Directive::Open(Open {
            date: date(2024, 6, 15),
            account: "Assets:Bank".into(),
            currencies: vec![],
            booking: None,
            meta: Default::default(),
        })];
        let options = ValidationOptions::default().with_warn_future_dates(true);

        // today = 2024-01-01 → directive at 2024-06-15 is in the future
        let errors = validate_with_today(&directives, options.clone(), date(2024, 1, 1));
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::FutureDate),
            "with today=2024-01-01 the 2024-06-15 directive must trigger a FutureDate warning"
        );

        // today = 2025-01-01 → directive at 2024-06-15 is in the past
        let errors = validate_with_today(&directives, options, date(2025, 1, 1));
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::FutureDate),
            "with today=2025-01-01 the 2024-06-15 directive must not trigger a FutureDate warning"
        );
    }

    /// `reads_today` is what lets the loader skip loading the system time
    /// zone: when it says `false`, the result must not depend on `today`.
    #[test]
    fn test_reads_today_false_means_today_is_not_read() {
        let directives = vec![Directive::Open(Open {
            date: date(2024, 6, 15),
            account: "Assets:Bank".into(),
            currencies: vec![],
            booking: None,
            meta: Default::default(),
        })];
        let quiet = ValidationOptions::default();
        assert!(!ValidationSession::new(quiet.clone()).reads_today());
        assert!(ValidationSession::new(quiet.clone().with_warn_future_dates(true)).reads_today());
        let render = |errors: Vec<ValidationError>| format!("{errors:?}");
        let before = render(validate_with_today(
            &directives,
            quiet.clone(),
            date(2024, 1, 1),
        ));
        for today in [date(2025, 1, 1), NaiveDate::MIN, NaiveDate::MAX] {
            assert_eq!(
                render(validate_with_today(&directives, quiet.clone(), today)),
                before
            );
        }
    }

    #[test]
    fn test_validate_document_not_found() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: "/nonexistent/path/to/document.pdf".to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
        ];

        // With default options (check_documents: true), should error
        let errors = validate(&directives);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::DocumentNotFound),
            "Should check documents by default"
        );

        // With check_documents disabled, should not error
        let options = ValidationOptions::default().with_check_documents(false);
        let errors = validate_with_options(&directives, options);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::DocumentNotFound),
            "Should not report missing document when disabled"
        );
    }

    /// #3621: the file is looked for where `document_exists` says, not on
    /// the process's disk, and the resolved path is what it is asked.
    #[test]
    fn test_validate_document_exists_asks_the_injected_filesystem() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: "docs/stmt.pdf".to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
        ];
        let asked = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let on = |answer: bool| {
            let asked = std::sync::Arc::clone(&asked);
            ValidationOptions::default()
                .with_document_base("books")
                .with_document_exists(DocumentExists::new(move |p| {
                    asked.lock().unwrap().push(p.to_path_buf());
                    answer
                }))
        };

        // Not on this disk, but the filesystem has it.
        let errors = validate_with_options(&directives, on(true));
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::DocumentNotFound),
            "{errors:?}"
        );
        assert_eq!(
            *asked.lock().unwrap(),
            vec![std::path::Path::new("books").join("docs/stmt.pdf")]
        );

        let errors = validate_with_options(&directives, on(false));
        assert_eq!(
            errors
                .iter()
                .filter(|e| e.code == ErrorCode::DocumentNotFound)
                .count(),
            1,
            "{errors:?}"
        );
    }

    #[test]
    fn test_validate_document_account_not_open() {
        let directives = vec![Directive::Document(Document {
            date: date(2024, 1, 15),
            account: "Assets:Unknown".into(),
            path: "receipt.pdf".to_string(),
            tags: Default::default(),
            links: Default::default(),
            meta: Default::default(),
        })];

        let errors = validate(&directives);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::AccountNotOpen),
            "Should error for document on unopened account"
        );
    }

    #[test]
    fn test_validate_document_relative_path_against_document_base() {
        // Use a unique filename so the CWD fallback (no base set) doesn't
        // pick up a same-named file in the test runner's working directory.
        let filename = "rustledger_test_889_relative_receipt.pdf";
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join(filename), "test").unwrap();

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: filename.to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
        ];

        // No base: resolved against the CWD, where it does not exist.
        let errors = validate(&directives);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::DocumentNotFound),
            "Should error when no base is set"
        );

        let options = ValidationOptions::default().with_document_base(dir.path());
        let errors = validate_with_options(&directives, options);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::DocumentNotFound),
            "Should find document against document_base: {errors:?}"
        );
    }

    /// #2650: a relative path with no source file to resolve against is
    /// reported missing; the process's working directory is never consulted,
    /// even when the file is sitting right there.
    #[test]
    fn test_validate_document_relative_path_ignores_the_working_directory() {
        let filename = "rustledger_test_2650_cwd_only.pdf";
        let in_cwd = std::env::current_dir().unwrap().join(filename);
        std::fs::write(&in_cwd, "x").unwrap();
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: filename.to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
        ];
        let errors = validate(&directives);
        std::fs::remove_file(&in_cwd).unwrap();
        let err = errors
            .iter()
            .find(|e| e.code == ErrorCode::DocumentNotFound)
            .expect("a file only in the working directory is not found");
        assert_eq!(
            err.context.as_deref(),
            Some("relative path, and no source file to resolve it against")
        );
    }

    /// #2650's hint path: relative when the two share a directory below the
    /// filesystem root, absolute when only the root is shared.
    #[cfg(unix)]
    #[test]
    fn test_document_hint_relative_from() {
        use std::path::Path;
        assert_eq!(
            relative_from(
                Path::new("/home/u/books"),
                Path::new("/home/u/books/documents/x.pdf")
            ),
            "documents/x.pdf"
        );
        assert_eq!(
            relative_from(
                Path::new("/home/u/books/2024"),
                Path::new("/home/u/receipts/x.pdf")
            ),
            "../../receipts/x.pdf"
        );
        assert_eq!(
            relative_from(Path::new("/home/u/books"), Path::new("/srv/receipts/x.pdf")),
            "/srv/receipts/x.pdf"
        );
    }

    #[test]
    fn test_validate_document_relative_path_not_found_names_resolved_path() {
        let filename = "rustledger_test_889_nonexistent.pdf";
        let dir = tempfile::tempdir().unwrap();

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: filename.to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
        ];

        let options = ValidationOptions::default().with_document_base(dir.path());
        let errors = validate_with_options(&directives, options);
        let err = errors
            .iter()
            .find(|e| e.code == ErrorCode::DocumentNotFound)
            .expect("missing file must be reported");
        let expected = format!("resolved path: {}", dir.path().join(filename).display());
        assert_eq!(err.context.as_deref(), Some(expected.as_str()));
    }

    #[test]
    fn test_validate_document_absolute_path_ignores_document_base() {
        let filename = "rustledger_test_889_absolute_receipt.pdf";
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join(filename), "test").unwrap();

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: dir.path().join(filename).display().to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
        ];

        let options = ValidationOptions::default().with_document_base("/nonexistent/path");
        let errors = validate_with_options(&directives, options);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::DocumentNotFound),
            "Absolute path should work even with a wrong document_base: {errors:?}"
        );
    }

    /// Regression test for the parallel `Path::exists()` pre-pass.
    /// Constructs enough Document directives (mix of found + missing)
    /// to cross `PARALLEL_DOC_EXISTS_THRESHOLD` and confirms that:
    ///
    /// 1. The found documents validate without `DocumentNotFound`.
    /// 2. The missing documents still report `DocumentNotFound`.
    /// 3. The error-context "resolved path: ..." message survives the
    ///    cache-routed code path.
    #[test]
    fn test_validate_document_parallel_batch_check() {
        let dir = tempfile::tempdir().unwrap();
        let doc_subdir = dir.path().join("docs");
        std::fs::create_dir_all(&doc_subdir).unwrap();

        // PARALLEL_DOC_EXISTS_THRESHOLD = 64. Generate 100 documents:
        // even-numbered exist, odd-numbered don't.
        let mut directives: Vec<Directive> =
            vec![Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank"))];
        for i in 0..100 {
            let filename = format!("receipt_{i}.pdf");
            if i % 2 == 0 {
                std::fs::write(doc_subdir.join(&filename), "x").unwrap();
            }
            directives.push(Directive::Document(Document {
                date: date(2024, 1, 15),
                account: "Assets:Bank".into(),
                path: filename,
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }));
        }

        let options = ValidationOptions::default().with_document_base(doc_subdir);
        let errors = validate_with_options(&directives, options);

        let not_found_count = errors
            .iter()
            .filter(|e| e.code == ErrorCode::DocumentNotFound)
            .count();
        assert_eq!(
            not_found_count, 50,
            "exactly 50 of 100 documents should error as not-found"
        );

        // Spot-check that the error context names the resolved path (it is
        // rebuilt from the options, independently of the cache).
        let example = errors
            .iter()
            .find(|e| e.code == ErrorCode::DocumentNotFound)
            .expect("should have at least one not-found error");
        assert!(
            example
                .context
                .as_deref()
                .is_some_and(|c| c.starts_with("resolved path: ")),
            "error context should name the resolved path, got: {:?}",
            example.context
        );
    }

    #[test]
    fn test_error_code_is_warning() {
        assert!(!ErrorCode::AccountNotOpen.is_warning());
        assert!(!ErrorCode::DocumentNotFound.is_warning());
        assert!(ErrorCode::FutureDate.is_warning());
    }

    #[test]
    fn test_validate_pad_basic() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(1000.00), "USD"),
            )),
        ];

        let errors = validate(&directives);
        // Should have no errors - pad should satisfy the balance
        assert!(errors.is_empty(), "Pad should satisfy balance: {errors:?}");
    }

    #[test]
    fn test_validate_pad_with_existing_balance() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            // Add some initial transactions
            Directive::Transaction(
                Transaction::new(date(2024, 1, 5), "Initial deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(500.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-500.00), "USD"),
                    )),
            ),
            // Pad to reach the target balance
            Directive::Pad(Pad::new(date(2024, 1, 10), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 1, 15),
                "Assets:Bank",
                Amount::new(dec!(1000.00), "USD"), // Need to add 500 more
            )),
        ];

        let errors = validate(&directives);
        // Should have no errors - pad should add the missing 500
        assert!(
            errors.is_empty(),
            "Pad should add missing amount: {errors:?}"
        );
    }

    #[test]
    fn test_validate_pad_account_not_open() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            // Assets:Bank not opened
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::AccountNotOpen && e.message.contains("Assets:Bank")),
            "Should error for pad on unopened account"
        );
    }

    #[test]
    fn test_validate_pad_source_not_open() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            // Equity:Opening not opened
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
        ];

        let errors = validate(&directives);
        assert!(
            errors.iter().any(
                |e| e.code == ErrorCode::AccountNotOpen && e.message.contains("Equity:Opening")
            ),
            "Should error for pad with unopened source account"
        );
    }

    #[test]
    fn test_validate_pad_negative_adjustment() {
        // Test that pad can reduce a balance too
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            // Add more than needed
            Directive::Transaction(
                Transaction::new(date(2024, 1, 5), "Big deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(2000.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-2000.00), "USD"),
                    )),
            ),
            // Pad to reach a lower target
            Directive::Pad(Pad::new(date(2024, 1, 10), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 1, 15),
                "Assets:Bank",
                Amount::new(dec!(1000.00), "USD"), // Need to remove 1000
            )),
        ];

        let errors = validate(&directives);
        assert!(
            errors.is_empty(),
            "Pad should handle negative adjustment: {errors:?}"
        );
    }

    #[test]
    fn test_validate_insufficient_units() {
        use rustledger_core::CostSpec;

        let cost_spec = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(150) })
            .with_currency("USD");

        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Stock").with_booking("STRICT".to_string()),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            // Buy 10 shares
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                            .with_cost(cost_spec.clone()),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-1500), "USD"),
                    )),
            ),
            // Try to sell 15 shares (more than we have)
            Directive::Transaction(
                Transaction::new(date(2024, 6, 1), "Sell too many")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(-15), "AAPL"))
                            .with_cost(cost_spec),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(2250), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::InsufficientUnits),
            "Should error for insufficient units: {errors:?}"
        );
    }

    #[test]
    fn test_validate_no_matching_lot() {
        use rustledger_core::CostSpec;

        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Stock").with_booking("STRICT".to_string()),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            // Buy at $150
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(150),
                                })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-1500), "USD"),
                    )),
            ),
            // Try to sell at $160 (no lot at this price)
            Directive::Transaction(
                Transaction::new(date(2024, 6, 1), "Sell at wrong price")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL")).with_cost(
                            CostSpec::empty()
                                .with_number(rustledger_core::CostNumber::PerUnit {
                                    value: dec!(160),
                                })
                                .with_currency("USD"),
                        ),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(800), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::NoMatchingLot),
            "Should error for no matching lot: {errors:?}"
        );
    }

    #[test]
    fn test_validate_reports_a_partial_sale_matching_two_dated_lots() {
        // #2097. Two lots at the same price bought on different days; the
        // sale names only the price, so it matches both. STRICT reports it
        // rather than silently draining the older one — whichever lot
        // survives carries its own acquisition date, and that drives the
        // short/long split in `report capgains`.
        //
        // This test previously asserted the opposite, on the stated grounds
        // that "in Python beancount ... STRICT mode falls back to FIFO order
        // rather than erroring". Beancount's `booking_method_STRICT` has no
        // such branch, and 3.2.3 reports `Ambiguous matches` on this ledger.
        use rustledger_core::CostSpec;

        let cost_spec = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(150) })
            .with_currency("USD");

        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Stock").with_booking("STRICT".to_string()),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            // Buy at $150 on Jan 15
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Buy lot 1")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                            .with_cost(cost_spec.clone().with_date(date(2024, 1, 15))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-1500), "USD"),
                    )),
            ),
            // Buy again at $150 on Feb 15 (creates second lot at same price)
            Directive::Transaction(
                Transaction::new(date(2024, 2, 15), "Buy lot 2")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                            .with_cost(cost_spec.clone().with_date(date(2024, 2, 15))),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-1500), "USD"),
                    )),
            ),
            // Sell naming only the price, so it matches both lots.
            Directive::Transaction(
                Transaction::new(date(2024, 6, 1), "Sell matching two lots")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                            .with_cost(cost_spec),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(750), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);
        let ambiguous = errors
            .iter()
            .filter(|e| e.code == ErrorCode::AmbiguousLotMatch)
            .count();
        assert_eq!(
            ambiguous, 1,
            "a sale naming only the price matches both dated lots and must be \
             reported, not resolved silently: {errors:?}"
        );
    }

    #[test]
    fn test_validate_successful_booking() {
        use rustledger_core::CostSpec;

        let cost_spec = CostSpec::empty()
            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(150) })
            .with_currency("USD");

        let directives = vec![
            Directive::Open(
                Open::new(date(2024, 1, 1), "Assets:Stock").with_booking("FIFO".to_string()),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            // Buy 10 shares
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Buy")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
                            .with_cost(cost_spec.clone()),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(-1500), "USD"),
                    )),
            ),
            // Sell 5 shares (should succeed with FIFO)
            Directive::Transaction(
                Transaction::new(date(2024, 6, 1), "Sell")
                    .with_synthesized_posting(
                        Posting::new("Assets:Stock", Amount::new(dec!(-5), "AAPL"))
                            .with_cost(cost_spec),
                    )
                    .with_synthesized_posting(Posting::new(
                        "Assets:Cash",
                        Amount::new(dec!(750), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);
        // Filter out any balance errors (we're testing booking only)
        let booking_errors: Vec<_> = errors
            .iter()
            .filter(|e| {
                matches!(
                    e.code,
                    ErrorCode::InsufficientUnits
                        | ErrorCode::NoMatchingLot
                        | ErrorCode::AmbiguousLotMatch
                )
            })
            .collect();
        assert!(
            booking_errors.is_empty(),
            "Should have no booking errors: {booking_errors:?}"
        );
    }

    #[test]
    fn test_validate_account_already_open() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 6, 1), "Assets:Bank")), // Duplicate!
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::AccountAlreadyOpen),
            "Should error for duplicate open: {errors:?}"
        );
    }

    #[test]
    fn test_validate_account_close_not_empty() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(100.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-100.00), "USD"),
                    )),
            ),
            Directive::Close(Close::new(date(2024, 12, 31), "Assets:Bank")), // Still has 100 USD
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::AccountCloseNotEmpty),
            "Should warn for closing account with balance: {errors:?}"
        );
    }

    #[test]
    fn test_validate_no_postings_allowed() {
        // Python beancount allows transactions with no postings (metadata-only).
        // We match this behavior.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Transaction(Transaction::new(date(2024, 1, 15), "Empty")),
        ];

        let errors = validate(&directives);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::NoPostings),
            "Should NOT error for transaction with no postings: {errors:?}"
        );
    }

    #[test]
    fn test_validate_single_posting() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Single").with_synthesized_posting(
                    Posting::new("Assets:Bank", Amount::new(dec!(100.00), "USD")),
                ),
            ),
        ];

        let errors = validate(&directives);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::SinglePosting),
            "Should warn for transaction with single posting: {errors:?}"
        );
        // Check it's a warning not error
        assert!(ErrorCode::SinglePosting.is_warning());
    }

    #[test]
    fn test_validate_single_posting_zero_cost_no_warning() {
        // A transaction with a single posting that has {0 USD} cost should not
        // warn about single posting — the counterpart was removed during
        // zero-cost interpolation.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Stock")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Grant").with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(100), "AAPL")).with_cost(
                        rustledger_core::CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(0) })
                            .with_currency("USD"),
                    ),
                ),
            ),
        ];

        let errors = validate(&directives);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::SinglePosting),
            "Should NOT warn for zero-cost single posting: {errors:?}"
        );
    }

    #[test]
    fn test_validate_single_posting_nonzero_cost_still_warns() {
        // A single posting with a NON-zero cost should still warn
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Stock")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Buy").with_synthesized_posting(
                    Posting::new("Assets:Stock", Amount::new(dec!(100), "AAPL")).with_cost(
                        rustledger_core::CostSpec::empty()
                            .with_number(rustledger_core::CostNumber::PerUnit { value: dec!(150) })
                            .with_currency("USD"),
                    ),
                ),
            ),
        ];

        let errors = validate(&directives);
        assert!(
            errors.iter().any(|e| e.code == ErrorCode::SinglePosting),
            "Should warn for single posting with non-zero cost: {errors:?}"
        );
    }

    #[test]
    fn test_validate_pad_without_balance() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
            // No balance assertion follows!
        ];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::PadWithoutBalance),
            "Should error for pad without subsequent balance: {errors:?}"
        );
    }

    /// The dates of the unused pads (E2003) in `errors`.
    fn unused_pad_dates(errors: &[ValidationError]) -> Vec<NaiveDate> {
        errors
            .iter()
            .filter(|e| e.code == ErrorCode::PadWithoutBalance)
            .map(|e| e.date)
            .collect()
    }

    #[test]
    fn test_validate_multiple_pads_for_balance() {
        // Two pads before one balance: the balance uses the later one, and
        // the earlier one is an unused pad, as beancount reports it (E2004,
        // which flagged the pair, was removed in 0.25.0, #2896).
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 2), "Assets:Bank", "Equity:Opening")), // Second pad!
            Directive::Balance(Balance::new(
                date(2024, 1, 3),
                "Assets:Bank",
                Amount::new(dec!(1000.00), "USD"),
            )),
        ];

        let errors = validate(&directives);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(unused_pad_dates(&errors), [date(2024, 1, 1)], "{errors:?}");
    }

    #[test]
    fn test_superseded_pad_after_prior_balance_consumed_a_pad() {
        // A pad that served an earlier balance is not unused; of the two
        // later pads before the next balance, only the earlier is.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(100.00), "USD"),
            )),
            Directive::Pad(Pad::new(date(2024, 2, 1), "Assets:Bank", "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 2, 2), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 2, 3),
                "Assets:Bank",
                Amount::new(dec!(200.00), "USD"),
            )),
        ];

        let errors = validate(&directives);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(unused_pad_dates(&errors), [date(2024, 2, 1)], "{errors:?}");
    }

    #[test]
    fn test_pad_serves_multi_currency_balances_on_same_day() {
        // A single Pad must remain available to subsequent Balance
        // assertions in DIFFERENT currencies on the same target
        // account. Pre-#1116 the `any(used)` clause kept the pad
        // visible after the first currency consumed it. The retain
        // change in 05fcba8b broke this by dropping the pad as soon
        // as the first currency was padded.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 1), "Assets:Bank", "Equity:Opening")),
            // Two balances on the same day, different currencies.
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(100.00), "USD"),
            )),
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(50.00), "EUR"),
            )),
        ];

        let errors = validate(&directives);
        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceAssertionFailed),
            "pad should serve both USD and EUR; got {errors:?}"
        );
        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::PadWithoutBalance),
            "pad serves at least one balance; should not be E2003; got {errors:?}"
        );
    }

    #[test]
    fn test_same_day_pad_does_not_apply_to_same_day_balance() {
        // Python beancount semantics: a Pad on date D only takes
        // effect for the NEXT Balance dated strictly after D. So a
        // same-day Pad+Balance leaves the Balance unpadded (regular
        // assertion runs) AND the Pad orphaned (E2003).
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Pad(Pad::new(date(2024, 1, 2), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(100.00), "USD"),
            )),
        ];

        let errors = validate(&directives);
        // The pad is ignored, so the balance assertion runs against
        // the unpadded inventory (0 USD) and fails against the
        // asserted 100 USD.
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceAssertionFailed),
            "same-day pad should NOT apply; balance fails on bare inventory; got {errors:?}"
        );
        // The pad never serves a balance, so E2003 fires.
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::PadWithoutBalance),
            "same-day pad never consumed; expected E2003; got {errors:?}"
        );
    }

    #[test]
    fn test_future_pad_does_not_apply_to_earlier_balance() {
        // The date-filter in `validate_balance_late` must prevent a
        // later-dated Pad from being silently consumed by an earlier
        // Balance — a regression that would surface as the wrong
        // source account being debited. Regression test for commit
        // 83369fd8.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2024, 1, 2),
                "Assets:Bank",
                Amount::new(dec!(0.00), "USD"),
            )),
            Directive::Pad(Pad::new(date(2024, 6, 1), "Assets:Bank", "Equity:Opening")),
        ];

        let errors = validate(&directives);
        // The future pad must NOT consume the earlier balance; balance
        // asserts 0 USD against an empty inventory, which matches.
        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceAssertionFailed),
            "future pad should not influence earlier balance; got {errors:?}"
        );
        // The pad never gets used, so E2003 fires.
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::PadWithoutBalance),
            "future-dated pad without subsequent balance should fire E2003; got {errors:?}"
        );
    }

    #[test]
    fn test_error_severity() {
        // Errors
        assert_eq!(ErrorCode::AccountNotOpen.severity(), Severity::Error);
        assert_eq!(ErrorCode::TransactionUnbalanced.severity(), Severity::Error);
        assert_eq!(ErrorCode::NoMatchingLot.severity(), Severity::Error);

        // Warnings
        assert_eq!(ErrorCode::FutureDate.severity(), Severity::Warning);
        assert_eq!(ErrorCode::SinglePosting.severity(), Severity::Warning);
        assert_eq!(
            ErrorCode::AccountCloseNotEmpty.severity(),
            Severity::Warning
        );

        // Info
    }

    #[test]
    fn test_validate_invalid_account_name() {
        // Test invalid root type
        let directives = vec![Directive::Open(Open::new(date(2024, 1, 1), "Invalid:Bank"))];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::InvalidAccountName),
            "Should error for invalid account root: {errors:?}"
        );
    }

    #[test]
    fn test_validate_account_lowercase_component() {
        // Test lowercase component (must start with uppercase or digit)
        let directives = vec![Directive::Open(Open::new(date(2024, 1, 1), "Assets:bank"))];

        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::InvalidAccountName),
            "Should error for lowercase component: {errors:?}"
        );
    }

    #[test]
    fn test_validate_valid_account_names() {
        // Valid account names should not error
        let valid_names = [
            "Assets:Bank",
            "Assets:Bank:Checking",
            "Liabilities:CreditCard",
            "Equity:Opening-Balances",
            "Income:Salary2024",
            "Expenses:Food:Restaurant",
            "Assets:401k",     // Component starting with digit
            "Assets:沪深300",  // CJK characters
            "Assets:Café",     // Non-ASCII letter (é)
            "Assets:日本銀行", // Full non-ASCII component
            "Assets:Капитал",  // Cyrillic sub-account
        ];

        for name in valid_names {
            let directives = vec![Directive::Open(Open::new(date(2024, 1, 1), name))];

            let errors = validate(&directives);
            let name_errors: Vec<_> = errors
                .iter()
                .filter(|e| e.code == ErrorCode::InvalidAccountName)
                .collect();
            assert!(
                name_errors.is_empty(),
                "Should accept valid account name '{name}': {name_errors:?}"
            );
        }
    }

    // =========================================================================
    // Error code coverage tests (spring 2026 audit)
    // =========================================================================

    #[test]
    fn test_e2002_balance_exceeds_explicit_tolerance() {
        // E2002: When a balance directive specifies an explicit tolerance and the
        // actual balance exceeds it, we should get BalanceToleranceExceeded.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(1000.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-1000.00), "USD"),
                    )),
            ),
            // Balance assertion with explicit tolerance of 0.01,
            // but actual is 1000.00 vs expected 999.00 (difference = 1.00)
            Directive::Balance(
                Balance::new(
                    date(2024, 1, 16),
                    "Assets:Bank",
                    Amount::new(dec!(999.00), "USD"),
                )
                .with_tolerance(dec!(0.01)),
            ),
        ];

        let errors = validate(&directives);

        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceToleranceExceeded),
            "Expected E2002 BalanceToleranceExceeded, got: {errors:?}"
        );
    }

    #[test]
    fn test_e2002_balance_within_explicit_tolerance_passes() {
        // When within explicit tolerance, no error should be raised
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Income:Salary")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(1000.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-1000.00), "USD"),
                    )),
            ),
            // Balance assertion with tolerance of 5.00, difference is only 1.00
            Directive::Balance(
                Balance::new(
                    date(2024, 1, 16),
                    "Assets:Bank",
                    Amount::new(dec!(999.00), "USD"),
                )
                .with_tolerance(dec!(5.00)),
            ),
        ];

        let errors = validate(&directives);

        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::BalanceToleranceExceeded
                    || e.code == ErrorCode::BalanceAssertionFailed),
            "Expected no balance errors, got: {errors:?}"
        );
    }

    /// `Assets:Bank` and `Equity:Opening` opened, then one deposit into
    /// `Assets:Bank` per `(number, currency)` on 2024-01-15, for the
    /// balance-difference tests (#3497).
    fn bank_holding(postings: &[(rust_decimal::Decimal, &str)]) -> Vec<Directive> {
        let mut directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
        ];
        for (number, currency) in postings {
            directives.push(Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Deposit")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(*number, *currency),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Equity:Opening",
                        Amount::new(-*number, *currency),
                    )),
            ));
        }
        directives
    }

    /// The code and message of each balance error, in order.
    fn balance_messages(directives: &[Directive]) -> Vec<(ErrorCode, String)> {
        validate(directives)
            .into_iter()
            .filter(|e| {
                matches!(
                    e.code,
                    ErrorCode::BalanceAssertionFailed | ErrorCode::BalanceToleranceExceeded
                )
            })
            .map(|e| (e.code, e.message))
            .collect()
    }

    #[test]
    fn test_validate_balance_failed_says_too_little() {
        // beancount: "... (5000.00 too little)": the difference at the larger
        // scale of the two numbers, as Python's Decimal subtraction gives it.
        let mut directives = bank_holding(&[(dec!(145000), "USD")]);
        directives.push(Directive::Balance(Balance::new(
            date(2024, 1, 16),
            "Assets:Bank",
            Amount::new(dec!(150000.00), "USD"),
        )));
        assert_eq!(
            balance_messages(&directives),
            [(
                ErrorCode::BalanceAssertionFailed,
                "Balance failed for Assets:Bank: expected 150000.00 USD, got 145000 USD \
                 (5000.00 USD too little)"
                    .to_string()
            )]
        );
    }

    #[test]
    fn test_validate_balance_failed_says_too_much() {
        let mut directives = bank_holding(&[(dec!(145000.00), "USD")]);
        directives.push(Directive::Balance(Balance::new(
            date(2024, 1, 16),
            "Assets:Bank",
            Amount::new(dec!(140000), "USD"),
        )));
        assert_eq!(
            balance_messages(&directives),
            [(
                ErrorCode::BalanceAssertionFailed,
                "Balance failed for Assets:Bank: expected 140000 USD, got 145000.00 USD \
                 (5000.00 USD too much)"
                    .to_string()
            )]
        );
    }

    #[test]
    fn test_validate_balance_failed_negative_balance_difference() {
        // A negative balance: the difference is the distance between the two,
        // never negative, and the direction says which side is larger.
        let mut directives = bank_holding(&[(dec!(-200.5), "USD")]);
        for asserted in [dec!(100), dec!(-300.50)] {
            directives.push(Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(asserted, "USD"),
            )));
        }
        assert_eq!(
            balance_messages(&directives),
            [
                (
                    ErrorCode::BalanceAssertionFailed,
                    "Balance failed for Assets:Bank: expected 100 USD, got -200.5 USD \
                     (300.5 USD too little)"
                        .to_string()
                ),
                (
                    ErrorCode::BalanceAssertionFailed,
                    "Balance failed for Assets:Bank: expected -300.50 USD, got -200.5 USD \
                     (100.00 USD too much)"
                        .to_string()
                ),
            ]
        );
    }

    #[test]
    fn test_validate_balance_tolerance_exceeded_says_too_little() {
        let mut directives = bank_holding(&[(dec!(145000.00), "USD")]);
        directives.push(Directive::Balance(
            Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(dec!(145000.10), "USD"),
            )
            .with_tolerance(dec!(0.05)),
        ));
        assert_eq!(
            balance_messages(&directives),
            [(
                ErrorCode::BalanceToleranceExceeded,
                "Balance exceeds explicit tolerance for Assets:Bank: expected 145000.10 USD \
                 ~ 0.05, got 145000.00 USD (0.10 USD too little)"
                    .to_string()
            )]
        );
    }

    #[test]
    fn test_validate_balance_failed_multi_currency_difference() {
        // Each currency is compared on its own: the USD holding does not enter
        // the EUR difference, and a currency never posted is measured from 0.
        let mut directives = bank_holding(&[(dec!(10), "USD"), (dec!(7.25), "EUR")]);
        for (number, currency) in [(dec!(10), "USD"), (dec!(7), "EUR"), (dec!(3), "CHF")] {
            directives.push(Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(number, currency),
            )));
        }
        assert_eq!(
            balance_messages(&directives),
            [
                (
                    ErrorCode::BalanceAssertionFailed,
                    "Balance failed for Assets:Bank: expected 7 EUR, got 7.25 EUR \
                     (0.25 EUR too much)"
                        .to_string()
                ),
                (
                    ErrorCode::BalanceAssertionFailed,
                    "Balance failed for Assets:Bank: expected 3 CHF, got 0 CHF \
                     (3 CHF too little)"
                        .to_string()
                ),
            ]
        );
    }

    #[test]
    fn test_e5001_undeclared_currency() {
        // E5001: When require_commodities=true, using a currency without a
        // commodity directive should raise UndeclaredCurrency.
        use rustledger_core::Commodity;

        let directives = vec![
            Directive::Commodity(Commodity::new(date(2024, 1, 1), "USD")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Lunch")
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(20.00), "EUR"), // EUR not declared
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-20.00), "EUR"),
                    )),
            ),
        ];

        let options = ValidationOptions::default().with_require_commodities(true);
        let errors = validate_with_options(&directives, options);

        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::UndeclaredCurrency),
            "Expected E5001 UndeclaredCurrency for EUR, got: {errors:?}"
        );
    }

    #[test]
    fn test_e5001_declared_currency_passes() {
        // When the currency is declared, no E5001 error
        use rustledger_core::Commodity;

        let directives = vec![
            Directive::Commodity(Commodity::new(date(2024, 1, 1), "USD")),
            Directive::Commodity(Commodity::new(date(2024, 1, 1), "EUR")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Lunch")
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(20.00), "EUR"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-20.00), "EUR"),
                    )),
            ),
        ];

        let options = ValidationOptions::default().with_require_commodities(true);
        let errors = validate_with_options(&directives, options);

        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::UndeclaredCurrency),
            "Expected no E5001 errors, got: {errors:?}"
        );
    }

    #[test]
    fn test_e5001_not_raised_without_require_commodities() {
        // Without require_commodities=true, undeclared currencies are fine
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Lunch")
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(20.00), "XYZ"), // Totally made up
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-20.00), "XYZ"),
                    )),
            ),
        ];

        let errors = validate(&directives);

        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::UndeclaredCurrency),
            "Should not raise E5001 without require_commodities, got: {errors:?}"
        );
    }

    #[test]
    fn test_e3002_multiple_missing_amounts() {
        // E3002: Multiple postings with missing amounts is ambiguous
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Drinks")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Lunch")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-50.00), "USD"),
                    ))
                    // Two postings with no amount — ambiguous interpolation
                    .with_synthesized_posting(Posting {
                        account: "Expenses:Food".into(),
                        units: None,
                        cost: None,
                        price: None,
                        flag: None,
                        meta: Default::default(),
                        comments: rustledger_core::PostingComments::new(),
                        booking: Default::default(),
                        solved: rustledger_core::SolvedNumbers::NONE,
                    })
                    .with_synthesized_posting(Posting {
                        account: "Expenses:Drinks".into(),
                        units: None,
                        cost: None,
                        price: None,
                        flag: None,
                        meta: Default::default(),
                        comments: rustledger_core::PostingComments::new(),
                        booking: Default::default(),
                        solved: rustledger_core::SolvedNumbers::NONE,
                    }),
            ),
        ];

        let errors = validate(&directives);

        assert!(
            errors
                .iter()
                .any(|e| e.code == ErrorCode::MultipleInterpolation),
            "Expected E3002 MultipleInterpolation, got: {errors:?}"
        );
    }

    #[test]
    fn test_e3002_single_missing_amount_ok() {
        // A single missing amount is fine (can be interpolated)
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Lunch")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(-50.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting {
                        account: "Expenses:Food".into(),
                        units: None,
                        cost: None,
                        price: None,
                        flag: None,
                        meta: Default::default(),
                        comments: rustledger_core::PostingComments::new(),
                        booking: Default::default(),
                        solved: rustledger_core::SolvedNumbers::NONE,
                    }),
            ),
        ];

        let errors = validate(&directives);

        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::MultipleInterpolation),
            "Should not raise E3002 with single missing amount, got: {errors:?}"
        );
    }

    /// #1914: two elided postings in DIFFERENT currency groups are fine —
    /// interpolation solves one unknown per group, so they never compete.
    /// This block used to build a per-currency map and then sum across it,
    /// rejecting the pair outright.
    #[test]
    fn test_e3002_two_missing_in_different_currencies_ok() {
        let elided = |account: &str, currency: &str| Posting {
            account: account.into(),
            units: Some(rustledger_core::IncompleteAmount::CurrencyOnly(
                currency.into(),
            )),
            cost: None,
            price: None,
            flag: None,
            meta: Default::default(),
            comments: rustledger_core::PostingComments::new(),
            booking: Default::default(),
            solved: rustledger_core::SolvedNumbers::NONE,
        };

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:A")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:B")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:C")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:D")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Two currencies")
                    .with_synthesized_posting(elided("Assets:A", "USD"))
                    .with_synthesized_posting(elided("Assets:B", "EUR"))
                    .with_synthesized_posting(Posting::new(
                        "Assets:C",
                        Amount::new(dec!(-600.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Assets:D",
                        Amount::new(dec!(-50.00), "EUR"),
                    )),
            ),
        ];

        let errors = validate(&directives);

        assert!(
            !errors
                .iter()
                .any(|e| e.code == ErrorCode::MultipleInterpolation),
            "USD and EUR unknowns do not compete; got: {errors:?}"
        );
    }

    /// The same shape in ONE currency is still ambiguous, so the rule did not
    /// simply get weaker.
    #[test]
    fn test_e3002_two_missing_in_same_currency_still_rejected() {
        let elided = |account: &str, currency: &str| Posting {
            account: account.into(),
            units: Some(rustledger_core::IncompleteAmount::CurrencyOnly(
                currency.into(),
            )),
            cost: None,
            price: None,
            flag: None,
            meta: Default::default(),
            comments: rustledger_core::PostingComments::new(),
            booking: Default::default(),
            solved: rustledger_core::SolvedNumbers::NONE,
        };

        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:A")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:B")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:C")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "One currency")
                    .with_synthesized_posting(elided("Assets:A", "USD"))
                    .with_synthesized_posting(elided("Assets:B", "USD"))
                    .with_synthesized_posting(Posting::new(
                        "Assets:C",
                        Amount::new(dec!(-600.00), "USD"),
                    )),
            ),
        ];

        let errors = validate(&directives);

        let e3002: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::MultipleInterpolation)
            .collect();
        assert_eq!(e3002.len(), 1, "still ambiguous, got: {errors:?}");
        assert!(
            e3002[0].message.contains("USD"),
            "the message should name the contested currency, got: {}",
            e3002[0].message
        );
    }

    #[test]
    fn test_e7001_unknown_option() {
        // E7001: import_option_warnings converts loader warnings to validation errors
        let state = LedgerState::new();
        let mut errors = Vec::new();

        state.import_option_warnings(&[("E7001", "Invalid option \"bogus_option\"")], &mut errors);

        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].code, ErrorCode::UnknownOption);
        assert!(errors[0].message.contains("bogus_option"));
    }

    #[test]
    fn test_e7002_invalid_option_value() {
        let state = LedgerState::new();
        let mut errors = Vec::new();

        state.import_option_warnings(
            &[("E7002", "Invalid leaf account name: 'not-valid'")],
            &mut errors,
        );

        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].code, ErrorCode::InvalidOptionValue);
    }

    #[test]
    fn test_e7003_duplicate_option() {
        let state = LedgerState::new();
        let mut errors = Vec::new();

        state.import_option_warnings(
            &[("E7003", "Option \"title\" can only be specified once")],
            &mut errors,
        );

        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].code, ErrorCode::DuplicateOption);
    }

    // ----- E5003: invalid `precision` metadata on commodity (issue #991) ----

    fn commodity_with_precision(value: MetaValue) -> Directive {
        let mut meta = rustledger_core::Metadata::default();
        meta.insert("precision", value);
        Directive::Commodity(
            rustledger_core::Commodity::new(date(2024, 1, 1), "USD").with_meta(meta),
        )
    }

    #[test]
    fn precision_meta_valid_integer_emits_no_warning() {
        let directives = vec![commodity_with_precision(MetaValue::Number(dec!(2)))];
        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .all(|e| e.code != ErrorCode::InvalidPrecisionMetadata),
            "valid precision must not produce a warning, got: {errors:?}"
        );
    }

    #[test]
    fn precision_meta_zero_is_valid() {
        let directives = vec![commodity_with_precision(MetaValue::Number(dec!(0)))];
        let errors = validate(&directives);
        assert!(
            errors
                .iter()
                .all(|e| e.code != ErrorCode::InvalidPrecisionMetadata)
        );
    }

    #[test]
    fn precision_meta_negative_emits_e5003() {
        let directives = vec![commodity_with_precision(MetaValue::Number(dec!(-1)))];
        let errors = validate(&directives);
        let warnings: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::InvalidPrecisionMetadata)
            .collect();
        assert_eq!(warnings.len(), 1, "expected one E5003");
        assert_eq!(warnings[0].code.severity(), Severity::Warning);
        assert!(warnings[0].message.contains("non-negative"));
    }

    #[test]
    fn precision_meta_non_integer_emits_e5003() {
        let directives = vec![commodity_with_precision(MetaValue::Number(dec!(2.5)))];
        let errors = validate(&directives);
        let warnings: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::InvalidPrecisionMetadata)
            .collect();
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains("integer"));
    }

    #[test]
    fn precision_meta_string_value_emits_e5003() {
        let directives = vec![commodity_with_precision(MetaValue::String("abc".into()))];
        let errors = validate(&directives);
        let warnings: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::InvalidPrecisionMetadata)
            .collect();
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains("string"));
    }

    #[test]
    fn precision_meta_out_of_u32_range_emits_e5003() {
        // 2^33 — too big for u32.
        let directives = vec![commodity_with_precision(MetaValue::Number(dec!(
            8589934592
        )))];
        let errors = validate(&directives);
        let warnings: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::InvalidPrecisionMetadata)
            .collect();
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains("exceeds"));
    }

    #[test]
    fn precision_meta_valid_then_invalid_same_currency_warns_only_once() {
        // Two commodity directives for USD: first valid (2), second invalid
        // (-1). The validator must surface the bad one as E5003 even though
        // the loader pins the earlier valid override. This pairs with the
        // loader-side test `precision_metadata_valid_then_invalid_keeps_first`.
        let directives = vec![
            commodity_with_precision(MetaValue::Number(dec!(2))),
            commodity_with_precision(MetaValue::Number(dec!(-1))),
        ];
        let warnings: Vec<_> = validate(&directives)
            .into_iter()
            .filter(|e| e.code == ErrorCode::InvalidPrecisionMetadata)
            .collect();
        assert_eq!(
            warnings.len(),
            1,
            "exactly one E5003 expected (only the invalid declaration)"
        );
        assert!(warnings[0].message.contains("non-negative"));
    }

    #[test]
    fn precision_meta_e5003_is_warning_severity() {
        // Pin the severity classification — InvalidPrecisionMetadata must be
        // a warning (loading does not fail). Used by CLI / LSP renderers to
        // pick the right color and exit code.
        assert_eq!(
            ErrorCode::InvalidPrecisionMetadata.severity(),
            Severity::Warning
        );
        assert_eq!(ErrorCode::InvalidPrecisionMetadata.code(), "E5003");
    }

    // ─── Phase-split (refs #1115) ────────────────────────────────────────

    // ─── What crosses the booking / plugin boundary (#2648, #2651) ───────
    //
    // The loader runs early on the pre-booking stream and late on what
    // booking and the regular plugins produced. These tests hand the two
    // phases DIFFERENT lists, as the loader does, with real source spans
    // (the held posting errors are keyed by them).

    /// A spanned directive at `start`, in file 0.
    fn at(start: usize, d: Directive) -> Spanned<Directive> {
        Spanned::new(d, rustledger_parser::Span::new(start, start + 50)).with_file_id(0)
    }

    /// A posting with its own source span, in file 0.
    fn posting_at(start: usize, p: Posting) -> rustledger_core::Spanned<Posting> {
        rustledger_core::Spanned::new(p, rustledger_core::Span::new(start, start + 9))
            .with_file_id(0)
    }

    /// The early walk finds exactly the same on several threads as on one
    /// (`FastPath::ParallelValidation`): the same errors in the same order,
    /// and the same held judgments, on a stream long enough to be split,
    /// with future dates, ambiguous elisions, and postings to accounts
    /// never opened, not yet open, and closed.
    #[test]
    fn test_early_walk_parallel_matches_sequential() {
        let today = date(2024, 6, 1);
        let fresh = || {
            let mut state = LedgerState::default();
            state.options.warn_future_dates = true;
            for k in 0..40u32 {
                if k % 3 == 0 {
                    continue; // never opened
                }
                let open = Open::new(date(2024, 1, 1 + k % 20), format!("Assets:A{k}").as_str());
                let closed = (k % 7 == 0).then(|| date(2024, 3, 1));
                state
                    .early_accounts
                    .insert(open.account.clone(), (open.date, closed));
            }
            state
        };
        let n = 3 * PARALLEL_VALIDATION_THRESHOLD;
        let stream: Vec<Spanned<Directive>> = (0..n)
            .map(|i| {
                let k = u32::try_from(i).expect("small");
                let day = date(2024, 1 + k % 7, 1 + k % 28);
                let a = format!("Assets:A{}", i % 40);
                let b = format!("Assets:A{}", (i * 7 + 3) % 40);
                let first = if i % 5 == 0 {
                    Posting::auto(a.as_str())
                } else {
                    Posting::new(a.as_str(), Amount::new(dec!(1), "USD"))
                };
                let txn = Transaction::new(day, "t")
                    .with_posting(posting_at(100 * i + 10, first))
                    .with_posting(posting_at(100 * i + 30, Posting::auto(b.as_str())));
                at(100 * i, Directive::Transaction(txn))
            })
            .collect();
        let keyed: Vec<(usize, usize, &Spanned<Directive>)> =
            stream.iter().enumerate().map(|(i, d)| (i, i, d)).collect();
        let run = |parallel: bool| {
            let mut state = fresh();
            let mut errors = Vec::new();
            early_walk(&keyed, &mut state, today, 1, parallel, &mut errors);
            let mut held: Vec<_> = state.pending_posting_errors.into_iter().collect();
            held.sort_by_key(|((file, span), _)| (*file, span.start(), span.end()));
            (
                errors.len(),
                held.len(),
                format!("{errors:?}"),
                format!("{held:?}"),
            )
        };
        let sequential = run(false);
        let parallel = run(true);
        assert!(sequential.0 > 0 && sequential.1 > 0, "{sequential:?}");
        assert_eq!(parallel, sequential);
    }

    /// Early on `early`, late on `late`, then finalize — the loader's shape.
    fn across(early: &[Spanned<Directive>], late: &[Spanned<Directive>]) -> Vec<ValidationError> {
        let session = ValidationSession::new(ValidationOptions::default());
        let (session, mut errors) = session.run_early_spanned(early, test_today());
        let (session, late_errors) = session.run_late_spanned(late, test_today());
        errors.extend(late_errors);
        errors.extend(session.finalize());
        errors
    }

    /// #2998: E3002 is on the posting beancount 3.2.3 reports it on (the last
    /// of several fully elided postings), not on the transaction; a posting
    /// with no source location leaves it on the transaction.
    #[test]
    fn e3002_is_on_the_posting_beancount_names() {
        let opens = ["Assets:A", "Assets:B", "Assets:C"]
            .map(|a| at(0, Directive::Open(Open::new(date(2024, 1, 1), a))));
        let txn = at(
            100,
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "x")
                    .with_posting(posting_at(
                        110,
                        Posting::new("Assets:A", Amount::new(dec!(1), "USD")),
                    ))
                    .with_posting(posting_at(130, Posting::auto("Assets:B")))
                    .with_posting(posting_at(150, Posting::auto("Assets:C"))),
            ),
        );
        let early: Vec<_> = opens.iter().cloned().chain([txn]).collect();
        let errors = across(&early, &opens);
        let e3002: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::MultipleInterpolation)
            .collect();
        assert_eq!(e3002.len(), 1, "{errors:?}");
        assert_eq!(
            e3002[0].span,
            Some(rustledger_parser::Span::new(150, 159)),
            "on the last elided posting: {errors:?}"
        );

        let synthesized = at(
            100,
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "x")
                    .with_synthesized_posting(Posting::new("Assets:A", Amount::new(dec!(1), "USD")))
                    .with_synthesized_posting(Posting::auto("Assets:B"))
                    .with_synthesized_posting(Posting::auto("Assets:C")),
            ),
        );
        let early: Vec<_> = opens.iter().cloned().chain([synthesized]).collect();
        let errors = across(&early, &opens);
        let e3002: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::MultipleInterpolation)
            .collect();
        assert_eq!(e3002.len(), 1, "{errors:?}");
        assert_eq!(
            e3002[0].span,
            Some(rustledger_parser::Span::new(100, 150)),
            "on the transaction: {errors:?}"
        );
    }

    /// #2998 drift guard. The LSP, WASM and FFI leave out a booking failure
    /// that [`rustledger_booking::BookingError::restates_ambiguous_elision`]
    /// beside their own validation, without looking for the E3002 (the
    /// loader looks). That is sound only while the validator reports exactly
    /// one E3002 whenever `ambiguous_elision` holds, and places it where
    /// `AmbiguousElision::located_posting` says. Pinned here on every shape
    /// the restatement rule covers, so a change to either side trips it.
    #[test]
    fn e3002_agrees_with_ambiguous_elision_wherever_booking_defers_to_it() {
        use rustledger_booking::BookingError;
        use rustledger_core::IncompleteAmount;
        let accounts = ["Assets:A", "Assets:B", "Assets:C", "Assets:D"];
        let opens = accounts.map(|a| at(0, Directive::Open(Open::new(date(2024, 1, 1), a))));
        let usd = |a: &str, n| Posting::new(a, Amount::new(n, "USD"));
        let eur = |a: &str, n| Posting::new(a, Amount::new(n, "EUR"));
        let ccy = |a: &str, c: &str| {
            Posting::with_incomplete(a, IncompleteAmount::CurrencyOnly(c.into()))
        };
        let shapes: Vec<Vec<Posting>> = vec![
            // Two fully elided postings.
            vec![Posting::auto("Assets:A"), Posting::auto("Assets:B")],
            vec![
                usd("Assets:A", dec!(1)),
                Posting::auto("Assets:B"),
                Posting::auto("Assets:C"),
            ],
            // One currency group with two unknowns.
            vec![
                usd("Assets:A", dec!(1)),
                ccy("Assets:B", "USD"),
                ccy("Assets:C", "USD"),
            ],
            // A fully elided posting beside another unknown.
            vec![
                usd("Assets:A", dec!(1)),
                ccy("Assets:B", "USD"),
                Posting::auto("Assets:C"),
            ],
            // Two currencies, one crowded.
            vec![
                usd("Assets:A", dec!(1)),
                eur("Assets:B", dec!(1)),
                ccy("Assets:C", "EUR"),
                ccy("Assets:D", "EUR"),
            ],
            // Not ambiguous: one elided posting, and none.
            vec![usd("Assets:A", dec!(1)), Posting::auto("Assets:B")],
            vec![usd("Assets:A", dec!(1)), usd("Assets:B", dec!(-1))],
        ];
        let mut ambiguous = 0;
        for postings in shapes {
            let mut txn = Transaction::new(date(2024, 1, 15), "x");
            for (i, p) in postings.into_iter().enumerate() {
                txn = txn.with_posting(posting_at(110 + 20 * i, p));
            }
            let ambiguity = rustledger_booking::ambiguous_elision(&txn);
            let restated = rustledger_booking::interpolate(&txn)
                .err()
                .is_some_and(|e| BookingError::Interpolation(e).restates_ambiguous_elision(&txn));
            let early: Vec<_> = opens
                .iter()
                .cloned()
                .chain([at(100, Directive::Transaction(txn.clone()))])
                .collect();
            let errors = across(&early, &opens);
            let e3002: Vec<_> = errors
                .iter()
                .filter(|e| e.code == ErrorCode::MultipleInterpolation)
                .collect();
            assert_eq!(
                e3002.len(),
                usize::from(ambiguity.is_some()),
                "{txn:?}: {errors:?}"
            );
            assert!(
                !restated || ambiguity.is_some(),
                "restated without E3002: {txn:?}"
            );
            if let Some(ambiguity) = ambiguity {
                ambiguous += 1;
                let expected = ambiguity
                    .located_posting(&txn)
                    .map_or(rustledger_parser::Span::new(100, 150), |p| {
                        rustledger_parser::Span::new(p.span.start(), p.span.end())
                    });
                assert_eq!(e3002[0].span, Some(expected), "{txn:?}");
            }
        }
        assert_eq!(ambiguous, 5, "every ambiguous shape was judged ambiguous");
    }

    /// [`across`], with booking having refused `refused` (each one is in
    /// `early` and not in `late`, as the loader sets refused transactions
    /// aside).
    fn across_refusing(
        early: &[Spanned<Directive>],
        refused: &[Spanned<Directive>],
        late: &[Spanned<Directive>],
    ) -> Vec<ValidationError> {
        let session = ValidationSession::new(ValidationOptions::default());
        let (mut session, mut errors) = session.run_early_spanned(early, test_today());
        for transaction in refused {
            session.note_refused_by_booking(transaction);
        }
        let (session, late_errors) = session.run_late_spanned(late, test_today());
        errors.extend(late_errors);
        errors.extend(session.finalize());
        errors
    }

    /// #2686: a transaction late never sees was either refused by booking or
    /// deleted (or replaced) by a regular plugin. Only a refused one keeps
    /// its account errors; beancount validates only what the plugins
    /// return, so a deleted one is not reported.
    #[test]
    fn held_errors_are_reported_only_for_transactions_booking_refused() {
        let open = at(
            0,
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
        );
        let txn = at(
            100,
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "x")
                    .with_posting(posting_at(
                        110,
                        Posting::new("Assets:Bank", Amount::new(dec!(-5), "USD")),
                    ))
                    .with_posting(posting_at(
                        130,
                        Posting::new("Expenses:NeverOpened", Amount::new(dec!(5), "USD")),
                    )),
            ),
        );
        let early = [open.clone(), txn.clone()];
        let late = [open];

        // A plugin deleted it.
        let deleted = across(&early, &late);
        assert_eq!(
            count(&deleted, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            0,
            "a plugin-deleted transaction is not reported: {deleted:?}"
        );

        // Booking refused it.
        let refused = across_refusing(&early, std::slice::from_ref(&txn), &late);
        assert_eq!(
            count(&refused, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "a refused transaction keeps its account error: {refused:?}"
        );
        let e = refused
            .iter()
            .find(|e| e.code == ErrorCode::AccountNotOpen)
            .expect("reported");
        assert_eq!(
            (e.span, e.file_id),
            (Some(txn.span), Some(0)),
            "at the refused transaction"
        );

        // Recording a refusal never reports one late saw: late judged it and
        // dropped its held errors, so it is reported once, by late.
        let seen = across_refusing(&early, std::slice::from_ref(&txn), &early);
        assert_eq!(
            count(&seen, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "{seen:?}"
        );
    }

    fn count(errors: &[ValidationError], code: ErrorCode, needle: &str) -> usize {
        errors
            .iter()
            .filter(|e| e.code == code && e.message.contains(needle))
            .count()
    }

    /// The rustledger#877 strictness deviation from Python beancount: an
    /// elided posting to an unopened account that booking DROPS (a
    /// zero-value interpolation) is reported, even though late never sees
    /// it. Early holds the error; late finds the posting gone and reports it.
    #[test]
    fn elided_posting_dropped_by_booking_is_still_reported() {
        let bank = posting_at(
            110,
            Posting::new("Assets:Bank", Amount::new(dec!(0.00), "USD")),
        );
        let elided = posting_at(130, Posting::auto("Expenses:NeverOpened"));
        let open = at(
            0,
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
        );
        let raw = Transaction::new(date(2024, 1, 15), "Zero to unopened")
            .with_posting(bank.clone())
            .with_posting(elided);
        // Booking interpolated the elided leg to zero and dropped it.
        let booked = Transaction::new(date(2024, 1, 15), "Zero to unopened").with_posting(bank);
        let errors = across(
            &[open.clone(), at(100, Directive::Transaction(raw))],
            &[open, at(100, Directive::Transaction(booked))],
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "a dropped elided posting to an unopened account is reported once: {errors:?}"
        );
        let e = errors
            .iter()
            .find(|e| e.code == ErrorCode::AccountNotOpen)
            .expect("reported");
        assert_eq!(
            (e.span, e.file_id),
            (Some(rustledger_parser::Span::new(100, 150)), Some(0)),
            "the held error keeps the transaction's location"
        );
    }

    /// The #877 case also covers a posting written as a bare currency
    /// (`Expenses:X  USD`): booking interpolates its number and drops it
    /// when that is zero, exactly like a fully elided one.
    #[test]
    fn currency_only_posting_dropped_by_booking_is_still_reported() {
        let bank = posting_at(
            110,
            Posting::new("Assets:Bank", Amount::new(dec!(0.00), "USD")),
        );
        let currency_only = posting_at(
            130,
            Posting::with_incomplete(
                "Expenses:NeverOpened",
                rustledger_core::IncompleteAmount::CurrencyOnly("USD".into()),
            ),
        );
        let open = at(
            0,
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
        );
        let raw = Transaction::new(date(2024, 1, 15), "x")
            .with_posting(bank.clone())
            .with_posting(currency_only);
        let booked = Transaction::new(date(2024, 1, 15), "x").with_posting(bank);
        let errors = across(
            &[open.clone(), at(100, Directive::Transaction(raw))],
            &[open, at(100, Directive::Transaction(booked))],
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "{errors:?}"
        );
    }

    /// The Python plugin bridge does not carry posting spans, so after a
    /// Python plugin every posting is synthesized. A dropped elided posting
    /// is still reported (its account is gone too), and one that survived
    /// is reported once, by late, not a second time from the held error.
    #[test]
    fn held_errors_survive_a_plugin_that_drops_posting_identity() {
        let open = at(
            0,
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
        );
        let raw = |amount| {
            Transaction::new(date(2024, 1, 15), "x")
                .with_posting(posting_at(
                    110,
                    Posting::new("Assets:Bank", Amount::new(amount, "USD")),
                ))
                .with_posting(posting_at(130, Posting::auto("Expenses:NeverOpened")))
        };
        // Dropped by booking (zero), then round-tripped through Python.
        let dropped = Transaction::new(date(2024, 1, 15), "x")
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(0), "USD")));
        let errors = across(
            &[open.clone(), at(100, Directive::Transaction(raw(dec!(0))))],
            &[open.clone(), at(100, Directive::Transaction(dropped))],
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "dropped: {errors:?}"
        );
        // Survived booking (non-zero), then round-tripped through Python.
        let survived = Transaction::new(date(2024, 1, 15), "x")
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(-5), "USD")))
            .with_synthesized_posting(Posting::new(
                "Expenses:NeverOpened",
                Amount::new(dec!(5), "USD"),
            ));
        let errors = across(
            &[open.clone(), at(100, Directive::Transaction(raw(dec!(-5))))],
            &[open, at(100, Directive::Transaction(survived))],
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "survived: {errors:?}"
        );
    }

    /// A posting a regular plugin renamed (same source identity, new
    /// account) is judged under its new name: no error for the old one,
    /// whether the posting was written or elided (#2648).
    #[test]
    fn posting_renamed_by_a_plugin_is_judged_under_its_new_name() {
        let opens = [
            at(
                0,
                Directive::Open(Open::new(date(2024, 1, 1), "Assets:Money")),
            ),
            at(
                60,
                Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            ),
        ];
        let equity = posting_at(
            110,
            Posting::new("Equity:Opening", Amount::new(dec!(-100), "USD")),
        );
        for elided in [false, true] {
            let cash = if elided {
                Posting::auto("Assets:Cash")
            } else {
                Posting::new("Assets:Cash", Amount::new(dec!(100), "USD"))
            };
            let raw = Transaction::new(date(2024, 1, 15), "x")
                .with_posting(equity.clone())
                .with_posting(posting_at(130, cash));
            // Booked, then renamed by the plugin: same posting identity.
            let renamed = Transaction::new(date(2024, 1, 15), "x")
                .with_posting(equity.clone())
                .with_posting(posting_at(
                    130,
                    Posting::new("Assets:Money", Amount::new(dec!(100), "USD")),
                ));
            let mut early = opens.to_vec();
            early.push(at(100, Directive::Transaction(raw)));
            let mut late = opens.to_vec();
            late.push(at(100, Directive::Transaction(renamed)));
            let errors = across(&early, &late);
            assert!(
                errors.is_empty(),
                "renamed posting (elided: {elided}) must be clean: {errors:?}"
            );
        }
    }

    /// A transaction booking refused never reaches late (the loader and the
    /// LSP set it aside), so its postings' account errors are reported from
    /// what early held: an unopened account and a posting after a close.
    /// Before the held errors, the unopened account went unreported (early
    /// deferred it to a late that never saw the transaction).
    #[test]
    fn transaction_booking_refused_keeps_its_account_errors() {
        let opens = [
            at(
                0,
                Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            ),
            at(
                60,
                Directive::Close(Close::new(date(2024, 1, 10), "Assets:Bank")),
            ),
            at(
                300,
                Directive::Open(Open::new(date(2024, 2, 1), "Assets:Later")),
            ),
        ];
        let failed = Transaction::new(date(2024, 1, 15), "refused")
            .with_posting(posting_at(
                110,
                Posting::new("Assets:Bank", Amount::new(dec!(-5), "USD")),
            ))
            .with_posting(posting_at(
                130,
                Posting::new("Expenses:NeverOpened", Amount::new(dec!(5), "USD")),
            ))
            .with_posting(posting_at(
                150,
                Posting::new("Assets:Later", Amount::new(dec!(0), "USD")),
            ));
        let refused = at(100, Directive::Transaction(failed));
        let mut early = opens.to_vec();
        early.push(refused.clone());
        let errors = across_refusing(&early, &[refused], &opens);
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Expenses:NeverOpened"),
            1,
            "{errors:?}"
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountClosed, "Assets:Bank"),
            1,
            "{errors:?}"
        );
        // Judged against the whole ledger's opens, like late: an account
        // opened after the posting is "not opened until", not "never opened".
        assert_eq!(
            count(
                &errors,
                ErrorCode::AccountNotOpen,
                "Account Assets:Later is inactive on 2024-01-15 (not opened until 2024-02-01)"
            ),
            1,
            "{errors:?}"
        );
        assert_eq!(errors.len(), 3, "{errors:?}");
    }

    /// Two `open`s a plugin renamed onto one account are a duplicate open,
    /// and a `pad`/`balance`/`close` it renamed is judged under the new
    /// name (#2648): late registers opens and closes from the post-plugin
    /// stream, not early from the pre-plugin one.
    #[test]
    fn plugin_renamed_opens_and_closes_are_validated_after_the_plugin() {
        let early = [
            at(
                0,
                Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Groceries")),
            ),
            at(
                60,
                Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Dining")),
            ),
            at(
                120,
                Directive::Close(Close::new(date(2024, 6, 1), "Expenses:Groceries")),
            ),
        ];
        let late = [
            at(
                0,
                Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Dining")),
            ),
            at(
                60,
                Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Dining")),
            ),
            at(
                120,
                Directive::Close(Close::new(date(2024, 6, 1), "Expenses:Dining")),
            ),
        ];
        let errors = across(&early, &late);
        assert_eq!(
            count(&errors, ErrorCode::AccountAlreadyOpen, "Expenses:Dining"),
            1,
            "{errors:?}"
        );
        assert_eq!(errors.len(), 1, "{errors:?}");
    }

    /// A `balance` a plugin inserted (`check_drained`) gets the open's
    /// currency-constraint check a written one gets (#2651), as do the
    /// other directive kinds a plugin can insert: a `note` / `document` on
    /// an unopened account, a `close` (which then closes the account for
    /// later postings). Not the name check on an `open`: beancount checks an
    /// account name where it reads it, so a plugin's `open` under an invalid
    /// name is reported nowhere (bean-check is clean for `auto_accounts`
    /// opening one, #896); its source references are reported instead.
    #[test]
    fn plugin_inserted_directives_get_the_same_checks() {
        let mut open = Open::new(date(2024, 1, 1), "Assets:Cash");
        open.currencies = vec!["USD".into()];
        let early = [at(0, Directive::Open(open.clone()))];
        let synth = |d: Directive| Spanned::synthesized(d);
        let late = vec![
            at(0, Directive::Open(open)),
            synth(Directive::Balance(Balance::new(
                date(2024, 2, 1),
                "Assets:Cash",
                Amount::new(dec!(0), "EUR"),
            ))),
            synth(Directive::Note(Note::new(
                date(2024, 2, 1),
                "Assets:Missing",
                "hi",
            ))),
            synth(Directive::Open(Open::new(date(2024, 1, 1), "Bogus:Root"))),
        ];
        let options = ValidationOptions::default().with_check_documents(false);
        let session = ValidationSession::new(options);
        let (session, mut errors) = session.run_early_spanned(&early, test_today());
        let (session, late_errors) = session.run_late_spanned(&late, test_today());
        errors.extend(late_errors);
        errors.extend(session.finalize());
        assert_eq!(
            count(&errors, ErrorCode::CurrencyNotAllowed, "Balance directive"),
            1,
            "{errors:?}"
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Assets:Missing"),
            1,
            "{errors:?}"
        );
        assert_eq!(
            count(&errors, ErrorCode::InvalidAccountName, "Bogus:Root"),
            0,
            "{errors:?}"
        );
    }

    /// A `close` a plugin inserted (`close_tree` closing a sub-account)
    /// makes a later posting to that account an error, as in beancount.
    #[test]
    fn plugin_inserted_close_closes_the_account_for_later_postings() {
        let opens = [
            at(
                0,
                Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank:Checking")),
            ),
            at(
                60,
                Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            ),
        ];
        let txn = Transaction::new(date(2024, 3, 1), "after close")
            .with_posting(posting_at(
                210,
                Posting::new("Assets:Bank:Checking", Amount::new(dec!(5), "USD")),
            ))
            .with_posting(posting_at(
                230,
                Posting::new("Equity:Opening", Amount::new(dec!(-5), "USD")),
            ));
        let mut early = opens.to_vec();
        early.push(at(200, Directive::Transaction(txn)));
        let mut late = early.clone();
        late.push(Spanned::synthesized(Directive::Close(Close::new(
            date(2024, 2, 1),
            "Assets:Bank:Checking",
        ))));
        let errors = across(&early, &late);
        assert_eq!(
            count(&errors, ErrorCode::AccountClosed, "Assets:Bank:Checking"),
            1,
            "{errors:?}"
        );
    }

    /// Booking can split one posting into several to the same account (a
    /// reduction across two lots; an elided posting absorbing residuals in
    /// two currencies). Presence and the open/close dates are judged once
    /// per account per transaction, as beancount does, so the split does
    /// not multiply the error; nor does a held error for a dropped elided
    /// posting whose account another posting still names.
    #[test]
    fn account_errors_are_judged_once_per_account_per_transaction() {
        let opens = [
            at(
                0,
                Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
            ),
            at(
                20,
                Directive::Open(Open::new(date(2024, 1, 1), "Assets:Stock")),
            ),
            at(
                40,
                Directive::Close(Close::new(date(2024, 1, 4), "Assets:Stock")),
            ),
        ];
        // Booked: one `-2 HOOL {}` posting split across two lots (same
        // posting identity), plus two postings to an unopened account.
        let lot = |n| Posting::new("Assets:Stock", Amount::new(n, "HOOL"));
        let raw = Transaction::new(date(2024, 1, 5), "sell")
            .with_posting(posting_at(110, lot(dec!(-2))))
            .with_posting(posting_at(
                130,
                Posting::new("Expenses:Unopened", Amount::new(dec!(1), "USD")),
            ))
            .with_posting(posting_at(150, Posting::auto("Expenses:Unopened")));
        let booked = Transaction::new(date(2024, 1, 5), "sell")
            .with_posting(posting_at(110, lot(dec!(-1))))
            .with_posting(posting_at(110, lot(dec!(-1))))
            .with_posting(posting_at(
                130,
                Posting::new("Expenses:Unopened", Amount::new(dec!(1), "USD")),
            ));
        let mut early = opens.to_vec();
        early.push(at(100, Directive::Transaction(raw)));
        let mut late = opens.to_vec();
        late.push(at(100, Directive::Transaction(booked)));
        let errors = across(&early, &late);
        assert_eq!(
            count(&errors, ErrorCode::AccountClosed, "Assets:Stock"),
            1,
            "{errors:?}"
        );
        assert_eq!(
            count(&errors, ErrorCode::AccountNotOpen, "Expenses:Unopened"),
            1,
            "{errors:?}"
        );
    }

    /// An *explicit* posting to an unopened account is reported in the LATE
    /// phase (deferred from early so account-rewriting plugins run first) —
    /// exactly once across phases, never duplicated.
    #[test]
    fn test_validate_late_does_not_duplicate_e1001() {
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "To unopened")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(100), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Expenses:NeverOpened",
                        Amount::new(dec!(-100), "USD"),
                    )),
            ),
        ];

        let session = ValidationSession::new(ValidationOptions::default());
        let (session, early) = session.run_early(&directives, date(2026, 1, 1));
        let (_session, late) = session.run_late(&directives, date(2026, 1, 1));

        let early_e1001 = early
            .iter()
            .filter(|e| e.code == ErrorCode::AccountNotOpen)
            .count();
        let late_e1001 = late
            .iter()
            .filter(|e| e.code == ErrorCode::AccountNotOpen)
            .count();

        assert_eq!(
            early_e1001, 0,
            "explicit posting: early phase defers E1001 to late; got: {early:?}"
        );
        assert_eq!(
            late_e1001, 1,
            "explicit posting: late phase emits E1001 exactly once; got: {late:?}"
        );
    }

    /// The legacy convenience entry `validate()` chains `Early` then
    /// `Late` internally. Its error list must match what you'd get from
    /// explicitly running both phases against the same input — so
    /// existing callers (LSP, FFI, direct test code) don't observe a
    /// behavior change after the phase split.
    #[test]
    fn test_validate_chained_matches_explicit_phases() {
        // A mix that exercises both phases: an Open, a Transaction with
        // an unopened account, a same-day Balance that needs late-phase
        // inventory state.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Transaction(
                Transaction::new(date(2024, 1, 15), "Mixed")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(50), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-50), "USD"),
                    )),
            ),
            Directive::Balance(Balance::new(
                date(2024, 1, 16),
                "Assets:Bank",
                Amount::new(dec!(50), "USD"),
            )),
        ];

        // Legacy single-call.
        let chained = validate(&directives);

        // Explicit phase split.
        let session = ValidationSession::new(ValidationOptions::default());
        let (session, mut explicit) = session.run_early(&directives, date(2026, 1, 1));
        let (session, late_errs) = session.run_late(&directives, date(2026, 1, 1));
        explicit.extend(late_errs);
        explicit.extend(session.finalize());

        // Same set of (code, date, message) tuples in the same order.
        // String comparison sidesteps the ValidationError struct's
        // non-pub fields and matches what users actually see.
        let chained_strs: Vec<String> = chained.iter().map(ToString::to_string).collect();
        let explicit_strs: Vec<String> = explicit.iter().map(ToString::to_string).collect();
        assert_eq!(
            chained_strs, explicit_strs,
            "legacy `validate()` and explicit `Early` + `Late` must produce identical error lists"
        );
    }

    #[test]
    fn test_phase_order_early_then_late_then_finalize() {
        // Pin the error emission ordering across phases:
        //   1. Early-phase errors  (E1001 AccountNotOpen)
        //   2. Late-phase errors   (E2002 BalanceAssertionFailed)
        //   3. Finalize errors     (E2003 PadWithoutBalance)
        // Stable ordering matters for LSP diagnostics and CLI output;
        // accidental reordering of the pipeline would surface here.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Other")),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            // Early: posting to unopened Income:Salary → E1001.
            Directive::Transaction(
                Transaction::new(date(2024, 1, 5), "early")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(100), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Income:Salary",
                        Amount::new(dec!(-100), "USD"),
                    )),
            ),
            // Finalize: pad on Assets:Other has no following Balance → E2003.
            Directive::Pad(Pad::new(
                date(2024, 1, 10),
                "Assets:Other",
                "Equity:Opening",
            )),
            // Late: wrong amount → E2002. (Posted balance is 100 USD.)
            Directive::Balance(Balance::new(
                date(2024, 2, 1),
                "Assets:Bank",
                Amount::new(dec!(999), "USD"),
            )),
        ];

        let errors = validate(&directives);
        let codes: Vec<ErrorCode> = errors.iter().map(|e| e.code).collect();

        let early_pos = codes
            .iter()
            .position(|c| *c == ErrorCode::AccountNotOpen)
            .unwrap_or_else(|| panic!("expected E1001 in {codes:?}"));
        let late_pos = codes
            .iter()
            .position(|c| *c == ErrorCode::BalanceAssertionFailed)
            .unwrap_or_else(|| panic!("expected E2002 in {codes:?}"));
        let finalize_pos = codes
            .iter()
            .position(|c| *c == ErrorCode::PadWithoutBalance)
            .unwrap_or_else(|| panic!("expected E2003 in {codes:?}"));

        assert!(
            early_pos < late_pos,
            "early-phase errors must precede late-phase; got {codes:?}"
        );
        assert!(
            late_pos < finalize_pos,
            "late-phase errors must precede finalize; got {codes:?}"
        );
    }

    #[test]
    fn test_duplicate_same_day_close_emits_close_not_empty_once() {
        // Regression for the Copilot inline review on PR #1116: two
        // Close directives for the same account on the same date used
        // to bypass the `validate_close_late` guard, double-emitting
        // `AccountCloseNotEmpty`. The early phase rejects the duplicate
        // with `AccountClosed`; the late phase should run the
        // non-empty-balance check exactly once.
        let directives = vec![
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            // Leave a non-zero balance on Assets:Bank so the late-phase
            // non-empty check actually fires.
            Directive::Transaction(
                Transaction::new(date(2024, 1, 10), "leave residue")
                    .with_synthesized_posting(Posting::new(
                        "Assets:Bank",
                        Amount::new(dec!(50), "USD"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Equity:Opening",
                        Amount::new(dec!(-50), "USD"),
                    )),
            ),
            Directive::Open(Open::new(date(2024, 1, 1), "Equity:Opening")),
            Directive::Close(Close::new(date(2024, 6, 1), "Assets:Bank")),
            Directive::Close(Close::new(date(2024, 6, 1), "Assets:Bank")),
        ];

        let errors = validate(&directives);
        let close_not_empty_count = errors
            .iter()
            .filter(|e| e.code == ErrorCode::AccountCloseNotEmpty)
            .count();
        assert_eq!(
            close_not_empty_count, 1,
            "AccountCloseNotEmpty must fire exactly once for duplicate same-day closes; got {errors:?}"
        );
        // And the duplicate still gets its early-phase `AccountClosed` flag.
        let account_closed_count = errors
            .iter()
            .filter(|e| e.code == ErrorCode::AccountClosed)
            .count();
        assert_eq!(
            account_closed_count, 1,
            "duplicate close should still report AccountClosed once; got {errors:?}"
        );
    }

    // Pre-#1236 these were two `#[should_panic]` tests that asserted
    // the `debug_assert!` calls in `ValidationSession::check_phase_ordering`
    // fired on out-of-order or duplicate phase calls. The typestate
    // refactor moved that enforcement to the type system: calling
    // `run_late` before `run_early`, or either phase twice, is now a
    // compile error rather than a runtime panic.
    //
    // We deliberately do not keep the runtime panic-tests as a parallel
    // safety net: there is no longer a runtime code path that could
    // panic, so a runtime test would simply be unreachable.

    /// Compile-time pin for the typestate ordering: `run_late` is not
    /// callable on a `ValidationSession<Pending>` (the only `new()`
    /// output). This test is type-level only and runs at compile time.
    ///
    /// Coverage is limited to the happy-path direction: the helper
    /// functions below assert that the by-value transitions resolve to
    /// the documented next-phase types. Compiler rejection of the
    /// inverse misuse (`run_late` on `Pending`, double-`run_early`,
    /// `finalize` on `EarlyDone`, etc.) is exercised today by ordinary
    /// development — the missing methods produce E0599 the moment a
    /// caller tries them. Pinning these as `trybuild`-style `compile_fail`
    /// tests is a candidate follow-up; the dependency adds rustc-version-
    /// sensitive `.stderr` snapshots that aren't justified by the
    /// already-structural type-system enforcement.
    #[test]
    fn typestate_pins_phase_ordering_at_compile_time() {
        // A `Pending` session has `run_early` but not `run_late`. The
        // following commented-out lines would fail to compile if
        // uncommented; they're documentation, not executable code.
        //
        //     let session = ValidationSession::new(ValidationOptions::default());
        //     let (_, _) = session.run_late(&[], date(2024, 1, 1));
        //     // error[E0599]: no method named `run_late` found for struct
        //     //               `ValidationSession<Pending>` in the current scope
        //
        // The helper functions below pin the happy-path transitions
        // via signatures the type-checker validates at compile time.
        fn _expect_pending_returns_early(
            s: ValidationSession<Pending>,
        ) -> ValidationSession<EarlyDone> {
            let (s, _errors) = s.run_early(&[] as &[Directive], date(2024, 1, 1));
            s
        }
        fn _expect_early_returns_late(
            s: ValidationSession<EarlyDone>,
        ) -> ValidationSession<LateDone> {
            let (s, _errors) = s.run_late(&[] as &[Directive], date(2024, 1, 1));
            s
        }
        fn _expect_late_finalizes(s: ValidationSession<LateDone>) -> Vec<ValidationError> {
            s.finalize()
        }
    }

    // ===== Use-before-open lifecycle (the silent-pass class) =====
    //
    // A posting dated before its account's `open` always streams BEFORE the
    // open (directives are date-sorted), so the early phase can't see the
    // account and the late phase — where `accounts` is fully populated —
    // used to check presence only. The whole class passed silently
    // (integration `test_account_lifecycle_consistency`); Python rejects it.

    fn open_at(d: NaiveDate, account: &str) -> Directive {
        Directive::Open(Open::new(d, account))
    }

    /// Build a transaction whose postings carry UNIQUE source spans, like
    /// parsed input. The lifecycle-deferral machinery keys on
    /// `(file_id, span, account)` and deliberately skips synthesized
    /// (sentinel-identity) postings, so these tests must not use
    /// `with_synthesized_posting` or the deferral under test never arms.
    fn txn_at(d: NaiveDate, postings: Vec<Posting>) -> Directive {
        let mut t = Transaction::new(d, "t");
        for (i, p) in postings.into_iter().enumerate() {
            let start = (d.day() as usize) * 100 + i * 10;
            t = t.with_posting(rustledger_core::Spanned::new(
                p,
                rustledger_core::Span::new(start, start + 9),
            ));
        }
        Directive::Transaction(t)
    }

    #[test]
    fn explicit_posting_before_open_is_flagged_exactly_once() {
        let directives = vec![
            open_at(date(2020, 1, 1), "Equity:Opening"),
            txn_at(
                date(2020, 1, 15),
                vec![
                    Posting::new("Assets:Bank", Amount::new(dec!(100), "USD")),
                    Posting::new("Equity:Opening", Amount::new(dec!(-100), "USD")),
                ],
            ),
            open_at(date(2020, 2, 1), "Assets:Bank"),
        ];
        let errors = validate(&directives);
        let hits: Vec<_> = errors
            .iter()
            .filter(|e| e.code == ErrorCode::AccountNotOpen && e.message.contains("Assets:Bank"))
            .collect();
        assert_eq!(
            hits.len(),
            1,
            "use-before-open must be reported exactly once: {errors:?}"
        );
        assert!(
            hits[0].message.contains("not opened until 2020-02-01"),
            "error should carry the open date: {}",
            hits[0].message
        );
    }

    #[test]
    fn elided_posting_before_open_is_flagged_exactly_once() {
        // The elided leg is reported early (booking needs the account); the
        // late lifecycle pass must not report it a second time.
        let directives = vec![
            open_at(date(2020, 1, 1), "Equity:Opening"),
            txn_at(
                date(2020, 1, 15),
                vec![
                    Posting {
                        account: "Assets:Bank".into(),
                        units: None,
                        cost: None,
                        price: None,
                        flag: None,
                        meta: Default::default(),
                        comments: rustledger_core::PostingComments::new(),
                        booking: Default::default(),
                        solved: rustledger_core::SolvedNumbers::NONE,
                    },
                    Posting::new("Equity:Opening", Amount::new(dec!(-100), "USD")),
                ],
            ),
            open_at(date(2020, 2, 1), "Assets:Bank"),
        ];
        let errors = validate(&directives);
        let hits = errors
            .iter()
            .filter(|e| e.code == ErrorCode::AccountNotOpen && e.message.contains("Assets:Bank"))
            .count();
        assert_eq!(
            hits, 1,
            "elided-before-open must not double-report: {errors:?}"
        );
    }

    #[test]
    fn posting_after_close_is_flagged_exactly_once() {
        // Account existed during early (its open/close stream first), so the
        // early phase already ran the lifecycle check; the late deferral must
        // not re-run it and double the AccountClosed error.
        let directives = vec![
            open_at(date(2020, 1, 1), "Assets:Bank"),
            open_at(date(2020, 1, 1), "Equity:Opening"),
            Directive::Close(Close::new(date(2020, 2, 1), "Assets:Bank")),
            txn_at(
                date(2020, 3, 1),
                vec![
                    Posting::new("Assets:Bank", Amount::new(dec!(100), "USD")),
                    Posting::new("Equity:Opening", Amount::new(dec!(-100), "USD")),
                ],
            ),
        ];
        let errors = validate(&directives);
        let hits = errors
            .iter()
            .filter(|e| e.code == ErrorCode::AccountClosed)
            .count();
        assert_eq!(
            hits, 1,
            "after-close must be reported exactly once: {errors:?}"
        );
    }

    #[test]
    fn synthesized_posting_used_before_open_is_reported() {
        // Synthesized postings (sentinel identity) used to be skipped by the
        // lifecycle deferral, so a programmatically built use-before-open
        // posting went unreported (a documented gap, shared with
        // plugin-added postings). Late now judges every posting it sees, so
        // both are reported, once — as beancount reports them.
        let mut t = Transaction::new(date(2020, 1, 15), "synth");
        t = t.with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(dec!(100), "USD")));
        t = t.with_synthesized_posting(Posting::new(
            "Equity:Opening",
            Amount::new(dec!(-100), "USD"),
        ));
        let directives = vec![
            open_at(date(2020, 1, 1), "Equity:Opening"),
            Directive::Transaction(t),
            open_at(date(2020, 2, 1), "Assets:Bank"),
        ];
        let errors = validate(&directives);
        let hits = errors
            .iter()
            .filter(|e| {
                e.code == ErrorCode::AccountNotOpen && e.message.contains("not opened until")
            })
            .count();
        assert_eq!(hits, 1, "{errors:?}");
    }

    #[test]
    fn pad_balance_and_note_before_the_open_are_unopened() {
        // Late registers every `open` before its walk, so a presence check
        // must also compare dates: a `pad`, `balance` or `note` dated before
        // its account's `open` refers to an account not yet open (E1001), as
        // when opens were registered as the walk reached them. The pad still
        // pads, as beancount inserts the padding whatever the account's
        // state, so the balance after it does not fail (bean-check 3.2.3
        // reports the inactive account, not a balance failure); the balance
        // is not currency-checked (no E5002).
        let mut open = Open::new(date(2020, 2, 1), "Assets:Bank");
        open.currencies = vec!["USD".into()];
        let directives = vec![
            open_at(date(2020, 1, 1), "Equity:Opening"),
            Directive::Pad(Pad::new(date(2020, 1, 5), "Assets:Bank", "Equity:Opening")),
            Directive::Balance(Balance::new(
                date(2020, 1, 10),
                "Assets:Bank",
                Amount::new(dec!(100), "EUR"),
            )),
            Directive::Note(Note::new(date(2020, 1, 12), "Assets:Bank", "early")),
            Directive::Open(open),
        ];
        let errors = validate(&directives);
        let codes: Vec<ErrorCode> = errors.iter().map(|e| e.code).collect();
        assert_eq!(
            codes,
            [
                ErrorCode::AccountNotOpen,
                ErrorCode::AccountNotOpen,
                ErrorCode::AccountNotOpen
            ],
            "{errors:?}"
        );
    }

    #[test]
    fn posting_on_the_close_date_is_clean() {
        // beancount walks entries in booking order, where a `close` sorts
        // after every transaction of its day, so a posting on the close date
        // is to an active account. Written with the close FIRST in the file
        // and the open last, so the close is registered before the walk
        // reaches the transaction either way.
        let directives = vec![
            Directive::Close(Close::new(date(2010, 1, 1), "Assets:Before")),
            txn_at(
                date(2010, 1, 1),
                vec![
                    Posting::new("Assets:Before", Amount::new(dec!(100), "USD")),
                    Posting::new("Equity:Opening", Amount::new(dec!(-100), "USD")),
                ],
            ),
            open_at(date(2000, 1, 1), "Assets:Before"),
            open_at(date(2000, 1, 1), "Equity:Opening"),
        ];
        let errors = validate(&directives);
        assert!(
            !errors.iter().any(|e| e.code == ErrorCode::AccountClosed),
            "a posting on the close date must be clean: {errors:?}"
        );
    }

    #[test]
    fn posting_on_and_after_open_date_is_clean() {
        let directives = vec![
            open_at(date(2020, 1, 1), "Assets:Bank"),
            open_at(date(2020, 1, 1), "Equity:Opening"),
            txn_at(
                date(2020, 1, 1),
                vec![
                    Posting::new("Assets:Bank", Amount::new(dec!(100), "USD")),
                    Posting::new("Equity:Opening", Amount::new(dec!(-100), "USD")),
                ],
            ),
        ];
        let errors = validate(&directives);
        assert!(
            !errors
                .iter()
                .any(|e| matches!(e.code, ErrorCode::AccountNotOpen | ErrorCode::AccountClosed)),
            "same-date use must be clean: {errors:?}"
        );
    }

    // ----- E5004: duplicate commodity directives (issue #3045) -----

    /// The dates of the E5004 errors in `errors`, in order.
    fn duplicate_commodity_dates(errors: &[ValidationError]) -> Vec<NaiveDate> {
        errors
            .iter()
            .filter(|e| e.code == ErrorCode::DuplicateCommodity)
            .map(|e| e.date)
            .collect()
    }

    #[test]
    fn test_validate_duplicate_commodity_reports_every_later_declaration() {
        // As beancount's `validate_duplicate_commodities`: every declaration
        // after the first in entry order, whatever its date. USD, declared
        // once, is fine.
        let directives = vec![
            Directive::Commodity(Commodity::new(date(2020, 3, 1), "EUR")),
            Directive::Commodity(Commodity::new(date(2020, 1, 1), "EUR")),
            Directive::Commodity(Commodity::new(date(2020, 2, 1), "EUR")),
            Directive::Commodity(Commodity::new(date(2020, 1, 1), "USD")),
        ];
        let errors = validate(&directives);
        assert_eq!(
            duplicate_commodity_dates(&errors),
            [date(2020, 2, 1), date(2020, 3, 1)],
            "{errors:?}"
        );
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert_eq!(
            errors[0].message,
            "Duplicate commodity directives for 'EUR'"
        );
        assert_eq!(ErrorCode::DuplicateCommodity.code(), "E5004");
        assert_eq!(ErrorCode::DuplicateCommodity.severity(), Severity::Error);
    }

    #[test]
    fn test_validate_duplicate_commodity_same_date_different_metadata() {
        // Same date, the first carrying metadata: the second is the duplicate.
        let mut meta = rustledger_core::Metadata::default();
        meta.insert("name", MetaValue::String("Euro".into()));
        let first = Commodity::new(date(2020, 1, 1), "EUR").with_meta(meta);
        let directives = vec![
            Directive::Commodity(first),
            Directive::Commodity(Commodity::new(date(2020, 1, 1), "EUR")),
        ];
        let errors = validate(&directives);
        assert_eq!(
            duplicate_commodity_dates(&errors),
            [date(2020, 1, 1)],
            "{errors:?}"
        );
    }

    // ----- E2006: duplicate balance assertions (issue #3044) -----

    /// The ledger of #3044: 0.005 EUR in `Assets:A`, then `balances`.
    fn duplicate_balance_ledger(balances: Vec<Balance>) -> Vec<Directive> {
        let mut directives = vec![
            Directive::Open(Open::new(date(2020, 1, 1), "Assets:A")),
            Directive::Open(Open::new(date(2020, 1, 1), "Equity:O")),
            Directive::Transaction(
                Transaction::new(date(2020, 1, 2), "x")
                    .with_synthesized_posting(Posting::new(
                        "Assets:A",
                        Amount::new(dec!(0.005), "EUR"),
                    ))
                    .with_synthesized_posting(Posting::new(
                        "Equity:O",
                        Amount::new(dec!(-0.005), "EUR"),
                    )),
            ),
        ];
        directives.extend(balances.into_iter().map(Directive::Balance));
        directives
    }

    fn balance(day: u32, number: Decimal, tolerance: Decimal) -> Balance {
        Balance::new(date(2020, 1, day), "Assets:A", Amount::new(number, "EUR"))
            .with_tolerance(tolerance)
    }

    #[test]
    fn test_validate_duplicate_balance_with_different_amounts() {
        // Both assertions pass within their tolerance; the second still
        // contradicts the first (beancount's `validate_duplicate_balances`).
        let directives = duplicate_balance_ledger(vec![
            balance(3, dec!(0.00), dec!(0.01)),
            balance(3, dec!(0.01), dec!(0.01)),
        ]);
        let errors = validate(&directives);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, ErrorCode::DuplicateBalanceAssertion);
        assert_eq!(
            errors[0].message,
            "Duplicate balance assertion with different amounts"
        );
        assert_eq!(ErrorCode::DuplicateBalanceAssertion.code(), "E2006");
    }

    #[test]
    fn test_validate_duplicate_balance_compares_numbers_not_tolerances() {
        // `0.0 ~ 0.02` repeats `0.00 ~ 0.01` (numerically equal amounts,
        // tolerance ignored): allowed. Each later different amount is
        // compared with the FIRST and reported; another date, or another
        // currency, is another key.
        let mut directives = duplicate_balance_ledger(vec![
            balance(3, dec!(0.00), dec!(0.01)),
            balance(3, dec!(0.0), dec!(0.02)),
            balance(3, dec!(0.01), dec!(0.01)),
            balance(3, dec!(0.02), dec!(0.03)),
            balance(4, dec!(0.01), dec!(0.01)),
        ]);
        directives.push(Directive::Balance(Balance::new(
            date(2020, 1, 3),
            "Assets:A",
            Amount::new(dec!(0), "USD"),
        )));
        let errors = validate(&directives);
        let duplicates = errors
            .iter()
            .filter(|e| e.code == ErrorCode::DuplicateBalanceAssertion)
            .count();
        assert_eq!(duplicates, 2, "{errors:?}");
        assert_eq!(errors.len(), 2, "{errors:?}");
    }

    #[test]
    fn test_validate_duplicate_balance_still_checks_the_assertion() {
        // A duplicate that also fails is reported as both, as beancount
        // reports both.
        let directives = duplicate_balance_ledger(vec![
            balance(3, dec!(0.005), dec!(0)),
            balance(3, dec!(0.006), dec!(0)),
        ]);
        let errors = validate(&directives);
        let codes: Vec<_> = errors.iter().map(|e| e.code).collect();
        assert!(
            codes.contains(&ErrorCode::DuplicateBalanceAssertion),
            "{errors:?}"
        );
        assert!(
            codes.iter().any(|c| matches!(
                c,
                ErrorCode::BalanceAssertionFailed | ErrorCode::BalanceToleranceExceeded
            )),
            "{errors:?}"
        );
    }
}

#[cfg(test)]
mod budget_validation_tests {
    use super::*;

    fn custom(date: NaiveDate, values: Vec<rustledger_core::MetaValue>) -> rustledger_core::Custom {
        rustledger_core::Custom {
            date,
            custom_type: "budget".to_string(),
            values,
            meta: Default::default(),
        }
    }

    fn d() -> NaiveDate {
        rustledger_core::naive_date(2024, 1, 1).unwrap()
    }

    /// A typo'd interval reaches `check` and the LSP, where before it was
    /// visible only to whoever happened to run `report budget`.
    #[test]
    fn a_malformed_budget_is_reported_as_a_warning() {
        use rustledger_core::{Amount, Currency, MetaValue};
        let mut errors = Vec::new();
        validate_budget_custom(
            &custom(
                d(),
                vec![
                    MetaValue::Account(rustledger_core::Account::new("Expenses:Food")),
                    MetaValue::String("fortnightly".to_string()),
                    MetaValue::Amount(Amount {
                        number: Decimal::from(400),
                        currency: Currency::new("USD"),
                    }),
                ],
            ),
            &mut errors,
        );
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, ErrorCode::MalformedBudget);
        assert_eq!(errors[0].code.code(), "E11001");
        // A WARNING: `custom` is an open extension point, and failing the ledger
        // would be rustledger claiming a name it does not own.
        assert_eq!(errors[0].code.severity(), Severity::Warning);
        assert!(errors[0].message.contains("fortnightly"), "{errors:?}");
    }

    /// A well-formed budget, and a `custom` of any other type, are both silent.
    #[test]
    fn well_formed_and_unrelated_customs_are_silent() {
        use rustledger_core::{Amount, Currency, MetaValue};
        let ok = custom(
            d(),
            vec![
                MetaValue::Account(rustledger_core::Account::new("Expenses:Food")),
                MetaValue::String("monthly".to_string()),
                MetaValue::Amount(Amount {
                    number: Decimal::from(400),
                    currency: Currency::new("USD"),
                }),
            ],
        );
        let mut errors = Vec::new();
        validate_budget_custom(&ok, &mut errors);
        assert!(errors.is_empty(), "{errors:?}");

        let mut other = ok;
        other.custom_type = "autopay".to_string();
        other.values = vec![MetaValue::String("anything at all".to_string())];
        let mut errors = Vec::new();
        validate_budget_custom(&other, &mut errors);
        assert!(
            errors.is_empty(),
            "another tool's custom type is none of our business: {errors:?}"
        );
    }
}
