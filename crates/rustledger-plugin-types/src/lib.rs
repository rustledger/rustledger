//! WASM Plugin Interface Types for rustledger
//!
//! This crate provides the type definitions for rustledger's WASM plugin interface.
//! Use it as a dependency in your plugin crate to ensure type compatibility with
//! the rustledger host.
//!
//! # Two subsystems
//!
//! Rustledger has two distinct WASM plugin subsystems, and this crate hosts
//! the shared types for both:
//!
//! - **Directive plugins** transform the directive stream *after* parsing
//!   (tagging, dedup, categorization). Required export: `process`. Host
//!   loader: `rustledger-plugin`. The Quick Start below covers this case.
//! - **WASM importers** turn bank-statement files *into* directives.
//!   Required exports: `metadata`, `identify`, `extract`, `extract_enriched`.
//!   Host loader: `rustledger-importer::WasmImporter`. Use the
//!   `wasm_importer_main!` macro (behind the `guest` feature) to generate
//!   the boilerplate. See the `guest` module for details.
//!
//! # Directive-Plugin Quick Start
//!
//! Use the `wasm_plugin_main!` macro (behind the `guest` feature) to
//! generate the required `alloc` + `process` exports from a single
//! user fn. Add this to your plugin's `Cargo.toml`:
//!
//! ```toml
//! [dependencies]
//! rustledger-plugin-types = { version = "0.15", features = ["guest"] }
//! ```
//!
//! Then in your plugin:
//!
//! ```rust,ignore
//! use rustledger_plugin_types::{
//!     PluginInput, PluginOutput, wasm_plugin_main,
//! };
//!
//! fn process(input: PluginInput) -> PluginOutput {
//!     // Simplest case: keep every input unchanged.
//!     PluginOutput::passthrough(input.directives.len())
//! }
//!
//! wasm_plugin_main! {
//!     process: process,
//! }
//! ```
//!
//! See the `guest` module for the full macro reference (including
//! the once-per-crate constraint on the `wasm32` target). If you need
//! to write the `extern "C"` exports manually — for finer control or
//! to avoid the `guest` feature — see the "Without the macro" section
//! in the crate README.
//!
//! # Serialization Format
//!
//! Plugins communicate with the host via `MessagePack` serialization. The host
//! calls `process(ptr, len)` with a pointer to MessagePack-encoded [`PluginInput`].
//! The plugin returns a packed u64 containing a pointer and length to
//! MessagePack-encoded [`PluginOutput`].
//!
//! # Memory Management
//!
//! Plugins must export an `alloc(size: u32) -> *mut u8` function. The host uses
//! this to allocate memory in the WASM linear memory for passing input data.
//! The plugin uses it to allocate memory for output data.
//!
//! Optionally, plugins can export a `dealloc(ptr: *mut u8, size: u32)` function
//! to free memory. This is not required by the host but can be useful for
//! memory management within longer-running plugin operations.
//!
//! # Version Compatibility
//!
//! Plugin types are versioned with rustledger. For best compatibility, use the
//! same minor version of `rustledger-plugin-types` as the rustledger host you're
//! targeting (e.g., `0.15.x` for rustledger `0.15.x`).
//!
//! # Building
//!
//! Build your plugin for the WASM target:
//!
//! ```sh
//! rustup target add wasm32-unknown-unknown
//! cargo build --target wasm32-unknown-unknown --release
//! ```
//!
//! The output will be in `target/wasm32-unknown-unknown/release/your_plugin.wasm`
//!
//! # WASM-Importer Quick Start
//!
//! Importers read source files (CSV, OFX, …) and emit directives. The host
//! loader lives in `rustledger-importer`; the wire format and a
//! boilerplate-eliminating macro live here.
//!
//! Enable the `guest` feature, then use `wasm_importer_main!`:
//!
//! ```toml
//! [dependencies]
//! rustledger-plugin-types = { version = "0.15", features = ["guest"] }
//! ```
//!
//! ```rust,ignore
//! use rustledger_plugin_types::{
//!     DirectiveData, DirectiveWrapper, ImporterInput, ImporterOutput,
//!     OpenData, wasm_importer_main,
//! };
//!
//! fn identify(path: &str) -> bool {
//!     path.ends_with(".mybank")
//! }
//!
//! fn extract(input: ImporterInput) -> ImporterOutput {
//!     // Parse input.content; emit DirectiveWrapper values.
//!     ImporterOutput::new(vec![/* … */])
//! }
//!
//! wasm_importer_main! {
//!     name: "my-bank",
//!     description: "MyBank CSV statements",
//!     identify: identify,
//!     extract: extract,
//!     // `extract_enriched` is auto-generated as a Default-categorization
//!     // passthrough. Add `extract_enriched: my_fn` to override.
//! }
//! ```
//!
//! Importer ABI types defined in this crate: [`ImporterInput`],
//! [`IdentifyInput`], [`IdentifyOutput`], [`ImporterOutput`],
//! [`EnrichedImporterOutput`], [`MetadataOutput`], [`EnrichmentWrapper`],
//! [`AlternativeWrapper`].
//!
//! Wire-format method strings for `EnrichmentWrapper::method`: `"rule"`,
//! `"merchant-dict"` (hyphen, not underscore), `"ml"`, `"llm"`, `"manual"`,
//! `"default"`. Unknown values trigger a host warning and fall back to
//! `Default`.

#![warn(missing_docs)]

#[cfg(feature = "guest")]
pub mod guest;

use serde::{Deserialize, Serialize};

/// Version of the host/guest WASM ABI defined by this crate.
///
/// A WASM plugin or importer built with the `wasm_plugin_main!` /
/// `wasm_importer_main!` macros exports this value as
/// `__rustledger_abi_version() -> u32`. The host reads that export right
/// after instantiating the module and refuses to run a guest whose
/// version differs from its own — turning what used to be an opaque
/// trap deep inside a later call (a guest built against an
/// incompatible `plugin-types`) into a clear, actionable load-time
/// error (issue #1234).
///
/// Bump this whenever a *breaking* change is made to the wire format or
/// the export/call convention shared between host and guest (a changed
/// `PluginInput`/`ImporterInput` shape, a renamed required export, a
/// different packing scheme, …). It is intentionally a small standalone
/// counter rather than the crate's `SemVer`: most `plugin-types` releases
/// do not touch the ABI, and a guest only needs to agree with the host
/// on the ABI, not on the exact crate version.
///
/// History:
/// - 1: the handshake's introduction (issue #1234).
/// - 2: [`NoteData`] carries `tags` and `links` (issue #2573). Every
///   struct crosses the wire as a `MessagePack` array, so a version-1
///   guest cannot decode a version-2 note (`rmp_serde` rejects the longer
///   array), and would trap mid-run on the first note it was given.
/// - 3: [`PluginOptions`] carries the ledger's tolerance options,
///   `inferred_tolerance_default`, `tolerance_multiplier` and
///   `infer_tolerance_from_cost` (issue #2653). A version-2 guest cannot
///   decode the longer options array, and fails on every input.
/// - 4: [`ImporterOutput`] and [`EnrichedImporterOutput`] carry
///   `sources`, `diagnostics` and `rows_accounted`, so a WASM importer can
///   say which input row each directive came from and why a row produced
///   nothing, with the codes of [`ImportCode`] (issue #3398). A version-4
///   host cannot decode a version-3 importer's shorter output array. The
///   version is shared by directive plugins and importers, so every WASM
///   plugin and importer is rebuilt against this one.
pub const ABI_VERSION: u32 = 4;

/// The WASM export symbol a guest uses to advertise [`ABI_VERSION`].
/// The `wasm_*_main!` macros emit it; the host looks it up by this
/// name. Kept here as the single source of truth shared by both sides.
pub const ABI_VERSION_EXPORT: &str = "__rustledger_abi_version";

// ============================================================================
// Top-Level Plugin Interface
// ============================================================================

/// Input passed to a plugin.
///
/// The host serializes this struct via `MessagePack` and passes it to the
/// plugin's `process` function.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PluginInput {
    /// All directives to process.
    pub directives: Vec<DirectiveWrapper>,
    /// Ledger options.
    pub options: PluginOptions,
    /// Plugin-specific configuration string (from the plugin directive).
    ///
    /// For example, `plugin "myplugin.wasm" "threshold=100"` would set
    /// `config` to `Some("threshold=100")`.
    pub config: Option<String>,
}

/// Output returned from a plugin.
///
/// The plugin serializes this struct via `MessagePack` and returns a pointer
/// to it from the `process` function.
///
/// Output is an **ordered sequence of operations** ([`PluginOp`]) — not a
/// replacement list of directives. The host materializes the resulting
/// directive list by walking the ops in order, preserving the original
/// source span / `file_id` for `Keep` and `Modify` ops so plugin-transformed
/// directives retain byte-precise source locations for error reporting.
///
/// Every input directive index must appear in EXACTLY ONE op across
/// `Keep` / `Modify` / `Delete`; the host validates this and emits a
/// plugin error if the invariant is violated.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PluginOutput {
    /// Ordered operations that describe the resulting directive list.
    pub ops: Vec<PluginOp>,
    /// Errors generated by the plugin.
    pub errors: Vec<PluginError>,
}

impl PluginOutput {
    /// Create an output that passes through every input directive unchanged.
    /// `len` is the number of input directives.
    #[must_use]
    pub fn passthrough(len: usize) -> Self {
        Self {
            ops: (0..len).map(PluginOp::Keep).collect(),
            errors: Vec::new(),
        }
    }
}

/// One operation in a [`PluginOutput`]'s ordered op list.
///
/// Ops describe how each output directive relates to the input:
/// - [`PluginOp::Keep`] — reuse `input[i]` unchanged. Span and
///   `file_id` preserved.
/// - [`PluginOp::Modify`] — output a new wrapper, but inherit `input[i]`'s
///   source identity (span / `file_id`). Plugins use this when transforming
///   an existing directive's content (e.g., adding tags) so error
///   reporting still points at the original source location.
/// - [`PluginOp::Insert`] — emit a fresh directive with synthesized
///   source location (`SYNTHESIZED_FILE_ID`, zero span). Use for
///   directives the plugin invents from scratch.
/// - [`PluginOp::Delete`] — drop `input[i]`. Must be explicit; omitting
///   an index without `Delete` is a protocol violation that the host
///   reports as a plugin error.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum PluginOp {
    /// Reuse `input[i]` unchanged (preserves original span + `file_id`).
    Keep(usize),
    /// Replace `input[i]`'s content with `wrapper`, but inherit
    /// `input[i]`'s source identity (span + `file_id`).
    Modify(usize, DirectiveWrapper),
    /// Insert a fresh directive with synthesized source location.
    Insert(DirectiveWrapper),
    /// Drop `input[i]`. Must be explicit — see type-level docs.
    Delete(usize),
}

/// Validate that `ops` form a complete, non-overlapping cover of the input.
///
/// Every one of the `n` input directives must appear in exactly one of
/// `Keep`/`Modify`/`Delete`, with no out-of-bounds or duplicate references.
/// [`PluginOp::Insert`] adds new directives and references no input index.
///
/// This is the single source of truth for the plugin-op contract, shared by the
/// loader's in-pipeline pass (`rustledger_loader::process::apply_plugin_ops`)
/// and the FFI's requested-plugin pass (`rustledger_ffi_wasi::helpers`), so the
/// two surfaces cannot drift on what a well-formed op set is. The
/// representation-specific materialization (span preservation, posting-span
/// sanitization) stays with each caller.
///
/// # Errors
/// Returns a human-readable message describing the first violation found
/// (out-of-bounds index, an index referenced more than once, or an input
/// directive omitted from every `Keep`/`Modify`/`Delete`).
pub fn validate_op_coverage(n: usize, ops: &[PluginOp]) -> Result<(), String> {
    let mut seen = vec![false; n];
    for op in ops {
        let idx = match op {
            PluginOp::Keep(i) | PluginOp::Modify(i, _) | PluginOp::Delete(i) => Some(*i),
            PluginOp::Insert(_) => None,
        };
        if let Some(i) = idx {
            if i >= n {
                return Err(format!(
                    "plugin op references out-of-bounds input index {i} (input has {n} directives)"
                ));
            }
            if seen[i] {
                return Err(format!(
                    "plugin op references input index {i} more than once"
                ));
            }
            seen[i] = true;
        }
    }
    for (i, was_seen) in seen.iter().enumerate() {
        if !was_seen {
            return Err(format!(
                "plugin omitted input directive {i} (must appear in exactly one of Keep/Modify/Delete)"
            ));
        }
    }
    Ok(())
}

/// The ledger's account-type root names, as configured.
///
/// A plugin that wants to know whether an account is an expense must ask
/// through these rather than testing `starts_with("Expenses:")`: a ledger
/// with `option "name_expenses" "Depenses"` has no `Expenses:` accounts at
/// all, so a hardcoded test matches nothing and the plugin silently emits
/// nothing — no error, no output, a clean exit (#1964).
///
/// Mirrors `rustledger_core::AccountTypes`, which cannot be used directly:
/// this crate is the plugin WIRE contract and deliberately does not depend
/// on core.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PluginAccountTypes {
    /// Configured root name for Assets.
    pub assets: String,
    /// Configured root name for Liabilities.
    pub liabilities: String,
    /// Configured root name for Equity.
    pub equity: String,
    /// Configured root name for Income.
    pub income: String,
    /// Configured root name for Expenses.
    pub expenses: String,
}

impl Default for PluginAccountTypes {
    /// Beancount's defaults — what a ledger that renames nothing has.
    fn default() -> Self {
        Self {
            assets: "Assets".to_string(),
            liabilities: "Liabilities".to_string(),
            equity: "Equity".to_string(),
            income: "Income".to_string(),
            expenses: "Expenses".to_string(),
        }
    }
}

impl PluginAccountTypes {
    /// Whether `account`'s root is the configured Expenses name.
    #[must_use]
    pub fn is_expense(&self, account: &str) -> bool {
        self.has_root(account, &self.expenses)
    }

    /// Whether `account`'s root is the configured Income name.
    #[must_use]
    pub fn is_income(&self, account: &str) -> bool {
        self.has_root(account, &self.income)
    }

    /// Whether `account` is a balance-sheet root — Assets, Liabilities or
    /// Equity — under this ledger's configured names.
    #[must_use]
    pub fn is_balance_sheet(&self, account: &str) -> bool {
        self.has_root(account, &self.assets)
            || self.has_root(account, &self.liabilities)
            || self.has_root(account, &self.equity)
    }

    /// Root match on a COMPONENT boundary, not a prefix.
    ///
    /// `starts_with(root)` alone would match `Expenses2:Food` and
    /// `ExpensesOld` for a root of `Expenses`; the root is the first
    /// colon-separated component, so compare that.
    fn has_root(&self, account: &str, root: &str) -> bool {
        account.split(':').next().is_some_and(|first| first == root)
    }
}

/// beancount's default `tolerance_multiplier`, as a [`PluginOptions`] holds
/// it.
pub const DEFAULT_TOLERANCE_MULTIPLIER: &str = "0.5";

fn default_tolerance_multiplier() -> String {
    DEFAULT_TOLERANCE_MULTIPLIER.to_string()
}

/// Ledger options passed to plugins.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PluginOptions {
    /// Operating currencies (from `option "operating_currency" "USD"`).
    pub operating_currencies: Vec<String>,
    /// Ledger title (from `option "title" "My Ledger"`).
    pub title: Option<String>,
    /// Configured account-type root names (`option "name_expenses"` etc.).
    ///
    /// `#[serde(default)]` so this stays wire-compatible both ways: a plugin
    /// built against the older shape ignores the new field, and a plugin
    /// built against this one reading an older host's payload gets the
    /// beancount defaults rather than empty strings — which would classify
    /// nothing and reproduce the bug this exists to fix.
    #[serde(default)]
    pub account_types: PluginAccountTypes,
    /// Per-currency tolerance floors (`option "inferred_tolerance_default"
    /// "USD:0.005"`), as `(currency, number)` pairs sorted by currency; the
    /// currency `*` is the tolerance of a currency left with none (not a
    /// floor on every currency, issue #2685). Empty when the
    /// ledger sets none. Added in ABI version 3 (issue #2653).
    #[serde(default)]
    pub inferred_tolerance_default: Vec<(String, String)>,
    /// The multiplier of the smallest digit a tolerance is inferred from
    /// (`option "tolerance_multiplier"`, or its deprecated name
    /// `inferred_tolerance_multiplier`), as a decimal string; `"0.5"` when
    /// the ledger sets none. Added in ABI version 3 (issue #2653).
    #[serde(default = "default_tolerance_multiplier")]
    pub tolerance_multiplier: String,
    /// Whether a posting's cost and price widen the tolerance
    /// (`option "infer_tolerance_from_cost"`). Added in ABI version 3
    /// (issue #2653).
    #[serde(default)]
    pub infer_tolerance_from_cost: bool,
    /// The experimental `option "use_total_cost_lot_matching"`
    /// (beancount#1055): whether a booked cost whose total is the one the
    /// author stated (`BookedCost::try_new_stated`) is accepted when a
    /// plugin's output is converted back, and by a native plugin that
    /// rebuilds a booked cost (`implicit_prices`, `sell_gains`).
    ///
    /// HOST-SIDE ONLY: `#[serde(skip)]`, so it never crosses the wire and the
    /// options array a WASM guest decodes is unchanged (no ABI bump). A guest
    /// always reads `false`.
    #[serde(skip)]
    pub use_total_cost_lot_matching: bool,
    /// The ledger's booking method: what an account whose `open` names none
    /// books by (`option "booking_method"`, else the host's default), as
    /// its name (`"STRICT"`, `"AVERAGE"`, ...). `None` when the host did not
    /// say; read it as `STRICT`. `implicit_prices` reads it to tell an
    /// `AVERAGE` sale from a purchase.
    ///
    /// HOST-SIDE ONLY, like `use_total_cost_lot_matching`: a guest always
    /// reads `None`.
    #[serde(skip)]
    pub booking_method: Option<String>,
}

impl Default for PluginOptions {
    /// What a ledger that sets no option has: beancount's account roots and
    /// tolerance options.
    fn default() -> Self {
        Self {
            operating_currencies: Vec::new(),
            title: None,
            account_types: PluginAccountTypes::default(),
            inferred_tolerance_default: Vec::new(),
            tolerance_multiplier: default_tolerance_multiplier(),
            infer_tolerance_from_cost: false,
            use_total_cost_lot_matching: false,
            booking_method: None,
        }
    }
}

// ============================================================================
// Plugin Errors
// ============================================================================

/// Error generated by a plugin.
///
/// Use [`PluginError::error`] or [`PluginError::warning`] to create errors,
/// and optionally chain [`PluginError::at`] to set the source location.
///
/// # Example
///
/// ```
/// use rustledger_plugin_types::{PluginError, PluginErrorSeverity};
///
/// let error = PluginError::error("Invalid transaction")
///     .at("ledger.beancount", 42);
///
/// let warning = PluginError::warning("Duplicate entry detected");
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PluginError {
    /// Error message.
    pub message: String,
    /// Source file (if known).
    pub source_file: Option<String>,
    /// Line number (if known).
    pub line_number: Option<u32>,
    /// Error severity.
    pub severity: PluginErrorSeverity,
    /// Whether the plugin could not do its work (a config it cannot use, a
    /// pattern it cannot evaluate) and returned its input as it was, rather
    /// than reporting a finding about the ledger. Set with
    /// [`PluginError::mark_failed`] by the host's native plugins; the host
    /// reports such an error as a plugin failure.
    ///
    /// Never on the wire (`serde(skip)`): the `MessagePack` array a WASM
    /// guest sends is unchanged, so the ABI is too, and a WASM or Python
    /// plugin's errors are always findings.
    #[serde(skip)]
    pub failed: bool,
}

/// Severity of a plugin error.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PluginErrorSeverity {
    /// Warning - processing continues.
    #[serde(rename = "warning")]
    Warning,
    /// Error - ledger is marked invalid.
    #[serde(rename = "error")]
    Error,
}

impl PluginError {
    /// Create a new error.
    #[must_use]
    pub fn error(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            source_file: None,
            line_number: None,
            severity: PluginErrorSeverity::Error,
            failed: false,
        }
    }

    /// Create a new warning.
    #[must_use]
    pub fn warning(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            source_file: None,
            line_number: None,
            severity: PluginErrorSeverity::Warning,
            failed: false,
        }
    }

    /// Mark this error as the plugin failing to do its work (see
    /// [`Self::failed`]).
    #[must_use]
    pub const fn mark_failed(mut self) -> Self {
        self.failed = true;
        self
    }

    /// Set the source location.
    #[must_use]
    pub fn at(mut self, file: impl Into<String>, line: u32) -> Self {
        self.source_file = Some(file.into());
        self.line_number = Some(line);
        self
    }
}

// ============================================================================
// Directive Types
// ============================================================================

/// A wrapper around directives for serialization.
///
/// This wrapper provides a uniform interface for all directive types,
/// with source location tracking for error reporting.
///
/// # Equality and Hashing Note
/// The custom [`PartialEq`] implementation skips `directive_type`, `filename`, and `lineno`
/// (location metadata and derived fields). If [`std::hash::Hash`] is ever implemented for
/// `DirectiveWrapper`, those fields must also be excluded to satisfy the `Hash`/`Eq` invariant
/// (`a == b => hash(a) == hash(b)`).
#[derive(Debug, Clone, Eq, Serialize, Deserialize)]
pub struct DirectiveWrapper {
    /// The type of directive (derived from data, not serialized to avoid duplicate keys).
    /// Will not be compared during equality check.
    #[serde(skip_serializing, default)]
    pub directive_type: String,
    /// The directive date (YYYY-MM-DD format).
    pub date: String,
    /// Source filename (for tracking through plugin processing).
    /// If None, the directive was created by a plugin.
    /// Will not be compared during equality check.
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub filename: Option<String>,
    /// Source line number (1-based).
    /// If None, the directive was created by a plugin.
    /// Will not be compared during equality check.
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub lineno: Option<u32>,
    /// Directive-specific data as a nested structure.
    #[serde(flatten)]
    pub data: DirectiveData,
}

impl PartialEq for DirectiveWrapper {
    fn eq(
        &self,
        Self {
            directive_type: _,
            date,
            filename: _,
            lineno: _,
            data,
        }: &Self,
    ) -> bool {
        self.date == *date && self.data == *data
    }
}

impl DirectiveWrapper {
    /// Returns the sort order for directive types, matching Python beancount's `SORT_ORDER`.
    ///
    /// Order ensures logical processing:
    /// - Open (-2): Accounts must be opened first
    /// - Balance (-1): Balance assertions checked before transactions
    /// - Default (0): Transactions, Commodity, Pad, Event, Note, Price, Query, Custom
    /// - Document (1): Documents recorded after transactions
    /// - Close (2): Accounts closed last
    #[must_use]
    pub const fn type_sort_order(&self) -> i8 {
        match &self.data {
            DirectiveData::Open(_) => -2,
            DirectiveData::Balance(_) => -1,
            DirectiveData::Document(_) => 1,
            DirectiveData::Close(_) => 2,
            _ => 0,
        }
    }

    /// Returns a sort key tuple matching Python beancount's `entry_sortkey()`.
    ///
    /// Sorts by: (date, `type_order`, lineno)
    #[must_use]
    pub fn sort_key(&self) -> (&str, i8, u32) {
        (
            &self.date,
            self.type_sort_order(),
            self.lineno.unwrap_or(u32::MAX),
        )
    }
}

/// Directive-specific data.
///
/// Each variant corresponds to a Beancount directive type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type")]
pub enum DirectiveData {
    /// Transaction data.
    #[serde(rename = "transaction")]
    Transaction(TransactionData),
    /// Balance assertion data.
    #[serde(rename = "balance")]
    Balance(BalanceData),
    /// Open account data.
    #[serde(rename = "open")]
    Open(OpenData),
    /// Close account data.
    #[serde(rename = "close")]
    Close(CloseData),
    /// Commodity declaration data.
    #[serde(rename = "commodity")]
    Commodity(CommodityData),
    /// Pad directive data.
    #[serde(rename = "pad")]
    Pad(PadData),
    /// Event data.
    #[serde(rename = "event")]
    Event(EventData),
    /// Note data.
    #[serde(rename = "note")]
    Note(NoteData),
    /// Document data.
    #[serde(rename = "document")]
    Document(DocumentData),
    /// Price data.
    #[serde(rename = "price")]
    Price(PriceData),
    /// Query data.
    #[serde(rename = "query")]
    Query(QueryData),
    /// Custom directive data.
    #[serde(rename = "custom")]
    Custom(CustomData),
}

// ============================================================================
// Transaction Types
// ============================================================================

/// Transaction data for serialization.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TransactionData {
    /// Transaction flag (`*` for complete, `!` for incomplete/pending).
    pub flag: String,
    /// Optional payee.
    pub payee: Option<String>,
    /// Narration/description.
    pub narration: String,
    /// Tags without the `#` prefix.
    pub tags: Vec<String>,
    /// Links without the `^` prefix.
    pub links: Vec<String>,
    /// Metadata key-value pairs.
    pub metadata: Vec<(String, MetaValueData)>,
    /// Postings.
    pub postings: Vec<PostingData>,
}

/// Source-location metadata for a posting that the host parsed from a
/// beancount file.
///
/// Plugins receive this on every parser-derived posting and **must**
/// preserve it unchanged when modifying an existing posting (the default
/// for a typical "edit one field" plugin). When a plugin synthesizes a
/// brand-new posting, leave [`PostingData::span`] as `None` and the host
/// will mark it `SYNTHESIZED_FILE_ID`.
///
/// Byte offsets are stored as `u64` so the wire format is stable
/// across 32-bit (WASM) and 64-bit (host) targets, and so very large
/// concatenated source trees (includes-of-includes) cannot silently
/// overflow. The contents are otherwise opaque to plugin code: do
/// not synthesize spans by guessing offsets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    /// Start byte offset within the file (inclusive).
    pub start: u64,
    /// End byte offset within the file (exclusive).
    pub end: u64,
    /// Source file index in the host's source map.
    pub file_id: u16,
}

/// Posting data for serialization.
///
/// # Equality and Hashing Note
/// The custom [`PartialEq`] implementation skips `span` (location metadata).
/// If [`std::hash::Hash`] is ever implemented for `PostingData`, `span` must also be
/// excluded to satisfy the `Hash`/`Eq` invariant (`a == b => hash(a) == hash(b)`).
#[derive(Debug, Clone, Eq, Serialize, Deserialize)]
pub struct PostingData {
    /// Account name (e.g., `Assets:Bank:Checking`).
    pub account: String,
    /// Units (amount + currency). None for auto-balanced postings.
    pub units: Option<AmountData>,
    /// Cost specification (for lot tracking).
    pub cost: Option<CostData>,
    /// Price annotation (@ or @@).
    pub price: Option<PriceAnnotationData>,
    /// Optional posting flag.
    pub flag: Option<String>,
    /// Posting metadata.
    pub metadata: Vec<(String, MetaValueData)>,
    /// Source location of the posting line in the file the host parsed
    /// from, if any. Plugins **must preserve** this unchanged when
    /// modifying an existing posting; set to `None` only for postings
    /// the plugin itself synthesizes. See [`SourceSpan`] for details.
    /// Will not be compared during equality check.
    #[serde(default)]
    pub span: Option<SourceSpan>,
}

/// The metadata key booking sets on a posting it interpolated.
///
/// An interpolated posting is one whose units, cost or price number booking
/// solved from the transaction's residual rather than the ledger writing
/// it. beancount's `AUTOMATIC_META`; see [`PostingData::is_interpolated`].
pub const AUTOMATIC_META: &str = "__automatic__";

impl PostingData {
    /// Whether booking interpolated this posting: solved its units, its
    /// per-unit or total cost, or its price from the transaction's
    /// residual (issue #2653).
    ///
    /// The mark is [`AUTOMATIC_META`] in the posting's metadata, as in
    /// beancount, where a plugin tests `AUTOMATIC_META in posting.meta`;
    /// presence is what counts, as there. The host sets it while plugins
    /// run and removes it once they have, so it never reaches the ledger
    /// rledger reports from; a plugin modifying a posting keeps it by
    /// keeping the posting's metadata.
    #[must_use]
    pub fn is_interpolated(&self) -> bool {
        self.metadata.iter().any(|(key, _)| key == AUTOMATIC_META)
    }
}

impl PartialEq for PostingData {
    fn eq(
        &self,
        Self {
            account,
            units,
            cost,
            price,
            flag,
            metadata,
            span: _,
        }: &Self,
    ) -> bool {
        self.account == *account
            && self.units == *units
            && self.cost == *cost
            && self.price == *price
            && self.flag == *flag
            && self.metadata == *metadata
    }
}

/// Amount data for serialization.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AmountData {
    /// Number as string (preserves precision).
    pub number: String,
    /// Currency code.
    pub currency: String,
}

/// The numeric component of a [`CostData`].
///
/// Mirrors the host's `rustledger_core::CostNumber` on the wire. The
/// per-unit vs total axes are mutually exclusive by construction —
/// pre-#1164 they were split into independent `number_per` /
/// `number_total` Option fields on `CostData`, which allowed the
/// invalid both-set state on the wire and forced every plugin to write
/// "what if both?" defensive branches. Numbers are stringly-typed for
/// arbitrary precision across the WASM boundary.
///
/// `PerUnitFromTotal` is the post-booking shape that plugins see after
/// the booker has derived a per-unit value from a `{{ total }}` spec.
/// It carries BOTH the derived per-unit AND the original total so
/// plugins that care about precision (e.g. `currency_accounts`, which
/// matches Python's `beancount.core.convert.get_cost`) can use the
/// original total rather than redividing.
///
/// Serializes as `{"kind": "per_unit", "value": "100"}` /
/// `{"kind": "total", "value": "1500"}` / `{"kind":
/// "per_unit_from_total", "per_unit": "150", "total": "300"}` — the
/// `kind`-tagged shape is shared with FFI-WASI, WASM, and Python so
/// every client language sees one wire contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CostNumberData {
    /// Per-unit cost: `{150.00 USD}`.
    PerUnit {
        /// Per-unit value.
        value: String,
    },
    /// Total cost for the posting's units: `{{ 1500.00 USD }}`.
    Total {
        /// Total value.
        value: String,
    },
    /// Compound cost as written: `{5.00 # 10.00 USD}` (beancount
    /// `compound_amount`) — per-unit AND a lump total; the cost totals
    /// `N * per_unit + total`. Plugins only see this pre-booking
    /// (synth pass); booking rewrites it to `PerUnitFromTotal`.
    Compound {
        /// Per-unit component (zero when omitted).
        per_unit: String,
        /// Lump-total component (zero when omitted).
        total: String,
    },
    /// Post-booking derived per-unit with the original total preserved.
    /// `per_unit == total / |units|` by host construction; preferring
    /// `total` for cost-basis-style reads avoids the
    /// division-then-multiplication precision loss that hits the
    /// `rust_decimal` 28-digit ceiling on long ledgers.
    PerUnitFromTotal {
        /// Derived per-unit value.
        per_unit: String,
        /// Original `{{ total }}` as written.
        total: String,
    },
}

impl CostNumberData {
    /// Per-unit value if the variant carries one ([`Self::PerUnit`] or
    /// [`Self::PerUnitFromTotal`]); `None` for raw [`Self::Total`].
    #[must_use]
    pub fn per_unit(&self) -> Option<&str> {
        match self {
            Self::PerUnit { value }
            | Self::PerUnitFromTotal {
                per_unit: value, ..
            } => Some(value),
            // Compound's effective per-unit is (N*per_unit + total)/N —
            // not derivable without units; same contract as raw Total.
            Self::Total { .. } | Self::Compound { .. } => None,
        }
    }

    /// Total value if the variant carries one ([`Self::Total`] or
    /// [`Self::PerUnitFromTotal`]); `None` for raw [`Self::PerUnit`].
    #[must_use]
    pub fn total(&self) -> Option<&str> {
        match self {
            Self::Total { value } | Self::PerUnitFromTotal { total: value, .. } => Some(value),
            // Compound's `total` field is only the lump component, not
            // the whole cost — exposing it here would recreate the #1700
            // misweighing in any consumer that treats it as the total.
            Self::PerUnit { .. } | Self::Compound { .. } => None,
        }
    }
}

/// Cost data for serialization.
///
/// Represents cost specifications like `{100 USD}` or `{100 USD, 2024-01-01, "lot1"}`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CostData {
    /// The numeric component: per-unit, total, or absent (e.g. `{}`).
    ///
    /// Pre-#1164 this was a pair of `Option<String>` fields
    /// (`number_per` and `number_total`); see [`CostNumberData`] for
    /// the rationale behind the consolidation.
    pub number: Option<CostNumberData>,
    /// Cost currency.
    pub currency: Option<String>,
    /// Acquisition date.
    pub date: Option<String>,
    /// Lot label.
    pub label: Option<String>,
    /// Merge lots flag.
    pub merge: bool,
}

/// Price annotation data.
///
/// Represents price annotations like `@ 100 USD` or `@@ 1000 USD`
/// (total price).
///
/// # Type-safe consumption (recommended)
///
/// Use [`PriceAnnotationData::view`] to get a [`PriceAnnotationView`]
/// — a typed enum that forces consumers to handle `Unit` and `Total`
/// arms exhaustively at compile time. **All new code that needs to
/// distinguish per-unit from total prices MUST use `view()`** rather
/// than reading `is_total` directly.
///
/// This struct is the wire format (kept for serialization stability
/// across the WASM plugin boundary). The `view()` enum is a shaped
/// accessor on top.
///
/// Pre-refactor (issue #992), the `implicit_prices` plugin read
/// `posting.price.amount` directly and silently ignored `is_total`,
/// emitting `@@` total amounts as per-unit prices. The fix in #997
/// added explicit handling, but the type system didn't catch the bug
/// originally because nothing forced consumers to read the bool. The
/// `view()` enum closes that loop: a missing match arm is a compile
/// error.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PriceAnnotationData {
    /// Whether this is a total price (`@@`) vs per-unit (`@`).
    ///
    /// **Prefer [`PriceAnnotationData::view`] for new code** — reading
    /// this field directly is the bug shape that produced #992
    /// (consumer ignores the field and treats every annotation as
    /// per-unit). The `view()` enum forces exhaustive handling at
    /// compile time.
    pub is_total: bool,
    /// The price amount (optional for incomplete/empty prices).
    pub amount: Option<AmountData>,
    /// The number only (for incomplete prices).
    pub number: Option<String>,
    /// The currency only (for incomplete prices).
    pub currency: Option<String>,
}

/// Typed view of a [`PriceAnnotationData`].
///
/// Each arm distinguishes per-unit (`@`) from total (`@@`) at the
/// **type level**, so a `match` on the view forces consumers to
/// handle both cases. This is the recommended way to consume price
/// annotations — see the docstring on [`PriceAnnotationData`] for the
/// motivating bug.
#[derive(Debug, Clone, Copy)]
pub enum PriceAnnotationView<'a> {
    /// `@ AMOUNT` — per-unit price with a complete amount.
    Unit(&'a AmountData),
    /// `@@ AMOUNT` — total price with a complete amount.
    ///
    /// Consumers that compute prices MUST divide by the posting's
    /// `units.number.abs()` to recover the per-unit price. See
    /// `rustledger_core::extract_per_unit_price` (in the
    /// `rustledger-core` crate; not linked because that crate is not a
    /// dependency of `rustledger-plugin-types`).
    Total(&'a AmountData),
    /// `@ NUMBER` / `@ CURRENCY` — per-unit annotation missing one
    /// or both of (number, currency).
    UnitIncomplete {
        /// The number, if present.
        number: Option<&'a str>,
        /// The currency, if present.
        currency: Option<&'a str>,
    },
    /// `@@ NUMBER` / `@@ CURRENCY` — incomplete total annotation.
    TotalIncomplete {
        /// The number, if present.
        number: Option<&'a str>,
        /// The currency, if present.
        currency: Option<&'a str>,
    },
}

impl PriceAnnotationData {
    /// Get a typed view that distinguishes per-unit from total at
    /// the type level. **Use this for new code that needs to handle
    /// the price differently based on `@` vs `@@`.**
    ///
    /// Returns one of four variants — a missing match arm at the
    /// consumer becomes a compile error, eliminating the class of
    /// bug that produced issue #992.
    #[must_use]
    pub fn view(&self) -> PriceAnnotationView<'_> {
        match (self.is_total, &self.amount) {
            (false, Some(a)) => PriceAnnotationView::Unit(a),
            (true, Some(a)) => PriceAnnotationView::Total(a),
            (false, None) => PriceAnnotationView::UnitIncomplete {
                number: self.number.as_deref(),
                currency: self.currency.as_deref(),
            },
            (true, None) => PriceAnnotationView::TotalIncomplete {
                number: self.number.as_deref(),
                currency: self.currency.as_deref(),
            },
        }
    }
}

// ============================================================================
// Metadata Types
// ============================================================================

/// Metadata value for serialization.
///
/// Metadata can hold various types of values, preserving type information
/// for accurate round-tripping.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", content = "value")]
pub enum MetaValueData {
    /// String value.
    #[serde(rename = "string")]
    String(String),
    /// Number value (as string to preserve precision).
    #[serde(rename = "number")]
    Number(String),
    /// Date value (YYYY-MM-DD).
    #[serde(rename = "date")]
    Date(String),
    /// Account reference.
    #[serde(rename = "account")]
    Account(String),
    /// Currency reference.
    #[serde(rename = "currency")]
    Currency(String),
    /// Tag reference.
    #[serde(rename = "tag")]
    Tag(String),
    /// Link reference.
    #[serde(rename = "link")]
    Link(String),
    /// Amount value.
    #[serde(rename = "amount")]
    Amount(AmountData),
    /// Boolean value.
    #[serde(rename = "bool")]
    Bool(bool),
}

// ============================================================================
// Other Directive Types
// ============================================================================

/// Balance assertion data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BalanceData {
    /// Account name.
    pub account: String,
    /// Expected balance.
    pub amount: AmountData,
    /// Tolerance for balance check.
    pub tolerance: Option<String>,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Open account data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpenData {
    /// Account name.
    pub account: String,
    /// Allowed currencies (empty means any currency).
    pub currencies: Vec<String>,
    /// Booking method (FIFO, LIFO, etc.).
    pub booking: Option<String>,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Close account data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CloseData {
    /// Account name.
    pub account: String,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Commodity declaration data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CommodityData {
    /// Currency code.
    pub currency: String,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Pad directive data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PadData {
    /// Account to pad.
    pub account: String,
    /// Source account for padding.
    pub source_account: String,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Event data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EventData {
    /// Event type.
    pub event_type: String,
    /// Event value.
    pub value: String,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Note data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NoteData {
    /// Account name.
    pub account: String,
    /// Note comment.
    pub comment: String,
    /// Tags attached to the note (without `#`), from the note's header or
    /// a `pushtag` block. Added in ABI version 2 (issue #2573): before it a
    /// note passing through a plugin lost its tags.
    #[serde(default)]
    pub tags: Vec<String>,
    /// Links attached to the note (without `^`). Added in ABI version 2
    /// (issue #2573).
    #[serde(default)]
    pub links: Vec<String>,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Document data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DocumentData {
    /// Account name.
    pub account: String,
    /// Document path.
    pub path: String,
    /// Tags attached to the document directive. Added to core
    /// `Document` in #1144; plumbed through the plugin layer in
    /// #1214 (was previously dropped on both legs of the round-trip).
    #[serde(default)]
    pub tags: Vec<String>,
    /// Links attached to the document directive (issue #1144).
    #[serde(default)]
    pub links: Vec<String>,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Price directive data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PriceData {
    /// Currency being priced.
    pub currency: String,
    /// Price amount.
    pub amount: AmountData,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Query directive data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QueryData {
    /// Query name.
    pub name: String,
    /// Query string (BQL).
    pub query: String,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

/// Custom directive data.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CustomData {
    /// Custom type (first value after `custom` keyword).
    pub custom_type: String,
    /// Values preserving their types.
    pub values: Vec<MetaValueData>,
    /// Metadata key-value pairs.
    #[serde(default)]
    pub metadata: Vec<(String, MetaValueData)>,
}

// ============================================================================
// Importer ABI (wave 2.3: WASM-loaded importers)
// ============================================================================
//
// These types are the wire format spoken between the rustledger host and
// a WASM-loaded importer plugin (e.g. `rustledger-importer-mt940.wasm`).
//
// # Sandbox model
//
// WASM importers run in the same locked-down sandbox as directive plugins
// (no filesystem, no network, no environment, no syscalls). The host reads
// the source file and passes its bytes via [`ImporterInput::content`] —
// the WASM importer does NOT open the file itself.
//
// # MessagePack contract
//
// All ABI types travel between host and guest as MessagePack-encoded byte
// slices via `rmp_serde`. We use rmp-serde's **default positional struct
// encoding** (compact arrays of values, no field names on the wire). This
// is faster and smaller than map encoding at the cost of being strict
// about field order.
//
// # Versioning
//
// We do not maintain wire-format backward compatibility. Any field
// addition, removal, reorder, or type change is a major-version break
// for the WASM ABI. Users of WASM importer modules are expected to
// rebuild their importer against the host version they're targeting —
// the host's ABI version (exposed via `wave-2.3 release notes`) is the
// authoritative reference.
//
// Rationale: pre-v1.0 we ship structural changes freely; locking serde
// `default`-tolerance into v1.0 would force every future ABI evolution
// to be additive and live with a growing tail of compat shims. We'd
// rather bump majors.

/// Wire-format input passed from the host to a WASM importer's
/// `extract` / `extract_enriched` entry point.
///
/// # `options` design note
///
/// The `options` map is `String -> String`. Values that are
/// semantically numbers, booleans, or other types (e.g.
/// `skip_rows = 5`, `has_header = true`, `delimiter = ","`) are
/// string-encoded on the host side and parsed by the WASM importer.
/// This keeps the WASM ABI minimal (no `serde_json::Value` or `rmpv`
/// dep in the guest crate) at the cost of pushing string parsing into
/// every importer. A future additive field (`options_typed`) could
/// carry typed values if needed; not in v1.0 scope.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImporterInput {
    /// Source file path. Informational only — the WASM sandbox cannot
    /// open this. Used for diagnostics and fingerprint generation.
    pub path: String,
    /// File content bytes. The host reads the file and forwards the
    /// bytes here so the WASM importer doesn't need filesystem access.
    pub content: Vec<u8>,
    /// Target account for imported transactions
    /// (from `ImporterConfig.account`).
    pub account: String,
    /// Currency for amounts (from `ImporterConfig.currency`).
    pub currency: Option<String>,
    /// Free-form importer-specific options. The host serializes
    /// `importers.toml` entries' arbitrary fields into this map; the
    /// WASM importer reads the keys it knows about. Keeps the
    /// wire format independent of any host-side config struct shape.
    /// See the type-level doc for the string-encoding trade-off.
    pub options: std::collections::HashMap<String, String>,
}

/// Wire-format input to a WASM importer's `identify` entry point.
///
/// The WASM importer answers "do I handle this file?" based on the
/// path (typically extension) alone — `extract` is the path that
/// gets file content.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdentifyInput {
    /// Source file path. Informational only, same as
    /// [`ImporterInput::path`].
    pub path: String,
}

/// Wire-format output from a WASM importer's `identify`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdentifyOutput {
    /// True if this importer handles the file at `IdentifyInput.path`.
    pub matches: bool,
}

/// Wire-format output from a WASM importer's `metadata` entry point.
/// Returned once at load time and cached by the host registry — used
/// for `Importer::name()` and `Importer::description()` on the wrapper.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MetadataOutput {
    /// Importer name (e.g. `"MT940"`, `"FinTS"`). Used by the registry
    /// for `find_by_name` lookups.
    pub name: String,
    /// Human-readable description for `--list-importers` and similar.
    pub description: String,
}

// ----------------------------------------------------------------------------
// Row outcomes (#3398)
// ----------------------------------------------------------------------------

/// Why an importer reports something about its input: a row it skipped or
/// could not read, a row it imported with a warning, or something about the
/// statement as a whole.
///
/// One list for every importer and for the feed conversion, so the same
/// reason has the same code whichever path produced it (a zero amount is
/// [`ImportCode::ZeroAmount`] from a CSV row and from a bank feed). The
/// built-in importers, `rledger extract` (its notes and `ag-rledger`'s
/// records), the WIT component, and WASM importers (as the string
/// [`ImportCode::code`]) all use it. It lives here, in the crate a WASM
/// importer builds against, so a guest names its reasons with the same
/// list as the host.
///
/// - [`ImportCode::code`] is the stable name. A code is never renamed and
///   never reused for another reason; the message that goes with it is not
///   stable.
/// - [`ImportCode::status`] is fixed per code, so a caller derives what
///   happened to the row from the code alone.
/// - Reasons will be added, so match with a wildcard arm.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[non_exhaustive]
pub enum ImportCode {
    /// The row is not a well-formed record of the file: a CSV row with the
    /// wrong number of cells, or broken quoting.
    RowMalformed,
    /// The row's date does not parse with the configured format.
    InvalidDate,
    /// The row's amount (or a debit or credit cell) does not parse.
    InvalidAmount,
    /// The row's currency cell is not a commodity.
    InvalidCurrency,
    /// Nothing says what the row is denominated in: its currency cell is
    /// blank and the importer configures no currency.
    NoCurrency,
    /// A column the configuration names cannot be read on this row (not in
    /// the header, or past the row's last cell).
    ColumnUnreadable,
    /// The row's date cell is blank, as on a footer or a separator row.
    BlankDate,
    /// The row moves no money and zero amounts are skipped
    /// (`--include-zero-amounts` keeps them).
    ZeroAmount,
    /// The source marks the transaction pending.
    Pending,
    /// The source marks the transaction as information only.
    InformationOnly,
    /// The transaction has no date to use.
    NoDate,
    /// Control characters in the row's text were replaced; the row was
    /// imported.
    TextNeutralized,
    /// The row's transaction id is on another row too. The row was
    /// imported, but dedup trusts an equal id as the same transaction.
    RepeatedTransactionId,
    /// Several statements state a closing balance and the import has one
    /// account, so no balance assertion was written. The diagnostic's
    /// count is the number of statements.
    BalanceOmittedMultipleStatements,
    /// The statement's closing balance lacks its amount or its date, or one
    /// of them does not parse, so no balance assertion was written.
    BalanceOmittedPartial,
    /// The statement states a closing balance but no transaction was
    /// imported, so no balance assertion was written: there is nothing for
    /// it to prove complete.
    BalanceOmittedNoTransactions,
    /// The statement describes the other side of the balance sheet from
    /// the account it is imported into, so every sign may be inverted.
    AccountKindMismatch,
    /// The transaction is dated after today; it was imported as given.
    FutureDate,
    /// The transaction's id makes no link (it has no letter or digit), so
    /// it was imported without one and a re-import matches it by date,
    /// amount and text.
    NoLink,
    /// A balance the source states is dated after today.
    BalanceFutureDate,
    /// A balance the source states is too old to check against the ledger
    /// (before the account's newest posted transaction, or well before the
    /// source's newest date), so it was not checked.
    BalanceOmittedStale,
    /// The source reported an error alongside its (partial) result.
    SourceError,
    /// The source sent a message for the user.
    SourceMessage,
    /// Accounts of the source that no ledger account maps: one diagnostic
    /// naming them all, the same every run until they are mapped or
    /// ignored.
    AccountUnmapped,
    /// One account of the source that no ledger account maps, with what to
    /// add to its `open` to import it.
    AccountUnmappedDetail,
    /// A mapped account that the source's result does not include.
    AccountNotRefreshed,
    /// An account of the source mapped to an ignored or closed ledger
    /// account, so nothing of it was imported.
    AccountExcluded,
    /// A message from an importer that gives no reason code (a WASM
    /// importer's text warning), or a code this host does not know.
    ImporterReported,
}

/// What happened to the row (or the statement) an [`ImportCode`] is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ImportStatus {
    /// The row produced a directive; the diagnostic is a warning about it.
    Accepted,
    /// The row was read and deliberately not imported (a policy, such as
    /// skipping zero amounts).
    Skipped,
    /// The row could not be read, so it produced nothing.
    Rejected,
    /// About the statement as a whole, not a row. For a bank feed, about
    /// the snapshot or one of its accounts as a whole (an error the source
    /// reported, an account no ledger account maps, a balance not checked).
    Statement,
    /// Unknown: the importer gave text without a reason code.
    Reported,
}

impl ImportStatus {
    /// The status as a lower-case word (`accepted`, `skipped`,
    /// `rejected`, `statement`, `reported`), as the WIT component reports
    /// it.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Skipped => "skipped",
            Self::Rejected => "rejected",
            Self::Statement => "statement",
            Self::Reported => "reported",
        }
    }

    /// Whether a row with this status produced nothing: it was skipped or
    /// rejected. Every input row of a built-in importer either produced a
    /// directive or has exactly one diagnostic with such a status.
    #[must_use]
    pub const fn is_row_dropped(self) -> bool {
        matches!(self, Self::Skipped | Self::Rejected)
    }
}

impl ImportCode {
    /// Every code, in declaration order.
    pub const ALL: &'static [Self] = &[
        Self::RowMalformed,
        Self::InvalidDate,
        Self::InvalidAmount,
        Self::InvalidCurrency,
        Self::NoCurrency,
        Self::ColumnUnreadable,
        Self::BlankDate,
        Self::ZeroAmount,
        Self::Pending,
        Self::InformationOnly,
        Self::NoDate,
        Self::TextNeutralized,
        Self::RepeatedTransactionId,
        Self::BalanceOmittedMultipleStatements,
        Self::BalanceOmittedPartial,
        Self::BalanceOmittedNoTransactions,
        Self::AccountKindMismatch,
        Self::FutureDate,
        Self::NoLink,
        Self::BalanceFutureDate,
        Self::BalanceOmittedStale,
        Self::SourceError,
        Self::SourceMessage,
        Self::AccountUnmapped,
        Self::AccountUnmappedDetail,
        Self::AccountNotRefreshed,
        Self::AccountExcluded,
        Self::ImporterReported,
    ];

    /// The stable `SCREAMING_SNAKE` name of the code. Never renamed, never
    /// reused.
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::RowMalformed => "ROW_MALFORMED",
            Self::InvalidDate => "INVALID_DATE",
            Self::InvalidAmount => "INVALID_AMOUNT",
            Self::InvalidCurrency => "INVALID_CURRENCY",
            Self::NoCurrency => "NO_CURRENCY",
            Self::ColumnUnreadable => "COLUMN_UNREADABLE",
            Self::BlankDate => "BLANK_DATE",
            Self::ZeroAmount => "ZERO_AMOUNT",
            Self::Pending => "PENDING",
            Self::InformationOnly => "INFORMATION_ONLY",
            Self::NoDate => "NO_DATE",
            Self::TextNeutralized => "TEXT_NEUTRALIZED",
            Self::RepeatedTransactionId => "REPEATED_TRANSACTION_ID",
            Self::BalanceOmittedMultipleStatements => "BALANCE_OMITTED_MULTIPLE_STATEMENTS",
            Self::BalanceOmittedPartial => "BALANCE_OMITTED_PARTIAL",
            Self::BalanceOmittedNoTransactions => "BALANCE_OMITTED_NO_TRANSACTIONS",
            Self::AccountKindMismatch => "ACCOUNT_KIND_MISMATCH",
            Self::FutureDate => "FUTURE_DATE",
            Self::NoLink => "NO_LINK",
            Self::BalanceFutureDate => "BALANCE_FUTURE_DATE",
            Self::BalanceOmittedStale => "BALANCE_OMITTED_STALE",
            Self::SourceError => "SOURCE_ERROR",
            Self::SourceMessage => "SOURCE_MESSAGE",
            Self::AccountUnmapped => "ACCOUNT_UNMAPPED",
            Self::AccountUnmappedDetail => "ACCOUNT_UNMAPPED_DETAIL",
            Self::AccountNotRefreshed => "ACCOUNT_NOT_REFRESHED",
            Self::AccountExcluded => "ACCOUNT_EXCLUDED",
            Self::ImporterReported => "IMPORTER_REPORTED",
        }
    }

    /// The code named `code`, or `None` for a name this version does not
    /// know.
    #[must_use]
    pub fn from_code(code: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|c| c.code() == code)
    }

    /// What happened to the row the code is about. Fixed per code.
    #[must_use]
    pub const fn status(self) -> ImportStatus {
        match self {
            Self::RowMalformed
            | Self::InvalidDate
            | Self::InvalidAmount
            | Self::InvalidCurrency
            | Self::NoCurrency
            | Self::ColumnUnreadable => ImportStatus::Rejected,
            Self::BlankDate
            | Self::ZeroAmount
            | Self::Pending
            | Self::InformationOnly
            | Self::NoDate => ImportStatus::Skipped,
            Self::TextNeutralized
            | Self::RepeatedTransactionId
            | Self::FutureDate
            | Self::NoLink => ImportStatus::Accepted,
            Self::BalanceOmittedMultipleStatements
            | Self::BalanceOmittedPartial
            | Self::BalanceOmittedNoTransactions
            | Self::AccountKindMismatch
            | Self::BalanceFutureDate
            | Self::BalanceOmittedStale
            | Self::SourceError
            | Self::SourceMessage
            | Self::AccountUnmapped
            | Self::AccountUnmappedDetail
            | Self::AccountNotRefreshed
            | Self::AccountExcluded => ImportStatus::Statement,
            Self::ImporterReported => ImportStatus::Reported,
        }
    }
}

impl std::fmt::Display for ImportCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.code())
    }
}

/// Where in the input file a directive or a diagnostic comes from.
///
/// Also the wire format: a WASM importer returns these in
/// [`ImporterOutput::sources`] and [`ImporterDiagnostic::source`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[non_exhaustive]
pub enum SourceRef {
    /// A data row of a tabular file (CSV).
    Row {
        /// The 1-based data-row ordinal: the header is not counted, the rows
        /// `skip_rows` skips are. The number in a warning's `Row <n>:`.
        /// Stable when the header changes.
        row: u32,
        /// The 1-based physical line the row starts on, which is what an
        /// editor shows (a quoted cell can span lines), when known.
        line: Option<u32>,
    },
    /// A transaction of a structured statement (an OFX `STMTTRN`).
    Transaction {
        /// The transaction's 1-based position in the file. Stable within
        /// one file only.
        index: u32,
        /// The bank's id for it (an OFX `FITID`), when it gave one: the key
        /// that is stable across downloads.
        id: Option<String>,
    },
}

impl SourceRef {
    /// A data row, at `line` when known.
    #[must_use]
    pub const fn row(row: u32, line: Option<u32>) -> Self {
        Self::Row { row, line }
    }

    /// A statement transaction, with the bank's id when it gave one.
    #[must_use]
    pub const fn transaction(index: u32, id: Option<String>) -> Self {
        Self::Transaction { index, id }
    }

    /// The 1-based physical line, when the source has one.
    #[must_use]
    pub const fn line(&self) -> Option<u32> {
        match self {
            Self::Row { line, .. } => *line,
            Self::Transaction { .. } => None,
        }
    }

    /// The row ordinal or the transaction index: the number a summary
    /// lists.
    #[must_use]
    pub const fn ordinal(&self) -> u32 {
        match self {
            Self::Row { row, .. } => *row,
            Self::Transaction { index, .. } => *index,
        }
    }
}

/// A coded diagnostic as a WASM importer returns it (ABI 4).
///
/// `code` is an [`ImportCode::code`] string rather than the enum, so a
/// guest built against a newer list still decodes on an older host: the
/// host reports a code it does not know as `IMPORTER_REPORTED`, keeping the
/// guest's code in the message.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImporterDiagnostic {
    /// The reason: an [`ImportCode::code`] string.
    pub code: String,
    /// The row or transaction it is about; `None` for the statement as a
    /// whole.
    pub source: Option<SourceRef>,
    /// The index, in the output's directives, of the directive it is about,
    /// for a row that was imported with a warning.
    pub directive: Option<u32>,
    /// How many of the thing the code is about there are, when it is about
    /// several (the statements of `BALANCE_OMITTED_MULTIPLE_STATEMENTS`).
    pub count: Option<u32>,
    /// What happened, for a human. Not stable.
    pub message: String,
}

impl ImporterDiagnostic {
    /// A diagnostic with `code` and `message`, about nothing in particular.
    #[must_use]
    pub fn new(code: ImportCode, message: impl Into<String>) -> Self {
        Self {
            code: code.code().to_string(),
            source: None,
            directive: None,
            count: None,
            message: message.into(),
        }
    }

    /// About `source`.
    #[must_use]
    pub fn at(mut self, source: SourceRef) -> Self {
        self.source = Some(source);
        self
    }

    /// About the directive at `index` in the output's directives.
    #[must_use]
    pub const fn for_directive(mut self, index: u32) -> Self {
        self.directive = Some(index);
        self
    }

    /// With a count.
    #[must_use]
    pub const fn with_count(mut self, count: u32) -> Self {
        self.count = Some(count);
        self
    }
}

/// Wire-format output returned from a WASM importer's `extract`.
///
/// Since ABI 4 an importer can account for every input row: each directive
/// has its row in `sources`, and each row that produced nothing has one
/// diagnostic in `diagnostics` whose code is skipped or rejected. Set
/// `rows_accounted` when it does; otherwise the host reports the result as
/// "outcomes not tracked", so a missing report never reads as "nothing was
/// skipped".
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ImporterOutput {
    /// Extracted directives.
    pub directives: Vec<DirectiveWrapper>,
    /// Warnings encountered during extraction (non-fatal), as text. The
    /// host reports each as `IMPORTER_REPORTED`; prefer `diagnostics`.
    pub warnings: Vec<String>,
    /// Fatal-but-recoverable errors (e.g. malformed individual rows
    /// the importer chose to skip rather than abort on). Distinct from
    /// `warnings` (informational) and from a WASM trap (which the host
    /// surfaces as an `anyhow::Error`). The host reports each as
    /// `IMPORTER_REPORTED`; prefer `diagnostics`.
    pub errors: Vec<PluginError>,
    /// The input row each directive came from, parallel to `directives`
    /// (ABI 4). Empty when the importer does not say; otherwise exactly
    /// as long as `directives`, with `None` for a directive no single row
    /// produced (a balance assertion from a statement total).
    pub sources: Vec<Option<SourceRef>>,
    /// Coded diagnostics (ABI 4): one per row skipped or rejected, and any
    /// warnings about an imported row or about the statement.
    pub diagnostics: Vec<ImporterDiagnostic>,
    /// Whether every input row is accounted for (ABI 4): it produced a
    /// directive whose `sources` entry names it, or it has exactly one
    /// diagnostic whose code is skipped or rejected.
    pub rows_accounted: bool,
}

impl ImporterOutput {
    /// Create an output with no warnings or errors.
    #[must_use]
    pub const fn new(directives: Vec<DirectiveWrapper>) -> Self {
        Self {
            directives,
            warnings: Vec::new(),
            errors: Vec::new(),
            sources: Vec::new(),
            diagnostics: Vec::new(),
            rows_accounted: false,
        }
    }

    /// Empty result with no directives, no warnings, no errors.
    #[must_use]
    pub const fn empty() -> Self {
        Self::new(Vec::new())
    }
}

// ----------------------------------------------------------------------------
// Transaction ids for dedup (#2519)
// ----------------------------------------------------------------------------

/// Link prefix marking a transaction id assigned by a WASM importer's source
/// format. The full link is `wasm-<importer>/<id>`; build it with
/// [`wasm_id_link`] rather than by hand.
///
/// `rledger extract --existing` treats a shared id link as identity (with
/// equal money), exactly as it does the built-in importers' `^ofx-<FITID>`
/// and `^csv-<id>` links. Each importer gets its own namespace,
/// `wasm-<importer>/`: ids are only compared within one, so switching a
/// bank's statements from one importer (or format) to another falls back to
/// comparing text instead of calling every transaction new.
///
/// A convention rather than a field on [`ImporterOutput`] on purpose: the
/// output types have public fields and are built with struct literals in
/// importer code (`EnrichedImporterOutput` has no constructor), so a new
/// field would break every importer's source. A link is already a field
/// every transaction carries.
pub const WASM_ID_LINK_PREFIX: &str = "wasm-";

/// Render a source transaction id as a beancount link under `prefix`, or
/// `None` if nothing usable survives.
///
/// Links lex as `\^[a-zA-Z0-9-_/.]+`, and a source's id is an opaque string
/// that need not respect that. Anything outside the set becomes `-`, so the
/// emitted ledger re-parses. Leading and trailing whitespace is dropped, and
/// an id with no letter or digit left (`...`, `__/__`) is `None`: a link
/// every such transaction shares would be worse than none.
///
/// Two different ids collide after sanitizing when they differ only in
/// characters that all map to `-` (`a b` and `a:b`). Dedup therefore treats
/// an equal id link as identity only when the account, commodity and amount
/// also agree, so a collision cannot drop a different transaction.
///
/// This is the one sanitizer for every importer's id links: the built-in OFX
/// and CSV importers reach it through `rustledger_ops::dedup::id_link`, and
/// a WASM importer through [`wasm_id_link`].
///
/// # Example
///
/// ```
/// use rustledger_plugin_types::id_link;
///
/// assert_eq!(id_link("csv-", " tx_00A1 ").as_deref(), Some("csv-tx_00A1"));
/// assert_eq!(id_link("csv-", "a b:c").as_deref(), Some("csv-a-b-c"));
/// assert_eq!(id_link("csv-", "  "), None);
/// ```
#[must_use]
pub fn id_link(prefix: &str, raw: &str) -> Option<String> {
    let cleaned: String = raw
        .trim()
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '/' | '.') {
                c
            } else {
                '-'
            }
        })
        .collect();
    // `-` is not the only separator that survives: `.`, `_` and `/` are all
    // in the link charset, so require a character that identifies something.
    if !cleaned.chars().any(|c| c.is_ascii_alphanumeric()) {
        return None;
    }
    Some(format!("{prefix}{cleaned}"))
}

/// The link a WASM importer adds to a transaction to give it the source's
/// transaction id, so `rledger extract --existing` recognizes it on a
/// re-import (#2519): `wasm-<importer>/<id>`.
///
/// `importer` names the namespace and should be the importer's `name` (the
/// one given to `wasm_importer_main!`). It is encoded **injectively**, so two
/// different names can never share a namespace: ASCII letters (case kept),
/// digits, `-` and `.` are kept, and every other byte, `_` and `/` included,
/// becomes `_` and two hex digits (`My Bank` is `My_20Bank`, `a/b` is
/// `a_2Fb`, `a_b` is `a_5Fb`). A sanitizing map that turned all of those into
/// `-` would put `My Bank` and `my-bank` in one namespace, where one
/// importer's id could match the other's and drop a different transaction.
/// `raw` is sanitized as [`id_link`] does (ids that differ only in
/// characters it maps to `-` can collide; dedup then still requires the same
/// account, commodity and amount). `None` when the name is empty or the id
/// has no letter or digit, in which case add no link: the transaction then
/// dedups by date, amount and text.
///
/// Push the result onto the transaction's `links` (without a `^`):
///
/// ```
/// use rustledger_plugin_types::wasm_id_link;
///
/// assert_eq!(
///     wasm_id_link("MT940", " 2024/0001 ").as_deref(),
///     Some("wasm-MT940/2024/0001")
/// );
/// assert_eq!(wasm_id_link("My Bank", "a:b").as_deref(), Some("wasm-My_20Bank/a-b"));
/// assert_ne!(wasm_id_link("My Bank", "1"), wasm_id_link("My-Bank", "1"));
/// assert_eq!(wasm_id_link("MT940", "--"), None);
/// assert_eq!(wasm_id_link("", "123"), None);
/// ```
///
/// The id must be unique per transaction in the source, and stable across
/// downloads: dedup trusts an equal id with equal money as the same
/// transaction on any date.
#[must_use]
pub fn wasm_id_link(importer: &str, raw: &str) -> Option<String> {
    if importer.is_empty() {
        return None;
    }
    let name = escape_link_component(importer);
    id_link(&format!("{WASM_ID_LINK_PREFIX}{name}/"), raw)
}

/// `raw` encoded **injectively** in the link charset.
///
/// ASCII letters (case kept), digits, `-` and `.` are kept, and every other
/// byte (of its UTF-8), `_` and `/` included, becomes `_` and two uppercase
/// hex digits. Two different strings never encode the same, and the usual
/// ids and names (letters, digits, `-`) read unchanged.
///
/// It names a [`wasm_id_link`] namespace, and the id part of a feed link
/// (`rustledger_ops::feed::feed_id_link`), where two ids that a lossy
/// sanitizer would map to one link would be taken for one transaction.
///
/// ```
/// use rustledger_plugin_types::escape_link_component;
///
/// assert_eq!(escape_link_component("TRN-1.a"), "TRN-1.a");
/// assert_eq!(escape_link_component("TRN 1"), "TRN_201");
/// assert_eq!(escape_link_component("TRN:1"), "TRN_3A1");
/// assert_eq!(escape_link_component("a_b/c"), "a_5Fb_2Fc");
/// ```
#[must_use]
pub fn escape_link_component(raw: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(raw.len());
    for byte in raw.bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.') {
            out.push(char::from(byte));
        } else {
            // Infallible: writing to a String.
            let _ = write!(out, "_{byte:02X}");
        }
    }
    out
}

/// Wire-format output returned from a WASM importer's
/// `extract_enriched`. Each directive is paired with per-directive
/// categorization metadata.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EnrichedImporterOutput {
    /// Directive–enrichment pairs, parallel to `ImporterOutput.directives`.
    pub entries: Vec<(DirectiveWrapper, EnrichmentWrapper)>,
    /// Warnings encountered during extraction (non-fatal).
    pub warnings: Vec<String>,
    /// Fatal-but-recoverable errors. Same semantics as
    /// [`ImporterOutput::errors`].
    pub errors: Vec<PluginError>,
    /// The input row each entry came from, parallel to `entries` (ABI 4).
    /// Same semantics as [`ImporterOutput::sources`].
    pub sources: Vec<Option<SourceRef>>,
    /// Coded diagnostics (ABI 4). Same semantics as
    /// [`ImporterOutput::diagnostics`]; `directive` indexes `entries`.
    pub diagnostics: Vec<ImporterDiagnostic>,
    /// Whether every input row is accounted for (ABI 4). Same semantics as
    /// [`ImporterOutput::rows_accounted`].
    pub rows_accounted: bool,
}

/// Wire-format counterpart to `rustledger_ops::enrichment::Enrichment`.
///
/// Kept here (rather than in `rustledger-ops`) so the importer ABI is
/// self-contained — WASM importers depend on `rustledger-plugin-types`
/// and shouldn't pull in the larger `rustledger-ops` graph just for an
/// enrichment definition. The host converts between the two shapes at
/// the trait boundary.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EnrichmentWrapper {
    /// Index of the directive this enrichment applies to (parallel to
    /// `EnrichedImporterOutput.entries`).
    pub directive_index: usize,
    /// Confidence score for the primary categorization (0.0 to 1.0).
    pub confidence: f64,
    /// How the primary categorization was determined. String-encoded
    /// to avoid pinning the `CategorizationMethod` enum's exact variant
    /// set into the wire format. Must match
    /// `CategorizationMethod::as_meta_value()` in `rustledger-ops`:
    /// `"rule"`, `"merchant-dict"`, `"ml"`, `"llm"`, `"default"`,
    /// `"manual"`. (Note: `merchant-dict` uses a hyphen, not an
    /// underscore — the host string-matches against
    /// `as_meta_value()`'s output, so the wire format must agree.)
    pub method: String,
    /// Other possible categorizations, sorted by confidence descending.
    pub alternatives: Vec<AlternativeWrapper>,
    /// Stable fingerprint for deduplication, serialized as a hex string.
    pub fingerprint: Option<String>,
}

/// Wire-format counterpart to `rustledger_ops::enrichment::Alternative`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlternativeWrapper {
    /// Account this alternative would assign.
    pub account: String,
    /// Confidence score for this alternative (0.0 to 1.0).
    pub confidence: f64,
    /// How this alternative was determined. Same encoding rules as
    /// [`EnrichmentWrapper::method`].
    pub method: String,
}

// ============================================================================
// Utility Functions
// ============================================================================

/// Sort directives using beancount's standard ordering.
///
/// This matches Python beancount's `entry_sortkey()`:
/// 1. Primary: date
/// 2. Secondary: directive type (Open, Balance, default, Document, Close)
/// 3. Tertiary: line number (preserves file order for same-date, same-type entries)
pub fn sort_directives(directives: &mut [DirectiveWrapper]) {
    directives.sort_by(|a, b| a.sort_key().cmp(&b.sort_key()));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn op_coverage_accepts_complete_cover_and_rejects_violations() {
        use PluginOp::{Delete, Keep};
        // Every input index covered exactly once.
        assert!(validate_op_coverage(3, &[Keep(0), Delete(1), Keep(2)]).is_ok());
        // No input, no ops: trivially complete.
        assert!(validate_op_coverage(0, &[]).is_ok());
        // Out-of-bounds index.
        assert!(
            validate_op_coverage(2, &[Keep(0), Keep(2)])
                .unwrap_err()
                .contains("out-of-bounds")
        );
        // Same index referenced twice.
        assert!(
            validate_op_coverage(2, &[Keep(0), Delete(0)])
                .unwrap_err()
                .contains("more than once")
        );
        // An input directive omitted entirely.
        assert!(
            validate_op_coverage(2, &[Keep(0)])
                .unwrap_err()
                .contains("omitted")
        );
    }

    #[test]
    fn test_directive_wrapper_ignores_directive_type_filename_and_lineno_in_partial_eq() {
        let dir_a = DirectiveWrapper {
            directive_type: "transaction".to_string(),
            date: "2024-01-01".to_string(),
            filename: Some("file_a.beancount".to_string()),
            lineno: Some(10),
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec!["USD".to_string()],
                booking: None,
                metadata: vec![],
            }),
        };

        let dir_b = DirectiveWrapper {
            directive_type: "open".to_string(),
            date: "2024-01-01".to_string(),
            filename: Some("file_b.beancount".to_string()),
            lineno: Some(999),
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec!["USD".to_string()],
                booking: None,
                metadata: vec![],
            }),
        };

        let dir_none = DirectiveWrapper {
            directive_type: "transaction".to_string(),
            date: "2024-01-01".to_string(),
            filename: None,
            lineno: None,
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec!["USD".to_string()],
                booking: None,
                metadata: vec![],
            }),
        };

        assert_eq!(dir_a, dir_b);
        assert_eq!(dir_a, dir_none);
    }

    #[test]
    fn test_posting_data_ignores_span_in_partial_eq() {
        let span_a = SourceSpan {
            start: 10,
            end: 50,
            file_id: 1,
        };
        let span_b = SourceSpan {
            start: 100,
            end: 200,
            file_id: 2,
        };

        let posting_a = PostingData {
            account: "Expenses:Food".to_string(),
            units: Some(AmountData {
                number: "12.50".to_string(),
                currency: "USD".to_string(),
            }),
            cost: None,
            price: None,
            flag: None,
            metadata: vec![],
            span: Some(span_a),
        };

        let posting_b = PostingData {
            account: "Expenses:Food".to_string(),
            units: Some(AmountData {
                number: "12.50".to_string(),
                currency: "USD".to_string(),
            }),
            cost: None,
            price: None,
            flag: None,
            metadata: vec![],
            span: Some(span_b),
        };

        let posting_none = PostingData {
            account: "Expenses:Food".to_string(),
            units: Some(AmountData {
                number: "12.50".to_string(),
                currency: "USD".to_string(),
            }),
            cost: None,
            price: None,
            flag: None,
            metadata: vec![],
            span: None,
        };

        // Postings with different or missing spans must compare equal
        assert_eq!(posting_a, posting_b, "different spans must compare equal");
        assert_eq!(
            posting_a, posting_none,
            "Some vs None span must compare equal"
        );

        // Differing in an actual field (e.g. account) must compare not equal
        let posting_diff = PostingData {
            account: "Expenses:Groceries".to_string(),
            units: Some(AmountData {
                number: "12.50".to_string(),
                currency: "USD".to_string(),
            }),
            cost: None,
            price: None,
            flag: None,
            metadata: vec![],
            span: Some(span_a),
        };
        assert_ne!(
            posting_a, posting_diff,
            "differing in account must compare not equal"
        );
    }

    #[test]
    fn test_partial_eq_both_directions() {
        let dir1 = DirectiveWrapper {
            directive_type: "open".to_string(),
            date: "2024-01-01".to_string(),
            filename: Some("main.beancount".to_string()),
            lineno: Some(10),
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec!["USD".to_string()],
                booking: None,
                metadata: vec![],
            }),
        };
        let dir2 = DirectiveWrapper {
            // Incorrect, to verify the PartialEq behavior.
            directive_type: "transaction".to_string(),
            date: "2024-01-01".to_string(),
            filename: Some("other.beancount".to_string()),
            lineno: Some(20),
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec!["USD".to_string()],
                booking: None,
                metadata: vec![],
            }),
        };
        let dir3 = DirectiveWrapper {
            directive_type: "open".to_string(),
            date: "2024-01-01".to_string(),
            filename: Some("main.beancount".to_string()),
            lineno: Some(10),
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec!["EUR".to_string()],
                booking: None,
                metadata: vec![],
            }),
        };

        assert_eq!(dir1, dir2);
        assert_ne!(dir1, dir3);
    }

    #[test]
    fn test_plugin_error_builder() {
        let error = PluginError::error("test error").at("file.beancount", 10);
        assert_eq!(error.message, "test error");
        assert_eq!(error.source_file, Some("file.beancount".to_string()));
        assert_eq!(error.line_number, Some(10));
        assert_eq!(error.severity, PluginErrorSeverity::Error);
    }

    #[test]
    fn test_plugin_warning() {
        let warning = PluginError::warning("test warning");
        assert_eq!(warning.severity, PluginErrorSeverity::Warning);
    }

    #[test]
    fn test_directive_sort_order() {
        let open = DirectiveWrapper {
            directive_type: String::new(),
            date: "2024-01-01".to_string(),
            filename: None,
            lineno: Some(1),
            data: DirectiveData::Open(OpenData {
                account: "Assets:Bank".to_string(),
                currencies: vec![],
                booking: None,
                metadata: vec![],
            }),
        };
        assert_eq!(open.type_sort_order(), -2);

        let close = DirectiveWrapper {
            directive_type: String::new(),
            date: "2024-01-01".to_string(),
            filename: None,
            lineno: Some(2),
            data: DirectiveData::Close(CloseData {
                account: "Assets:Bank".to_string(),
                metadata: vec![],
            }),
        };
        assert_eq!(close.type_sort_order(), 2);
    }

    #[test]
    fn test_serde_roundtrip() {
        let input = PluginInput {
            directives: vec![DirectiveWrapper {
                directive_type: String::new(),
                date: "2024-01-15".to_string(),
                filename: Some("test.beancount".to_string()),
                lineno: Some(42),
                data: DirectiveData::Transaction(TransactionData {
                    flag: "*".to_string(),
                    payee: Some("Coffee Shop".to_string()),
                    narration: "Morning coffee".to_string(),
                    tags: vec!["food".to_string()],
                    links: vec![],
                    metadata: vec![],
                    postings: vec![PostingData {
                        account: "Expenses:Food".to_string(),
                        units: Some(AmountData {
                            number: "5.00".to_string(),
                            currency: "USD".to_string(),
                        }),
                        cost: None,
                        price: None,
                        flag: None,
                        metadata: vec![],
                        span: None,
                    }],
                }),
            }],
            options: PluginOptions {
                operating_currencies: vec!["USD".to_string()],
                title: Some("Test Ledger".to_string()),
                ..Default::default()
            },
            config: Some("threshold=100".to_string()),
        };

        // Test JSON roundtrip
        let json = serde_json::to_string(&input).unwrap();
        let decoded: PluginInput = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded.directives.len(), 1);
        assert_eq!(decoded.config, Some("threshold=100".to_string()));

        // Test MessagePack roundtrip
        let msgpack = rmp_serde::to_vec(&input).unwrap();
        let decoded: PluginInput = rmp_serde::from_slice(&msgpack).unwrap();
        assert_eq!(decoded.directives.len(), 1);
    }

    // ===== PriceAnnotationData::view() — all four arms =====
    //
    // The view() enum is the type-safe interface that prevents the
    // #992 bug shape (consumer ignoring the is_total discriminator).
    // These tests pin the mapping from (is_total, amount) to each
    // PriceAnnotationView variant so a refactor of the underlying
    // struct can't silently change the dispatch.

    fn amount(number: &str, currency: &str) -> AmountData {
        AmountData {
            number: number.to_string(),
            currency: currency.to_string(),
        }
    }

    #[test]
    fn view_unit_complete() {
        // `@ 1.40 EUR`
        let pad = PriceAnnotationData {
            is_total: false,
            amount: Some(amount("1.40", "EUR")),
            number: None,
            currency: None,
        };
        match pad.view() {
            PriceAnnotationView::Unit(a) => {
                assert_eq!(a.number, "1.40");
                assert_eq!(a.currency, "EUR");
            }
            other => panic!("expected Unit, got {other:?}"),
        }
    }

    #[test]
    fn view_total_complete() {
        // `@@ 1500 USD`
        let pad = PriceAnnotationData {
            is_total: true,
            amount: Some(amount("1500", "USD")),
            number: None,
            currency: None,
        };
        match pad.view() {
            PriceAnnotationView::Total(a) => {
                assert_eq!(a.number, "1500");
                assert_eq!(a.currency, "USD");
            }
            other => panic!("expected Total, got {other:?}"),
        }
    }

    #[test]
    fn view_unit_incomplete_number_only() {
        // `@ 1.40` — number but no currency
        let pad = PriceAnnotationData {
            is_total: false,
            amount: None,
            number: Some("1.40".to_string()),
            currency: None,
        };
        match pad.view() {
            PriceAnnotationView::UnitIncomplete { number, currency } => {
                assert_eq!(number, Some("1.40"));
                assert_eq!(currency, None);
            }
            other => panic!("expected UnitIncomplete, got {other:?}"),
        }
    }

    #[test]
    fn view_unit_incomplete_currency_only() {
        // `@ EUR` — currency but no number
        let pad = PriceAnnotationData {
            is_total: false,
            amount: None,
            number: None,
            currency: Some("EUR".to_string()),
        };
        match pad.view() {
            PriceAnnotationView::UnitIncomplete { number, currency } => {
                assert_eq!(number, None);
                assert_eq!(currency, Some("EUR"));
            }
            other => panic!("expected UnitIncomplete, got {other:?}"),
        }
    }

    #[test]
    fn view_unit_incomplete_neither() {
        // `@` — bare annotation, neither number nor currency
        let pad = PriceAnnotationData {
            is_total: false,
            amount: None,
            number: None,
            currency: None,
        };
        match pad.view() {
            PriceAnnotationView::UnitIncomplete { number, currency } => {
                assert_eq!(number, None);
                assert_eq!(currency, None);
            }
            other => panic!("expected UnitIncomplete, got {other:?}"),
        }
    }

    #[test]
    fn view_total_incomplete_number_only() {
        // `@@ 1500`
        let pad = PriceAnnotationData {
            is_total: true,
            amount: None,
            number: Some("1500".to_string()),
            currency: None,
        };
        match pad.view() {
            PriceAnnotationView::TotalIncomplete { number, currency } => {
                assert_eq!(number, Some("1500"));
                assert_eq!(currency, None);
            }
            other => panic!("expected TotalIncomplete, got {other:?}"),
        }
    }

    #[test]
    fn view_total_incomplete_currency_only() {
        // `@@ USD`
        let pad = PriceAnnotationData {
            is_total: true,
            amount: None,
            number: None,
            currency: Some("USD".to_string()),
        };
        match pad.view() {
            PriceAnnotationView::TotalIncomplete { number, currency } => {
                assert_eq!(number, None);
                assert_eq!(currency, Some("USD"));
            }
            other => panic!("expected TotalIncomplete, got {other:?}"),
        }
    }

    #[test]
    fn view_total_incomplete_neither() {
        // `@@` — bare total annotation
        let pad = PriceAnnotationData {
            is_total: true,
            amount: None,
            number: None,
            currency: None,
        };
        match pad.view() {
            PriceAnnotationView::TotalIncomplete { number, currency } => {
                assert_eq!(number, None);
                assert_eq!(currency, None);
            }
            other => panic!("expected TotalIncomplete, got {other:?}"),
        }
    }

    #[test]
    fn view_amount_present_takes_priority_over_number_currency_fields() {
        // If both `amount` AND the loose `number`/`currency` fields
        // are set, `amount` wins — view() returns Unit/Total, never
        // an Incomplete variant. This pins the precedence so a
        // future field-juggling refactor can't accidentally invert
        // it.
        let pad = PriceAnnotationData {
            is_total: false,
            amount: Some(amount("1.40", "EUR")),
            number: Some("99".to_string()),    // ignored
            currency: Some("XYZ".to_string()), // ignored
        };
        match pad.view() {
            PriceAnnotationView::Unit(a) => {
                assert_eq!(a.number, "1.40");
                assert_eq!(a.currency, "EUR");
            }
            other => panic!("expected Unit, got {other:?}"),
        }
    }

    // ===== Importer ABI round-trip tests =====
    //
    // Pin the MessagePack-roundtrip shape of the WASM importer wire
    // format. If any field is renamed, removed, or its type changes,
    // these tests catch it — that's a v1.0 ABI breakage we want to
    // notice at code-change time.

    #[test]
    fn importer_input_msgpack_roundtrip() {
        let mut options = std::collections::HashMap::new();
        options.insert("date_column".to_string(), "Date".to_string());
        options.insert("delimiter".to_string(), ",".to_string());

        let original = ImporterInput {
            path: "/path/to/foo.csv".to_string(),
            content: vec![0xDE, 0xAD, 0xBE, 0xEF],
            account: "Assets:Bank".to_string(),
            currency: Some("USD".to_string()),
            options,
        };
        let bytes = rmp_serde::to_vec(&original).unwrap();
        let decoded: ImporterInput = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.path, original.path);
        assert_eq!(decoded.content, original.content);
        assert_eq!(decoded.account, original.account);
        assert_eq!(decoded.currency, original.currency);
        assert_eq!(decoded.options, original.options);
    }

    #[test]
    fn importer_output_msgpack_roundtrip_empty() {
        let original = ImporterOutput::empty();
        let bytes = rmp_serde::to_vec(&original).unwrap();
        let decoded: ImporterOutput = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.directives, [] as [DirectiveWrapper; 0]);
        assert_eq!(decoded.warnings, [] as [std::string::String; 0]);
    }

    #[test]
    fn importer_output_msgpack_roundtrip_with_warning() {
        let mut out = ImporterOutput::new(vec![]);
        out.warnings.push("Skipped row 3: bad date".to_string());
        let bytes = rmp_serde::to_vec(&out).unwrap();
        let decoded: ImporterOutput = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.warnings.len(), 1);
        assert!(decoded.warnings[0].contains("bad date"));
    }

    /// ABI 4 (#3398): `sources`, `diagnostics` and `rows_accounted` cross
    /// the wire intact, every `SourceRef` shape included.
    #[test]
    fn importer_output_row_outcomes_roundtrip() {
        let mut out = ImporterOutput::new(vec![]);
        out.sources = vec![
            Some(SourceRef::row(1, Some(2))),
            Some(SourceRef::transaction(3, Some("FIT-9".to_string()))),
            Some(SourceRef::transaction(4, None)),
            Some(SourceRef::row(5, None)),
            None,
        ];
        out.diagnostics = vec![
            ImporterDiagnostic::new(ImportCode::InvalidDate, "bad date")
                .at(SourceRef::row(6, Some(7))),
            ImporterDiagnostic::new(ImportCode::TextNeutralized, "text")
                .at(SourceRef::row(1, Some(2)))
                .for_directive(0),
            ImporterDiagnostic::new(ImportCode::BalanceOmittedMultipleStatements, "two")
                .with_count(2),
            ImporterDiagnostic {
                code: "SOME_FUTURE_CODE".to_string(),
                ..ImporterDiagnostic::new(ImportCode::ImporterReported, "x")
            },
        ];
        out.rows_accounted = true;
        let bytes = rmp_serde::to_vec(&out).unwrap();
        let decoded: ImporterOutput = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.sources, out.sources);
        assert_eq!(decoded.diagnostics, out.diagnostics);
        assert!(decoded.rows_accounted);
        assert!(!ImporterOutput::empty().rows_accounted);
    }

    /// The ABI bump is needed: a version-3 importer's output (the three
    /// fields it had) does not decode as version 4's, so the host refuses
    /// such a guest at load rather than failing on its first `extract`,
    /// and a version-3 host could not decode version 4's longer array.
    #[test]
    fn importer_output_row_outcomes_break_abi_3() {
        #[derive(serde::Serialize, serde::Deserialize)]
        struct AbiThreeOutput {
            directives: Vec<DirectiveWrapper>,
            warnings: Vec<String>,
            errors: Vec<PluginError>,
        }
        let old = rmp_serde::to_vec(&AbiThreeOutput {
            directives: vec![],
            warnings: vec!["w".to_string()],
            errors: vec![],
        })
        .unwrap();
        assert!(
            rmp_serde::from_slice::<ImporterOutput>(&old).is_err(),
            "a version-4 host decoded a version-3 importer's output; the ABI bump is unneeded"
        );
        let new = rmp_serde::to_vec(&ImporterOutput::empty()).unwrap();
        assert!(
            rmp_serde::from_slice::<AbiThreeOutput>(&new).is_err(),
            "a version-3 host decoded a version-4 importer's output"
        );
        assert_eq!(super::ABI_VERSION, 4);
    }

    /// The import codes are a contract: `ag-rledger`, the WIT component and
    /// WASM importers match on these strings. A code is never renamed or
    /// reused, so this list only grows, and each code's status is fixed.
    #[test]
    fn import_codes_are_pinned() {
        let pinned: Vec<(&str, &str)> = ImportCode::ALL
            .iter()
            .map(|c| (c.code(), c.status().as_str()))
            .collect();
        assert_eq!(
            pinned,
            [
                ("ROW_MALFORMED", "rejected"),
                ("INVALID_DATE", "rejected"),
                ("INVALID_AMOUNT", "rejected"),
                ("INVALID_CURRENCY", "rejected"),
                ("NO_CURRENCY", "rejected"),
                ("COLUMN_UNREADABLE", "rejected"),
                ("BLANK_DATE", "skipped"),
                ("ZERO_AMOUNT", "skipped"),
                ("PENDING", "skipped"),
                ("INFORMATION_ONLY", "skipped"),
                ("NO_DATE", "skipped"),
                ("TEXT_NEUTRALIZED", "accepted"),
                ("REPEATED_TRANSACTION_ID", "accepted"),
                ("BALANCE_OMITTED_MULTIPLE_STATEMENTS", "statement"),
                ("BALANCE_OMITTED_PARTIAL", "statement"),
                ("BALANCE_OMITTED_NO_TRANSACTIONS", "statement"),
                ("ACCOUNT_KIND_MISMATCH", "statement"),
                ("FUTURE_DATE", "accepted"),
                ("NO_LINK", "accepted"),
                ("BALANCE_FUTURE_DATE", "statement"),
                ("BALANCE_OMITTED_STALE", "statement"),
                ("SOURCE_ERROR", "statement"),
                ("SOURCE_MESSAGE", "statement"),
                ("ACCOUNT_UNMAPPED", "statement"),
                ("ACCOUNT_UNMAPPED_DETAIL", "statement"),
                ("ACCOUNT_NOT_REFRESHED", "statement"),
                ("ACCOUNT_EXCLUDED", "statement"),
                ("IMPORTER_REPORTED", "reported"),
            ]
        );
        for code in ImportCode::ALL {
            assert_eq!(ImportCode::from_code(code.code()), Some(*code));
            assert_eq!(code.to_string(), code.code());
        }
        // The feed conversion's codes before they joined this list
        // (unreleased, #3402): renamed, so none of them decodes.
        for retired in [
            "FEED_SOURCE_ERROR",
            "FEED_SOURCE_MESSAGE",
            "FEED_ACCOUNT_UNMAPPED",
            "FEED_ACCOUNT_UNMAPPED_DETAIL",
            "FEED_ACCOUNT_NOT_REFRESHED",
            "FEED_ACCOUNT_EXCLUDED",
            "FEED_PENDING_SKIPPED",
            "FEED_ZERO_AMOUNT_SKIPPED",
            "FEED_INFORMATION_SKIPPED",
            "FEED_NO_DATE",
            "FEED_FUTURE_DATE",
            "FEED_BALANCE_STALE",
            "FEED_NO_LINK",
            "FEED_TEXT_NEUTRALIZED",
        ] {
            assert_eq!(ImportCode::from_code(retired), None, "{retired}");
        }
        let dropped: Vec<&str> = ImportCode::ALL
            .iter()
            .filter(|c| c.status().is_row_dropped())
            .map(|c| c.code())
            .collect();
        assert_eq!(
            dropped,
            [
                "ROW_MALFORMED",
                "INVALID_DATE",
                "INVALID_AMOUNT",
                "INVALID_CURRENCY",
                "NO_CURRENCY",
                "COLUMN_UNREADABLE",
                "BLANK_DATE",
                "ZERO_AMOUNT",
                "PENDING",
                "INFORMATION_ONLY",
                "NO_DATE",
            ]
        );
    }

    #[test]
    fn source_ref_line_and_ordinal() {
        assert_eq!(SourceRef::row(4, Some(9)).line(), Some(9));
        assert_eq!(SourceRef::row(4, Some(9)).ordinal(), 4);
        assert_eq!(SourceRef::transaction(2, None).line(), None);
        assert_eq!(SourceRef::transaction(2, None).ordinal(), 2);
    }

    #[test]
    fn enrichment_wrapper_msgpack_roundtrip() {
        let original = EnrichmentWrapper {
            directive_index: 7,
            confidence: 0.85,
            method: "rule".to_string(),
            alternatives: vec![AlternativeWrapper {
                account: "Expenses:Groceries".to_string(),
                confidence: 0.75,
                method: "merchant-dict".to_string(),
            }],
            fingerprint: Some("abc123def456".to_string()),
        };
        let bytes = rmp_serde::to_vec(&original).unwrap();
        let decoded: EnrichmentWrapper = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.directive_index, original.directive_index);
        assert!((decoded.confidence - original.confidence).abs() < f64::EPSILON);
        assert_eq!(decoded.method, original.method);
        assert_eq!(decoded.alternatives.len(), 1);
        assert_eq!(decoded.alternatives[0].account, "Expenses:Groceries");
        // Every field on AlternativeWrapper must round-trip — if any drift
        // silently (renamed / dropped / type-changed) we want to catch it
        // here, not at the WASM boundary where it'd corrupt enriched results.
        assert!(
            (decoded.alternatives[0].confidence - 0.75).abs() < f64::EPSILON,
            "alternative confidence must round-trip exactly"
        );
        assert_eq!(decoded.alternatives[0].method, "merchant-dict");
        assert_eq!(decoded.fingerprint, original.fingerprint);
    }

    #[test]
    fn enriched_importer_output_msgpack_roundtrip() {
        // Cover the more complex enriched variant — pair of
        // (DirectiveWrapper, EnrichmentWrapper) with metadata,
        // plus warnings + errors. Asserts every field individually.
        let dir = DirectiveWrapper {
            directive_type: "transaction".to_string(),
            date: "2024-01-15".to_string(),
            filename: Some("/tmp/foo.csv".to_string()),
            lineno: Some(7),
            data: DirectiveData::Transaction(TransactionData {
                flag: "*".to_string(),
                payee: Some("Whole Foods".to_string()),
                narration: "Groceries".to_string(),
                tags: vec![],
                links: vec![],
                metadata: vec![],
                postings: vec![],
            }),
        };
        let enr = EnrichmentWrapper {
            directive_index: 0,
            confidence: 0.92,
            method: "rule".to_string(),
            alternatives: vec![AlternativeWrapper {
                account: "Expenses:Other".to_string(),
                confidence: 0.10,
                method: "default".to_string(),
            }],
            fingerprint: Some("dead-beef".to_string()),
        };
        let original = EnrichedImporterOutput {
            entries: vec![(dir, enr)],
            warnings: vec!["row 3 skipped".to_string()],
            errors: vec![PluginError::error("row 4 unparsable").at("/tmp/foo.csv", 4)],
            sources: vec![Some(SourceRef::row(2, Some(3)))],
            diagnostics: vec![
                ImporterDiagnostic::new(ImportCode::ZeroAmount, "row 3 moves no money")
                    .at(SourceRef::row(3, Some(4))),
            ],
            rows_accounted: true,
        };
        let bytes = rmp_serde::to_vec(&original).unwrap();
        let decoded: EnrichedImporterOutput = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.sources, original.sources);
        assert_eq!(decoded.diagnostics, original.diagnostics);
        assert!(decoded.rows_accounted);
        assert_eq!(decoded.entries.len(), 1);
        let (dir, enr) = &decoded.entries[0];
        // `directive_type` is intentionally `#[serde(skip_serializing, default)]`
        // on `DirectiveWrapper` — derived from the `data` variant, not on the
        // wire. Don't assert it here.
        assert_eq!(dir.date, "2024-01-15");
        match &dir.data {
            DirectiveData::Transaction(t) => {
                assert_eq!(t.payee.as_deref(), Some("Whole Foods"));
                assert_eq!(t.narration, "Groceries");
            }
            other => panic!("expected Transaction, got {other:?}"),
        }
        assert_eq!(enr.directive_index, 0);
        assert!((enr.confidence - 0.92).abs() < f64::EPSILON);
        assert_eq!(enr.method, "rule");
        assert_eq!(enr.alternatives.len(), 1);
        assert_eq!(enr.alternatives[0].method, "default");
        assert_eq!(enr.fingerprint, Some("dead-beef".to_string()));
        assert_eq!(decoded.warnings, vec!["row 3 skipped".to_string()]);
        assert_eq!(decoded.errors.len(), 1);
        assert_eq!(decoded.errors[0].message, "row 4 unparsable");
        assert_eq!(
            decoded.errors[0].source_file,
            Some("/tmp/foo.csv".to_string())
        );
        assert_eq!(decoded.errors[0].line_number, Some(4));
    }

    #[test]
    fn identify_input_output_msgpack_roundtrip() {
        let input = IdentifyInput {
            path: "/tmp/statement.mt940".to_string(),
        };
        let input_bytes = rmp_serde::to_vec(&input).unwrap();
        let decoded_input: IdentifyInput = rmp_serde::from_slice(&input_bytes).unwrap();
        assert_eq!(decoded_input.path, input.path);

        let output = IdentifyOutput { matches: true };
        let output_bytes = rmp_serde::to_vec(&output).unwrap();
        let decoded_output: IdentifyOutput = rmp_serde::from_slice(&output_bytes).unwrap();
        assert!(decoded_output.matches);
    }

    #[test]
    fn metadata_output_msgpack_roundtrip() {
        let original = MetadataOutput {
            name: "MT940".to_string(),
            description: "SWIFT MT940 bank statement importer".to_string(),
        };
        let bytes = rmp_serde::to_vec(&original).unwrap();
        let decoded: MetadataOutput = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(decoded.name, original.name);
        assert_eq!(decoded.description, original.description);
    }
}

#[cfg(test)]
mod account_root_tests {
    use super::PluginAccountTypes;

    /// Classification follows the CONFIGURED names, not the English ones.
    ///
    /// This is the whole point of #1964: a plugin testing
    /// `starts_with("Expenses:")` on a ledger with
    /// `option "name_expenses" "Depenses"` matches nothing, so it emits
    /// nothing — no error, no warning, a clean exit that looks like success.
    #[test]
    fn a_renamed_root_classifies_by_the_configured_name() {
        let types = PluginAccountTypes {
            expenses: "Depenses".to_string(),
            income: "Revenu".to_string(),
            ..PluginAccountTypes::default()
        };
        assert!(types.is_expense("Depenses:Food"));
        assert!(types.is_income("Revenu:Salaire"));

        // And the English names are NOT roots on this ledger — pinning that
        // the check reads the config rather than accepting both spellings.
        assert!(!types.is_expense("Expenses:Food"));
        assert!(!types.is_income("Income:Salary"));
    }

    /// An unrenamed ledger keeps working.
    #[test]
    fn the_defaults_are_beancounts() {
        let types = PluginAccountTypes::default();
        assert!(types.is_expense("Expenses:Food"));
        assert!(types.is_income("Income:Salary"));
        assert!(types.is_balance_sheet("Assets:Bank"));
        assert!(types.is_balance_sheet("Liabilities:CC"));
        assert!(types.is_balance_sheet("Equity:Opening"));
        assert!(!types.is_balance_sheet("Expenses:Food"));
    }

    /// The root is a COMPONENT, not a prefix.
    ///
    /// A bare `starts_with("Expenses")` would claim `Expenses2:Food` and
    /// `ExpensesOld`. A bare account with no colon is still its own root.
    #[test]
    fn the_root_matches_on_a_component_boundary() {
        let types = PluginAccountTypes::default();
        assert!(!types.is_expense("Expenses2:Food"));
        assert!(!types.is_expense("ExpensesOld"));
        assert!(
            types.is_balance_sheet("Assets"),
            "a bare root is its own root"
        );
    }

    /// An older host's payload, with no `account_types`, must deserialize to
    /// the beancount defaults rather than empty strings.
    ///
    /// Empty strings would match no account at all and reproduce exactly the
    /// silent-no-op this change fixes — the failure would look identical.
    #[test]
    fn an_older_payload_defaults_rather_than_emptying() {
        let opts: super::PluginOptions =
            serde_json::from_str(r#"{"operating_currencies":["USD"],"title":null}"#)
                .expect("an older payload still loads");
        assert_eq!(opts.account_types.expenses, "Expenses");
        assert!(opts.account_types.is_expense("Expenses:Food"));
        // Nor do the tolerance options (#2653): an empty multiplier would
        // not parse, where beancount's default is 0.5.
        assert_eq!(opts.tolerance_multiplier, "0.5");
        assert_eq!(
            opts.inferred_tolerance_default,
            [] as [(std::string::String, std::string::String); 0]
        );
        assert!(!opts.infer_tolerance_from_cost);
        assert_eq!(
            super::PluginOptions::default().tolerance_multiplier,
            super::DEFAULT_TOLERANCE_MULTIPLIER
        );
    }

    /// The tolerance options cross the WASM wire intact, and a version-2
    /// guest cannot read them: options are a `MessagePack` array, so the
    /// longer one fails to decode as the old shape. That failure is why
    /// [`super::ABI_VERSION`] is 3 (#2653).
    #[test]
    fn tolerance_options_cross_the_wire_and_break_abi_2() {
        #[derive(serde::Deserialize)]
        #[allow(dead_code)]
        struct AbiTwoOptions {
            operating_currencies: Vec<String>,
            title: Option<String>,
            account_types: PluginAccountTypes,
        }

        let options = super::PluginOptions {
            inferred_tolerance_default: vec![
                ("*".to_string(), "0.5".to_string()),
                ("USD".to_string(), "0.003".to_string()),
            ],
            tolerance_multiplier: "0.6".to_string(),
            infer_tolerance_from_cost: true,
            ..Default::default()
        };
        let bytes = rmp_serde::to_vec(&options).unwrap();
        let decoded: super::PluginOptions = rmp_serde::from_slice(&bytes).unwrap();
        assert_eq!(
            decoded.inferred_tolerance_default,
            options.inferred_tolerance_default
        );
        assert_eq!(decoded.tolerance_multiplier, "0.6");
        assert!(decoded.infer_tolerance_from_cost);

        assert!(
            rmp_serde::from_slice::<AbiTwoOptions>(&bytes).is_err(),
            "a version-2 guest decoded version-3 options; the ABI bump is unneeded"
        );
        // Version 3 introduced the longer options; later versions keep them.
        const { assert!(super::ABI_VERSION >= 3) };
    }

    /// `failed` never crosses the wire: a marked error encodes exactly as an
    /// unmarked one, the four-element array of ABI 3, so the ABI is unchanged.
    #[test]
    fn test_plugin_error_failed_is_not_on_the_wire() {
        let plain = super::PluginError::error("bad config").at("ledger.beancount", 3);
        let marked = plain.clone().mark_failed();
        assert!(marked.failed && !plain.failed);
        let bytes = rmp_serde::to_vec(&marked).unwrap();
        // A fixarray of four: message, file, line, severity.
        assert_eq!(bytes[0], 0x94, "{bytes:02x?}");
        assert_eq!(bytes, rmp_serde::to_vec(&plain).unwrap());
        let decoded: super::PluginError = rmp_serde::from_slice(&bytes).unwrap();
        assert!(!decoded.failed);
        assert_eq!(decoded.message, "bad config");
        assert_eq!(decoded.line_number, Some(3));
    }

    /// `is_interpolated` reads beancount's mark, by presence (#2653).
    #[test]
    fn is_interpolated_reads_the_automatic_mark() {
        let mut posting = super::PostingData {
            account: "Assets:Cash".to_string(),
            units: None,
            cost: None,
            price: None,
            flag: None,
            metadata: vec![("note".to_string(), super::MetaValueData::Bool(true))],
            span: None,
        };
        assert!(!posting.is_interpolated());
        posting.metadata.push((
            super::AUTOMATIC_META.to_string(),
            super::MetaValueData::Bool(true),
        ));
        assert!(posting.is_interpolated());
        assert_eq!(super::AUTOMATIC_META, "__automatic__");
    }
}
