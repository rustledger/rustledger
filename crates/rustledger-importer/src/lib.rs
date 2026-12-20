//! Import framework for rustledger
//!
//! This crate provides the infrastructure for extracting transactions from
//! bank statements, credit card statements, and other financial documents.
//!
//! # Overview
//!
//! The import system is modeled after Python beancount's bean-extract. It uses
//! a trait-based approach where each importer implements the [`Importer`] trait.
//!
//! # Example
//!
//! ```rust,no_run
//! use rustledger_importer::{ImporterConfig, ImporterRegistry};
//! use std::path::Path;
//!
//! // Build the per-call config (CSV in this example).
//! let config = ImporterConfig::csv()
//!     .account("Assets:Bank:Checking")
//!     .date_column("Date")
//!     .narration_column("Description")
//!     .amount_column("Amount")
//!     .build()
//!     .unwrap();
//!
//! // Dispatch through the registry — picks OfxImporter for .ofx/.qfx,
//! // CsvImporter for .csv. Returns an error for unknown extensions.
//! let registry = ImporterRegistry::with_builtins();
//! // let result = registry.extract(Path::new("bank.csv"), &config)?;
//! ```

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod config;
pub mod csv_importer;
pub mod csv_inference;
#[cfg(feature = "record")]
pub mod feed_convert;
#[cfg(feature = "record")]
pub mod feed_record;
mod imported_text;
pub mod ofx_importer;
pub mod order;
pub mod payees;
pub mod registry;
#[cfg(feature = "record")]
pub mod simplefin;
#[cfg(feature = "record")]
pub mod simplefin_window;
#[cfg(feature = "record")]
pub mod statement_record;
pub mod test_fixtures;
#[cfg(feature = "toml-config")]
pub mod toml_entry;
#[cfg(feature = "wasm-importer")]
pub mod wasm;

use anyhow::Result;
use rustledger_core::Directive;
use rustledger_ops::enrichment::Enrichment;
use std::path::Path;

pub use config::ImporterConfig;
pub use ofx_importer::OfxImporter;
pub use registry::ImporterRegistry;
#[cfg(feature = "wasm-importer")]
pub use registry::WasmDirScanReport;
/// The reason codes, their statuses and the source locator are the ones a
/// WASM importer uses (ABI 4), so they live in `rustledger-plugin-types`.
pub use rustledger_plugin_types::{ImportCode, ImportStatus, SourceRef};
#[cfg(feature = "wasm-importer")]
pub use wasm::{WasmImporter, WasmImporterError, WasmRuntimeConfig};

use rustledger_ops::fingerprint::Fingerprint;

/// Compute an import fingerprint from a directive.
///
/// For transactions, uses the first posting's amount and the payee+narration
/// text. Returns `None` for non-transaction directives.
pub(crate) fn directive_fingerprint(directive: &Directive) -> Option<Fingerprint> {
    let Directive::Transaction(txn) = directive else {
        return None;
    };
    let amount_str = txn.postings.first().and_then(|p| {
        p.units
            .as_ref()
            .and_then(|u| u.number().map(|n| n.to_string()))
    });
    let mut text = String::new();
    if let Some(ref payee) = txn.payee {
        text.push_str(payee.as_str());
        text.push(' ');
    }
    text.push_str(txn.narration.as_str());
    Some(Fingerprint::compute(
        &txn.date.to_string(),
        amount_str.as_deref(),
        &text,
    ))
}

/// A coded diagnostic from an import: a row skipped or rejected, a row
/// imported with a warning, or something about the statement as a whole.
///
/// [`ImportDiagnostic::code`] says which, through its fixed
/// [`ImportCode::status`]. The message is for a human and is not stable;
/// match on the code.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct ImportDiagnostic {
    /// The reason. Stable (see [`ImportCode`]).
    pub code: ImportCode,
    /// The row or transaction it is about; `None` for the statement as a
    /// whole.
    pub source: Option<SourceRef>,
    /// The index, in the importer's own [`ImportResult::directives`], of the
    /// directive it is about, for a row imported with a warning. Reordering
    /// the result with [`ImportResult::order_chronologically`] keeps it
    /// pointing at the same directive; reordering the directives any other
    /// way does not.
    pub directive: Option<usize>,
    /// How many of the thing the code is about there are, when it is about
    /// several (the statements of
    /// [`ImportCode::BalanceOmittedMultipleStatements`]).
    pub count: Option<usize>,
    /// What happened, for a human. Not stable.
    pub message: String,
}

impl ImportDiagnostic {
    /// A diagnostic with `code` and `message`, about nothing in particular.
    #[must_use]
    pub fn new(code: ImportCode, message: impl Into<String>) -> Self {
        Self {
            code,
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

    /// About `source`, when there is one.
    #[must_use]
    pub fn at_source(mut self, source: Option<SourceRef>) -> Self {
        self.source = source;
        self
    }

    /// About the directive at `index` in the importer's output.
    #[must_use]
    pub const fn for_directive(mut self, index: usize) -> Self {
        self.directive = Some(index);
        self
    }

    /// With a count.
    #[must_use]
    pub const fn with_count(mut self, count: usize) -> Self {
        self.count = Some(count);
        self
    }

    /// What happened to the row: the code's fixed status.
    #[must_use]
    pub const fn status(&self) -> ImportStatus {
        self.code.status()
    }
}

impl std::fmt::Display for ImportDiagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// Whether an import accounts for every input row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum RowCoverage {
    /// Every data row produced a directive (its [`ImportResult::sources`]
    /// entry names the row) or has exactly one diagnostic whose status is
    /// skipped or rejected. The built-in CSV and OFX importers always are.
    Complete,
    /// The importer does not say what became of each row (a WASM importer
    /// that does not report it, an importer written before row outcomes).
    /// An absent diagnostic does not mean the row was imported.
    NotTracked,
}

/// Result of an import operation.
///
/// `directives` and `sources` are parallel: `sources[i]` is the input row
/// directive `i` came from. Which rows produced nothing, and why, is the
/// list of diagnostics whose status is skipped or rejected; counts by
/// reason follow from it. Build one with [`ImportResult::new`] and the
/// `with_*` / `push*` methods.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct ImportResult {
    /// The extracted directives.
    pub directives: Vec<Directive>,
    /// The input row each directive came from, parallel to `directives`:
    /// `None` where the importer does not know, or no single row produced
    /// it (an OFX balance assertion).
    pub sources: Vec<Option<SourceRef>>,
    /// Coded diagnostics: one per row skipped or rejected, warnings about
    /// imported rows, and statement-level findings.
    pub diagnostics: Vec<ImportDiagnostic>,
    /// Whether every input row is accounted for.
    pub coverage: RowCoverage,
}

impl ImportResult {
    /// A result holding `directives`, with no source rows, no diagnostics,
    /// and [`RowCoverage::NotTracked`].
    #[must_use]
    pub fn new(directives: Vec<Directive>) -> Self {
        let sources = vec![None; directives.len()];
        Self {
            directives,
            sources,
            diagnostics: Vec::new(),
            coverage: RowCoverage::NotTracked,
        }
    }

    /// An empty result.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            directives: Vec::new(),
            sources: Vec::new(),
            diagnostics: Vec::new(),
            coverage: RowCoverage::NotTracked,
        }
    }

    /// Append `directive`, which came from `source`.
    pub fn push(&mut self, directive: Directive, source: Option<SourceRef>) {
        self.directives.push(directive);
        self.sources.push(source);
    }

    /// Append a diagnostic.
    pub fn push_diagnostic(&mut self, diagnostic: ImportDiagnostic) {
        self.diagnostics.push(diagnostic);
    }

    /// With a diagnostic appended.
    #[must_use]
    pub fn with_diagnostic(mut self, diagnostic: ImportDiagnostic) -> Self {
        self.diagnostics.push(diagnostic);
        self
    }

    /// With `coverage`.
    #[must_use]
    pub const fn with_coverage(mut self, coverage: RowCoverage) -> Self {
        self.coverage = coverage;
        self
    }

    /// The diagnostics of rows that produced nothing: skipped or rejected.
    pub fn dropped_rows(&self) -> impl Iterator<Item = &ImportDiagnostic> {
        self.diagnostics
            .iter()
            .filter(|d| d.status().is_row_dropped())
    }

    /// Put the directives in ledger order ([`order::chronological`]),
    /// moving `sources` with them and re-pointing each diagnostic's
    /// `directive` at the same directive.
    pub fn order_chronologically(&mut self) {
        let order = order::chronological_order(&self.directives);
        let directives = std::mem::take(&mut self.directives);
        self.directives = order::permute(directives, &order);
        let sources = std::mem::take(&mut self.sources);
        self.sources = order::permute(sources, &order);
        let mut new_position = vec![0; order.len()];
        for (new, &old) in order.iter().enumerate() {
            new_position[old] = new;
        }
        for diagnostic in &mut self.diagnostics {
            if let Some(index) = diagnostic.directive.as_mut()
                && let Some(&new) = new_position.get(*index)
            {
                *index = new;
            }
        }
    }

    /// Pair each directive with an [`Enrichment`] from `enrich` (given the
    /// directive's index and the directive), keeping every other field.
    /// The one conversion to [`EnrichedImportResult`], so no field is lost
    /// on the way.
    #[must_use]
    pub fn enrich_with(
        self,
        mut enrich: impl FnMut(usize, &Directive) -> Enrichment,
    ) -> EnrichedImportResult {
        let entries = self
            .directives
            .into_iter()
            .enumerate()
            .map(|(i, directive)| {
                let enrichment = enrich(i, &directive);
                (directive, enrichment)
            })
            .collect();
        EnrichedImportResult {
            entries,
            sources: self.sources,
            diagnostics: self.diagnostics,
            coverage: self.coverage,
        }
    }
}

/// Result of an enriched import operation.
///
/// Each directive is paired with an [`Enrichment`] that carries metadata about
/// how it was categorized, its confidence score, and a stable fingerprint for
/// deduplication. Everything else is as on [`ImportResult`]: `sources` is
/// parallel to `entries`.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct EnrichedImportResult {
    /// Directive–enrichment pairs.
    pub entries: Vec<(Directive, Enrichment)>,
    /// The input row each entry came from, parallel to `entries`.
    pub sources: Vec<Option<SourceRef>>,
    /// Coded diagnostics, as [`ImportResult::diagnostics`].
    pub diagnostics: Vec<ImportDiagnostic>,
    /// Whether every input row is accounted for.
    pub coverage: RowCoverage,
}

impl EnrichedImportResult {
    /// A result holding `entries`, with no source rows, no diagnostics,
    /// and [`RowCoverage::NotTracked`].
    #[must_use]
    pub fn new(entries: Vec<(Directive, Enrichment)>) -> Self {
        let sources = vec![None; entries.len()];
        Self {
            entries,
            sources,
            diagnostics: Vec::new(),
            coverage: RowCoverage::NotTracked,
        }
    }

    /// An empty result.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            entries: Vec::new(),
            sources: Vec::new(),
            diagnostics: Vec::new(),
            coverage: RowCoverage::NotTracked,
        }
    }

    /// With a diagnostic appended.
    #[must_use]
    pub fn with_diagnostic(mut self, diagnostic: ImportDiagnostic) -> Self {
        self.diagnostics.push(diagnostic);
        self
    }

    /// With `coverage`.
    #[must_use]
    pub const fn with_coverage(mut self, coverage: RowCoverage) -> Self {
        self.coverage = coverage;
        self
    }

    /// Convert to a plain [`ImportResult`], discarding enrichment metadata
    /// and keeping every other field.
    #[must_use]
    pub fn into_import_result(self) -> ImportResult {
        ImportResult {
            directives: self.entries.into_iter().map(|(d, _)| d).collect(),
            sources: self.sources,
            diagnostics: self.diagnostics,
            coverage: self.coverage,
        }
    }
}

impl From<EnrichedImportResult> for ImportResult {
    fn from(enriched: EnrichedImportResult) -> Self {
        enriched.into_import_result()
    }
}

impl From<ImportResult> for EnrichedImportResult {
    /// Promote an [`ImportResult`] into an [`EnrichedImportResult`] by
    /// attaching a default (uncategorized) [`Enrichment`] — with a
    /// computed fingerprint — to each directive. This is the cheap-default impl used by
    /// [`Importer::extract_enriched`] when an importer does not provide
    /// a custom enrichment path; format-specific importers should
    /// override `extract_enriched` to produce real metadata.
    fn from(result: ImportResult) -> Self {
        result.enrich_with(default_enrichment)
    }
}

/// The enrichment of a directive nothing categorized: confidence 0, the
/// `Default` method, and the directive's fingerprint.
pub(crate) fn default_enrichment(index: usize, directive: &Directive) -> Enrichment {
    Enrichment {
        directive_index: index,
        confidence: 0.0,
        method: rustledger_ops::enrichment::CategorizationMethod::Default,
        alternatives: vec![],
        fingerprint: directive_fingerprint(directive),
    }
}

/// Trait for file importers.
///
/// Implementors of this trait are **stateless** — they describe a file
/// format (OFX, CSV, ...), not a particular import job. Per-call
/// configuration (target account, currency, column mappings) flows in
/// via [`ImporterConfig`]. This lets a single instance live in
/// [`ImporterRegistry`] and serve many imports without per-job
/// construction.
///
/// Implementors should match on `config.importer_type` if they require
/// format-specific config (e.g. `CsvImporter` needs `CsvConfig`), and
/// return an error if the config variant doesn't match what they handle.
pub trait Importer: Send + Sync {
    /// Returns the name of this importer.
    fn name(&self) -> &str;

    /// Check if this importer can handle the given file.
    ///
    /// This method should be fast - it typically checks file extension,
    /// header patterns, or other quick heuristics.
    fn identify(&self, path: &Path) -> bool;

    /// Extract directives from the given file using `config`.
    ///
    /// `config.account` and `config.currency` are common across all
    /// formats; format-specific configuration lives in
    /// `config.importer_type` (e.g. `ImporterType::Csv(CsvConfig)`).
    fn extract(&self, path: &Path, config: &ImporterConfig) -> Result<ImportResult>;

    /// Extract directives with per-directive enrichment metadata
    /// (categorization confidence, method, alternatives, fingerprint).
    ///
    /// Default impl wraps [`Importer::extract`] and produces default
    /// (uncategorized, no-alternative) enrichments with a computed
    /// fingerprint. Importers that know how to produce *real*
    /// categorization confidence (e.g. CSV via its mappings/regex/
    /// merchant-dict rules engine) should override this method.
    ///
    /// Critical: this method exists on the trait — not just as a
    /// concrete-type helper — so that WASM-loaded importers in wave
    /// 2.3 can participate in the enriched pipeline (dedup, import-
    /// suggestion confidence, etc.) without being downcast.
    fn extract_enriched(
        &self,
        path: &Path,
        config: &ImporterConfig,
    ) -> Result<EnrichedImportResult> {
        Ok(EnrichedImportResult::from(self.extract(path, config)?))
    }

    /// Returns a description of what this importer handles.
    fn description(&self) -> &str {
        self.name()
    }
}

/// A statement format recognized by [`detect_format`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DetectedFormat {
    /// Comma/character-separated values.
    Csv,
    /// OFX 1.x (SGML) or 2.x (XML), including QFX.
    Ofx,
}

/// Sniff OFX content: OFX 1.x starts with an `OFXHEADER` SGML preamble; 2.x
/// is XML containing an `<OFX>` element. Checked case-insensitively over the
/// head of the file so a generic `.txt` download is still recognized.
fn looks_like_ofx(content: &[u8]) -> bool {
    let head_len = content.len().min(2048);
    let head = String::from_utf8_lossy(&content[..head_len]).to_uppercase();
    head.contains("OFXHEADER") || head.contains("<OFX")
}

/// Canonical filename+content format dispatch for the built-in importers.
///
/// The extension is AUTHORITATIVE when recognized: a `.csv` whose narration
/// happens to contain `<OFX` must not be routed to the OFX parser, and a
/// `.ofx` is OFX even if its head looks odd. The content sniff only decides
/// when the extension is absent or unrecognized (e.g. an OFX body served as
/// `.txt`, or extensionless uploads). Shared by every bytes-based surface
/// (the WASI component's `importer` interface) so dispatch policy cannot
/// drift per-surface.
#[must_use]
pub fn detect_format(filename: &str, content: &[u8]) -> Option<DetectedFormat> {
    let ext = std::path::Path::new(filename)
        .extension()
        .map(|e| e.to_string_lossy().to_lowercase());
    match ext.as_deref() {
        Some("csv") => Some(DetectedFormat::Csv),
        Some("ofx" | "qfx") => Some(DetectedFormat::Ofx),
        _ => {
            if looks_like_ofx(content) {
                Some(DetectedFormat::Ofx)
            } else if std::str::from_utf8(content)
                .ok()
                .and_then(csv_inference::infer_csv_config)
                .is_some()
            {
                Some(DetectedFormat::Csv)
            } else {
                None
            }
        }
    }
}

/// Auto-extract transactions from a file by inferring its format.
///
/// If the file is OFX/QFX, uses the OFX importer directly. Otherwise,
/// attempts to infer the CSV format from the file content. Returns the
/// enriched result with fingerprints and confidence scores.
///
/// # Errors
///
/// Returns an error if the file can't be read, the format can't be inferred,
/// or extraction fails.
pub fn auto_extract(
    path: &std::path::Path,
    account: &str,
    currency: &str,
) -> Result<EnrichedImportResult> {
    let content = std::fs::read_to_string(path)
        .map_err(|e| anyhow::anyhow!("Failed to read file {}: {e}", path.display()))?;

    // Check for OFX first
    if path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("ofx") || ext.eq_ignore_ascii_case("qfx"))
    {
        // OFX doesn't care about `importer_type` (its impl doesn't read
        // it); inert Csv variant satisfies the type.
        let cfg = config::ImporterConfig {
            account: account.to_string(),
            currency: Some(currency.to_string()),
            importer_type: config::ImporterType::Csv(config::CsvConfig::default()),
        };
        return ofx_importer::OfxImporter.extract_from_string_enriched(&content, &cfg);
    }

    // Try CSV auto-inference
    let inferred = csv_inference::infer_csv_config(&content)
        .ok_or_else(|| anyhow::anyhow!("Could not infer CSV format from {}", path.display()))?;

    let cfg = config::ImporterConfig {
        account: account.to_string(),
        currency: Some(currency.to_string()),
        importer_type: config::ImporterType::Csv(inferred.to_csv_config()),
    };
    csv_importer::CsvImporter.extract_string_enriched(&content, &cfg)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;
    use rustledger_core::{Amount, Posting, Transaction};
    use std::str::FromStr;

    // ========== ImportResult Tests ==========

    #[test]
    fn test_import_result_new() {
        let result = ImportResult::new(vec![make_test_txn_directive()]);
        assert_eq!(result.directives.len(), 1);
        assert_eq!(result.sources, [None]);
        assert!(result.diagnostics.is_empty());
        assert_eq!(result.coverage, RowCoverage::NotTracked);
    }

    #[test]
    fn test_import_result_empty() {
        let result = ImportResult::empty();
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
        assert!(result.sources.is_empty());
        assert!(result.diagnostics.is_empty());
        assert_eq!(result.coverage, RowCoverage::NotTracked);
    }

    #[test]
    fn test_import_result_with_diagnostic() {
        let result = ImportResult::empty()
            .with_diagnostic(ImportDiagnostic::new(ImportCode::ImporterReported, "one"))
            .with_diagnostic(
                ImportDiagnostic::new(ImportCode::ZeroAmount, "two").at(SourceRef::row(3, Some(4))),
            );
        assert_eq!(result.diagnostics.len(), 2);
        assert_eq!(result.diagnostics[0].message, "one");
        assert_eq!(result.diagnostics[1].status(), ImportStatus::Skipped);
        assert_eq!(result.dropped_rows().count(), 1);
    }

    #[test]
    fn test_import_result_push_keeps_sources_parallel() {
        let mut result = ImportResult::empty();
        result.push(make_test_txn_directive(), Some(SourceRef::row(1, Some(2))));
        result.push(make_test_txn_directive(), None);
        assert_eq!(result.directives.len(), result.sources.len());
        assert_eq!(result.sources[0], Some(SourceRef::row(1, Some(2))));
    }

    /// Reordering moves each directive's source with it and re-points a
    /// diagnostic's `directive` at the same directive.
    #[test]
    fn test_import_result_order_chronologically_keeps_sources_and_indices() {
        let txn = |day: u32, narration: &str| {
            Directive::Transaction(Transaction::new(
                rustledger_core::naive_date(2024, 1, day).unwrap(),
                narration,
            ))
        };
        let mut result = ImportResult::empty();
        // Newest first, as many bank downloads are.
        result.push(txn(3, "c"), Some(SourceRef::row(1, Some(2))));
        result.push(txn(2, "b"), Some(SourceRef::row(2, Some(3))));
        result.push(txn(1, "a"), Some(SourceRef::row(3, Some(4))));
        result.push_diagnostic(
            ImportDiagnostic::new(ImportCode::TextNeutralized, "c's text")
                .at(SourceRef::row(1, Some(2)))
                .for_directive(0),
        );
        let expected = order::chronological(result.directives.clone());
        result.order_chronologically();
        assert_eq!(result.directives, expected);
        let narrations: Vec<&str> = result
            .directives
            .iter()
            .map(|d| match d {
                Directive::Transaction(t) => t.narration.as_str(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(narrations, ["a", "b", "c"]);
        let rows: Vec<u32> = result
            .sources
            .iter()
            .map(|s| s.as_ref().unwrap().ordinal())
            .collect();
        assert_eq!(rows, [3, 2, 1]);
        assert_eq!(result.diagnostics[0].directive, Some(2));
    }

    #[test]
    fn test_import_result_with_directives() {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let txn = Transaction::new(date, "Test transaction")
            .with_synthesized_posting(Posting::new(
                "Assets:Bank",
                Amount::new(Decimal::from_str("100").unwrap(), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(Decimal::from_str("-100").unwrap(), "USD"),
            ));
        let directives = vec![Directive::Transaction(txn)];
        let result = ImportResult::new(directives);
        assert_eq!(result.directives.len(), 1);
    }

    // ========== extract_from_string Tests ==========

    #[test]
    fn test_extract_from_string_csv() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n2024-01-15,Coffee,-5.00\n";
        let result = csv_importer::CsvImporter
            .extract_string(csv_content, &config)
            .unwrap();
        assert_eq!(result.directives.len(), 1);
        assert_eq!(result.coverage, RowCoverage::Complete);
    }

    #[test]
    fn test_extract_from_string_empty_csv() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n";
        let result = csv_importer::CsvImporter
            .extract_string(csv_content, &config)
            .unwrap();
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
    }

    #[test]
    fn test_import_result_debug() {
        let result = ImportResult::empty();
        let debug_str = format!("{result:?}");
        assert!(debug_str.contains("ImportResult"));
    }

    #[test]
    fn test_import_result_clone() {
        let result = ImportResult::empty()
            .with_diagnostic(ImportDiagnostic::new(ImportCode::ImporterReported, "Test"));
        let cloned = result.clone();
        assert_eq!(cloned, result);
    }

    // ========== EnrichedImportResult Tests ==========

    fn make_test_enrichment(index: usize, confidence: f64) -> Enrichment {
        Enrichment {
            directive_index: index,
            confidence,
            method: rustledger_ops::enrichment::CategorizationMethod::Rule,
            alternatives: vec![],
            fingerprint: None,
        }
    }

    fn make_test_txn_directive() -> Directive {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let txn = Transaction::new(date, "Test")
            .with_synthesized_posting(Posting::new(
                "Assets:Bank",
                Amount::new(Decimal::from_str("-50").unwrap(), "USD"),
            ))
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(Decimal::from_str("50").unwrap(), "USD"),
            ));
        Directive::Transaction(txn)
    }

    #[test]
    fn test_enriched_import_result_new() {
        let directive = make_test_txn_directive();
        let enrichment = make_test_enrichment(0, 0.95);
        let entries = vec![(directive, enrichment)];
        let result = EnrichedImportResult::new(entries);
        assert_eq!(result.entries.len(), 1);
        assert_eq!(result.sources, [None]);
        assert!(result.diagnostics.is_empty());
    }

    #[test]
    fn test_enriched_import_result_empty() {
        let result = EnrichedImportResult::empty();
        assert!(result.entries.is_empty());
        assert!(result.diagnostics.is_empty());
        assert_eq!(result.coverage, RowCoverage::NotTracked);
    }

    /// A result with every field set, to check that no conversion drops one.
    fn full_result() -> ImportResult {
        let mut result = ImportResult::empty().with_coverage(RowCoverage::Complete);
        result.push(make_test_txn_directive(), Some(SourceRef::row(1, Some(2))));
        result.push(
            make_test_txn_directive(),
            Some(SourceRef::transaction(4, Some("F1".to_string()))),
        );
        result.push(make_test_txn_directive(), None);
        result.push_diagnostic(
            ImportDiagnostic::new(ImportCode::ZeroAmount, "skipped").at(SourceRef::row(2, Some(3))),
        );
        result.push_diagnostic(
            ImportDiagnostic::new(ImportCode::TextNeutralized, "text")
                .at(SourceRef::row(1, Some(2)))
                .for_directive(0),
        );
        result.push_diagnostic(
            ImportDiagnostic::new(ImportCode::BalanceOmittedMultipleStatements, "two")
                .with_count(2),
        );
        result
    }

    /// `ImportResult` -> `EnrichedImportResult` -> `ImportResult` keeps every
    /// field, both through `From` (the trait's default `extract_enriched`)
    /// and `into_import_result`. The enriched type drifted once: on a draft
    /// branch its conversions dropped the parallel row list.
    #[test]
    fn test_enriched_round_trip_drops_no_field() {
        let original = full_result();
        let enriched = EnrichedImportResult::from(original.clone());
        assert_eq!(enriched.sources, original.sources);
        assert_eq!(enriched.diagnostics, original.diagnostics);
        assert_eq!(enriched.coverage, original.coverage);
        assert_eq!(enriched.entries.len(), original.directives.len());
        for (i, (_, enrichment)) in enriched.entries.iter().enumerate() {
            assert_eq!(enrichment.directive_index, i);
        }
        let back: ImportResult = enriched.clone().into();
        assert_eq!(back, original);
        assert_eq!(enriched.into_import_result(), original);
        // Destructured without `..`, so a field added to either type has to
        // be added here, and to the conversions, to compile.
        let ImportResult {
            directives: _,
            sources: _,
            diagnostics: _,
            coverage: _,
        } = back;
    }

    #[test]
    fn test_enriched_import_result_with_diagnostic() {
        let result = EnrichedImportResult::empty().with_diagnostic(ImportDiagnostic::new(
            ImportCode::ImporterReported,
            "Test warning",
        ));
        assert_eq!(result.diagnostics.len(), 1);
        assert_eq!(result.diagnostics[0].message, "Test warning");
    }

    #[test]
    fn test_enriched_into_import_result() {
        let d1 = make_test_txn_directive();
        let d2 = make_test_txn_directive();
        let entries = vec![
            (d1, make_test_enrichment(0, 0.95)),
            (d2, make_test_enrichment(1, 0.3)),
        ];
        let enriched = EnrichedImportResult::new(entries).with_diagnostic(ImportDiagnostic::new(
            ImportCode::ImporterReported,
            "A warning",
        ));

        let plain = enriched.into_import_result();
        // Directives preserved, enrichment dropped
        assert_eq!(plain.directives.len(), 2);
        assert_eq!(plain.sources.len(), 2);
        assert_eq!(plain.diagnostics.len(), 1);
        assert_eq!(plain.diagnostics[0].message, "A warning");
    }

    #[test]
    fn test_enriched_import_result_debug_and_clone() {
        let result = EnrichedImportResult::empty()
            .with_diagnostic(ImportDiagnostic::new(ImportCode::ImporterReported, "Test"));
        let debug_str = format!("{result:?}");
        assert!(debug_str.contains("EnrichedImportResult"));
        let cloned = result;
        assert_eq!(cloned.diagnostics.len(), 1);
    }

    // ========== directive_fingerprint Tests ==========

    #[test]
    fn test_directive_fingerprint_for_transaction() {
        let directive = make_test_txn_directive();
        let fp = directive_fingerprint(&directive);
        assert!(fp.is_some());
    }

    #[test]
    fn test_directive_fingerprint_none_for_non_transaction() {
        // Use a Balance directive
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let balance = rustledger_core::Balance::new(
            date,
            "Assets:Bank",
            Amount::new(Decimal::from_str("1000").unwrap(), "USD"),
        );
        let directive = Directive::Balance(balance);
        let fp = directive_fingerprint(&directive);
        assert!(fp.is_none());
    }
}
