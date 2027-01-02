//! CSV file importer.

use crate::config::{
    AmountFormat, ColumnSpec, CsvConfig, ImporterConfig, ImporterType, MappingMode, TimeSettings,
    format_carries_time,
};
use crate::{
    EnrichedImportResult, ImportCode, ImportDiagnostic, ImportResult, Importer, RowCoverage,
    SourceRef,
};
use anyhow::{Context, Result};
use jiff::civil::{Date, DateTime};
use jiff::tz::{Offset, TimeZone};
use rust_decimal::Decimal;
use rustc_hash::FxHashMap as HashMap;
use rustledger_core::{Amount, Directive, Posting, Transaction};
use rustledger_ops::categorize::{Rule, RuleDirection, RulePattern};
use rustledger_ops::enrichment::{CategorizationMethod, Enrichment};
use std::fs::File;
use std::io::{BufReader, Read};
use std::path::Path;

/// A column setting names a column the file doesn't have.
///
/// That is a header that isn't there, or an index past the last column.
/// It is raised once, before any row is read. Callers can downcast an
/// extraction error to it, e.g. to suggest another importer or column flags.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColumnNotInFile(String);

impl std::fmt::Display for ColumnNotInFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ColumnNotInFile {}

/// CSV file importer.
///
/// True unit struct — all parser state derives from the [`CsvConfig`]
/// passed to each helper or to [`Importer::extract`]. The compiled
/// [`AmountFormat`] (locale-and-pattern derived) is produced on the
/// fly from `CsvConfig::compile_amount_format()` at the start of each
/// extract call; per-row parse uses that compiled value.
///
/// The trait's [`Importer::extract_enriched`] is overridden here to
/// produce real categorization confidence via the rules engine, rather
/// than the cheap-default enrichment from the trait fallback.
// `Copy` is intentionally NOT derived: the trait `Importer` takes
// `&self` and clippy's `trivially_copy_pass_by_ref` would fire on
// every method. The struct has no fields anyway, so `Clone` is the
// useful capability.
#[derive(Debug, Default, Clone)]
pub struct CsvImporter;

impl Importer for CsvImporter {
    fn name(&self) -> &'static str {
        "CSV"
    }

    fn description(&self) -> &'static str {
        "Comma-separated values (CSV) file importer with configurable column mappings"
    }

    fn identify(&self, path: &Path) -> bool {
        path.extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("csv"))
    }

    fn extract(&self, path: &Path, config: &ImporterConfig) -> Result<ImportResult> {
        self.extract_file(path, config)
    }

    fn extract_enriched(
        &self,
        path: &Path,
        config: &ImporterConfig,
    ) -> Result<EnrichedImportResult> {
        self.extract_file_enriched(path, config)
    }
}

impl CsvImporter {
    /// Extract transactions from a file using the given importer config.
    pub fn extract_file(&self, path: &Path, config: &ImporterConfig) -> Result<ImportResult> {
        let file =
            File::open(path).with_context(|| format!("Failed to open file: {}", path.display()))?;
        let mut reader = BufReader::new(file);
        let mut content = String::new();
        reader.read_to_string(&mut content)?;
        self.extract_string(&content, config)
    }

    /// Extract transactions from string content using the given importer config.
    pub fn extract_string(&self, content: &str, config: &ImporterConfig) -> Result<ImportResult> {
        let ImporterType::Csv(csv_config) = &config.importer_type;
        // Build the categorization engine once and share it with the row loop —
        // the single source also used by the enriched path. `extract_string_enriched`
        // builds it once and reuses it for enrichment too, so the engine (which
        // compiles the merchant regexes) is never constructed twice per call.
        let engine = Self::build_rules_engine(csv_config);
        self.extract_string_with_engine(content, config, &engine)
    }

    /// Row-extraction core shared by [`Self::extract_string`] and
    /// [`Self::extract_string_enriched`], parameterized on a pre-built rules
    /// engine so it is constructed exactly once per extract call.
    fn extract_string_with_engine(
        &self,
        content: &str,
        config: &ImporterConfig,
        engine: &rustledger_ops::categorize::RulesEngine,
    ) -> Result<ImportResult> {
        // Irrefutable today because `ImporterType` has a single variant.
        // If a new variant is added the compiler will catch this as
        // refutable — that's intentional load-bearing safety; do NOT
        // "fix" it with `unreachable!()`. Return a typed error or
        // exhaustive match instead.
        let ImporterType::Csv(csv_config) = &config.importer_type;
        // Compile the amount parser once for the whole file. `NumberFormat::new`
        // is non-trivial and parse_row runs per row, so we'd repeat the
        // compile thousands of times if we did it inside the loop.
        let amount_format = csv_config.compile_amount_format()?;
        let time = csv_config.compile_time()?;

        // Refuse up front rather than once per row: with no `currency` and no
        // `currency_column`, no row can say what it is denominated in.
        if config.currency.is_none() && csv_config.currency_column.is_none() {
            anyhow::bail!(
                "no currency configured: set `currency` on the importer (or a \
                 `currency_column`); there is no default currency"
            );
        }

        let mut reader = Self::reader(content, csv_config)?;

        // Build column name to index map from headers
        let headers = Self::read_header(&mut reader, csv_config)?.unwrap_or_default();
        Self::check_duplicate_column_names(&headers, csv_config)?;
        Self::check_columns_present(csv_config, &headers)?;
        if let Some(id_col) = &csv_config.transaction_id_column {
            Self::check_transaction_id_column(id_col, csv_config, &headers)?;
        }
        let header_map: HashMap<String, usize> = headers
            .into_iter()
            .enumerate()
            .map(|(i, h)| (h, i))
            .collect();

        let mut result = ImportResult::empty().with_coverage(RowCoverage::Complete);
        // The data-row ordinal: the header is not counted, the `skip_rows`
        // rows are (the number `Row N:` and `--force-import row:<n>` use).
        let mut row_num = csv_config.skip_rows;
        // Rows per id link, to catch a `transaction_id_column` whose values
        // repeat. Dedup treats an equal id (with equal money) as the same
        // transaction on any date, so a column that is not unique per
        // transaction (a category, a type, a date) would make it match the
        // wrong rows. Each row with its directive's index and its source.
        let mut id_rows: HashMap<String, Vec<(usize, usize, SourceRef)>> = HashMap::default();

        // Every data row ends up as exactly one of: a directive (its
        // `sources` entry names the row), or one diagnostic whose status is
        // skipped or rejected. The `skip_rows` rows are the user's own
        // choice and are outside that: no diagnostic, not counted as data.
        // A line with nothing on it is not a record at all (the csv reader
        // passes over it), so it has no row number.
        for record in reader.records().skip(csv_config.skip_rows) {
            row_num += 1;
            let record = match record {
                Ok(r) => r,
                Err(e) => {
                    let line = e.position().map(|p| record_line(content, p));
                    result.push_diagnostic(
                        ImportDiagnostic::new(
                            ImportCode::RowMalformed,
                            format!("Row {row_num}: parse error: {e}"),
                        )
                        .at(row_source(row_num, line)),
                    );
                    continue;
                }
            };
            let source = row_source(row_num, record.position().map(|p| record_line(content, p)));

            match self.parse_row(
                &record,
                config,
                csv_config,
                &amount_format,
                &time,
                &header_map,
                engine,
            ) {
                Ok((txn, notes)) => {
                    let index = result.directives.len();
                    if csv_config.transaction_id_column.is_some()
                        && let Some(link) = txn.links().iter().find(|l| {
                            l.as_str()
                                .starts_with(rustledger_ops::dedup::CSV_ID_LINK_PREFIX)
                        })
                    {
                        id_rows.entry(link.as_str().to_string()).or_default().push((
                            row_num,
                            index,
                            source.clone(),
                        ));
                    }
                    let mut directive = Directive::Transaction(txn);
                    // A cell's control characters, neutralized before they
                    // reach the ledger (#2538).
                    let fields = crate::imported_text::neutralize_directive(&mut directive);
                    if !fields.is_empty() {
                        result.push_diagnostic(
                            ImportDiagnostic::new(
                                ImportCode::TextNeutralized,
                                crate::imported_text::warning(&format!("Row {row_num}"), &fields),
                            )
                            .at(source.clone())
                            .for_directive(index),
                        );
                    }
                    // One diagnostic per row, however many of its times were
                    // left out, so a summary counts rows.
                    if !notes.is_empty() {
                        result.push_diagnostic(
                            ImportDiagnostic::new(
                                ImportCode::TimeOmitted,
                                format!("Row {row_num}: {}", notes.join("; ")),
                            )
                            .at(source.clone())
                            .for_directive(index),
                        );
                    }
                    result.push(directive, Some(source));
                }
                Err(dropped) => {
                    result.push_diagnostic(
                        ImportDiagnostic::new(
                            dropped.code,
                            format!("Row {row_num}: {}", dropped.message),
                        )
                        .at(source),
                    );
                }
            }
        }

        // One diagnostic per row whose id another row shares, each naming
        // the others, in row order. The rows were imported.
        let mut repeated: Vec<(String, Vec<(usize, usize, SourceRef)>)> = id_rows
            .into_iter()
            .filter(|(_, rows)| rows.len() > 1)
            .collect();
        repeated.sort_by_key(|(_, rows)| rows[0].0);
        let mut repeats: Vec<(usize, ImportDiagnostic)> = Vec::new();
        for (link, rows) in &repeated {
            for (row, index, source) in rows {
                let others: Vec<String> = rows
                    .iter()
                    .filter(|(r, _, _)| r != row)
                    .map(|(r, _, _)| r.to_string())
                    .collect();
                repeats.push((
                    *row,
                    ImportDiagnostic::new(
                        ImportCode::RepeatedTransactionId,
                        format!(
                            "Row {row}: transaction id ^{link} is also on row(s) {}; \
                             `transaction_id_column` should name a column that is unique \
                             per transaction, or `extract --existing` may match the wrong \
                             rows",
                            others.join(", "),
                        ),
                    )
                    .at(source.clone())
                    .for_directive(*index),
                ));
            }
        }
        repeats.sort_by_key(|(row, _)| *row);
        result
            .diagnostics
            .extend(repeats.into_iter().map(|(_, d)| d));

        Ok(result)
    }

    /// Extract transactions from a file with enrichment metadata.
    ///
    /// Each transaction is paired with an [`Enrichment`] that includes a
    /// stable fingerprint and categorization confidence.
    pub fn extract_file_enriched(
        &self,
        path: &Path,
        config: &ImporterConfig,
    ) -> Result<EnrichedImportResult> {
        let file =
            File::open(path).with_context(|| format!("Failed to open file: {}", path.display()))?;
        let mut reader = BufReader::new(file);
        let mut content = String::new();
        reader.read_to_string(&mut content)?;
        self.extract_string_enriched(&content, config)
    }

    /// Extract transactions from string content with enrichment metadata.
    ///
    /// Builds a [`rustledger_ops::categorize::RulesEngine`] from the config's mappings, regex mappings,
    /// and optionally the merchant dictionary. Each directive is enriched with
    /// categorization confidence, method, and a stable fingerprint.
    pub fn extract_string_enriched(
        &self,
        content: &str,
        config: &ImporterConfig,
    ) -> Result<EnrichedImportResult> {
        let ImporterType::Csv(csv_config) = &config.importer_type;

        // Build the rules engine ONCE and use it for both row extraction and
        // enrichment, instead of building it inside `extract_string` and again
        // here (the engine compiles the merchant regexes).
        let engine = Self::build_rules_engine(csv_config);
        let result = self.extract_string_with_engine(content, config, &engine)?;
        Ok(result.enrich_with(|i, directive| Self::enrich_directive(directive, &engine, i)))
    }

    /// Build enrichment metadata for a single imported directive.
    fn enrich_directive(
        directive: &Directive,
        engine: &rustledger_ops::categorize::RulesEngine,
        index: usize,
    ) -> Enrichment {
        let (confidence, method) = if let Directive::Transaction(txn) = directive {
            let payee = txn.payee.as_ref().map(rustledger_core::InternedStr::as_str);
            // The first posting is the bank leg, already sign-adjusted for
            // `invert_amounts`, so its number is the row's signed amount.
            let narration = txn.narration.as_str();
            let rule_match = match txn.postings.first().and_then(|posting| posting.amount()) {
                Some(amount) => {
                    engine.categorize_with_signed_amount(payee, narration, amount.number)
                }
                None => engine.categorize(payee, narration),
            };
            if let Some(rule_match) = rule_match {
                (rule_match.confidence, rule_match.method)
            } else {
                (0.0, CategorizationMethod::Default)
            }
        } else {
            (1.0, CategorizationMethod::Manual)
        };

        let fingerprint = crate::directive_fingerprint(directive);

        Enrichment {
            directive_index: index,
            confidence,
            method,
            alternatives: vec![],
            fingerprint,
        }
    }

    fn parse_row(
        &self,
        record: &csv::StringRecord,
        config: &ImporterConfig,
        csv_config: &CsvConfig,
        amount_format: &AmountFormat,
        time: &TimeSettings,
        header_map: &HashMap<String, usize>,
        engine: &rustledger_ops::categorize::RulesEngine,
    ) -> std::result::Result<(Transaction, Vec<String>), RowDrop> {
        // Get date. No `Row N:` prefix on these messages: `parse_row`'s
        // caller adds `Row {row_num}: ` to every one it returns, so prefixing
        // here too produced a doubled `Row 1: Row 1: ...`.
        if let Some(drop) = Self::index_past_row_end(record, "date_column", &csv_config.date_column)
        {
            return Err(drop);
        }
        let date_str = self
            .get_column(record, &csv_config.date_column, header_map)
            .with_context(|| "missing date column".to_string())
            .map_err(RowDrop::from_error(ImportCode::ColumnUnreadable))?;

        // A blank date is a footer, a separator or an empty line of cells:
        // skipped, with a note, since it is also where a wrong
        // `date_column` hides.
        if date_str.trim().is_empty() {
            return Err(RowDrop::new(
                ImportCode::BlankDate,
                "the date cell is blank, so the row is skipped",
            ));
        }

        let stamp = read_stamp(&csv_config.date_format, date_str.trim(), time.zone.as_ref())
            .with_context(|| {
                format!(
                    "failed to parse date '{}' with format '{}'",
                    date_str, csv_config.date_format
                )
            })
            .map_err(RowDrop::from_error(ImportCode::InvalidDate))?;
        let date = stamp.date;
        let mut notes = Vec::new();

        // Get narration
        let narration = csv_config
            .narration_column
            .as_ref()
            .and_then(|col| self.get_column(record, col, header_map).ok())
            .map(|s| s.trim().to_string())
            .unwrap_or_default();

        // Get payee
        let payee = csv_config
            .payee_column
            .as_ref()
            .and_then(|col| self.get_column(record, col, header_map).ok())
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());

        // Get amount
        let amount = self.parse_amount(record, csv_config, amount_format, header_map)?;

        // Skip zero-amount rows by default. Users can opt out via
        // `skip_zero_amounts(false)` to preserve every source row (issue #972).
        if csv_config.skip_zero_amounts && amount == Decimal::ZERO {
            return Err(RowDrop::new(
                ImportCode::ZeroAmount,
                "the amount is zero, and zero amounts are skipped",
            ));
        }

        let final_amount = if csv_config.invert_sign {
            -amount
        } else {
            amount
        };

        // Per-row currency from a currency column (e.g. multi-currency
        // exports). A configured column that can't be read is a config error
        // (wrong name/index) — surface it rather than silently falling back,
        // which would reintroduce the "multi-currency becomes mono-currency"
        // bug. A blank cell is legitimate and falls back to the default.
        //
        // There is no built-in default currency. One used to be `USD`, which
        // booked every row of a euro account's statement in dollars without a
        // word when the config named no currency (#2464). A row whose currency
        // nothing states is refused instead.
        let default_currency = || {
            config.currency.clone().ok_or_else(|| {
                RowDrop::new(
                    ImportCode::NoCurrency,
                    "no currency: the row has none and the importer config sets no `currency`",
                )
            })
        };
        let currency = match &csv_config.currency_column {
            Some(col) => {
                if let Some(drop) = Self::index_past_row_end(record, "currency_column", col) {
                    return Err(drop);
                }
                let cell = self
                    .get_column(record, col, header_map)
                    .context("failed to read configured currency column")
                    .map_err(RowDrop::from_error(ImportCode::ColumnUnreadable))?;
                let cell = cell.trim();
                if cell.is_empty() {
                    default_currency()?
                } else {
                    Self::cell_currency(cell, col)
                        .map_err(RowDrop::from_error(ImportCode::InvalidCurrency))?
                }
            }
            None => default_currency()?,
        };

        // Create the transaction posting
        let amount = Amount::new(final_amount, &currency);
        let posting = Posting::new(&config.account, amount);

        // Create balancing posting (auto-interpolated)
        // Outflows (money leaving the account) go to expenses, inflows to
        // income. The sign→direction rule is `RuleDirection::from_signed_amount`,
        // the same one direction-aware rules match on, so a rule and the default
        // never disagree on a row's direction.
        let default_contra = match RuleDirection::from_signed_amount(final_amount) {
            RuleDirection::Outflow => csv_config
                .default_expense
                .as_deref()
                .unwrap_or("Expenses:Unknown"),
            RuleDirection::Inflow => csv_config
                .default_income
                .as_deref()
                .unwrap_or("Income:Unknown"),
        };
        // Borrow the matched account (or the default) as `&str` — no per-row
        // `String` allocation when a rule doesn't match.
        let rule_match =
            engine.categorize_with_signed_amount(payee.as_deref(), &narration, final_amount);
        let contra_account = rule_match
            .as_ref()
            .map_or(default_contra, |m| m.account.as_str());
        let contra_posting = Posting::auto(contra_account);

        // Build the transaction
        let mut txn = Transaction::new(date, &narration)
            .with_flag('*')
            .with_synthesized_posting(posting)
            .with_synthesized_posting(contra_posting);

        if let Some(p) = payee {
            txn = txn.with_payee(p);
        }

        // A second date column (e.g. a value date alongside the booking date)
        // is preserved as transaction metadata so the timestamp isn't dropped
        // (#1623). A missing/unparseable secondary value is skipped silently
        // rather than failing the row — it is supplementary, not the txn date.
        let secondary = csv_config.secondary_date.as_ref().and_then(|sd| {
            let raw = self.get_column(record, &sd.column, header_map).ok()?.trim();
            if raw.is_empty() {
                return None;
            }
            let stamp = read_stamp(&sd.format, raw, time.zone.as_ref()).ok()?;
            Some((sd, raw, stamp))
        });

        // The date column's time, as an RFC 3339 string with its offset
        // (#3472). A key another value of this row needs, or one the pipeline
        // writes itself, is never overwritten: the time is left out, the
        // reason is the row's note, and the secondary date (`time` under a
        // legacy `secondary_date_column = "Time"`) is kept as it always was.
        match stamp.time {
            Time::Kept(instant) => {
                let key = &time.time_key;
                let problem = key.problem.clone().or_else(|| {
                    secondary
                        .as_ref()
                        .filter(|(sd, ..)| sd.meta_key == key.key)
                        .map(|(sd, ..)| {
                            format!(
                                "is also the key of the secondary date (`secondary_date_key` \
                                 {:?}), which is kept",
                                sd.meta_key
                            )
                        })
                });
                match problem {
                    None => {
                        txn.meta
                            .insert(key.key.clone(), rustledger_core::MetaValue::String(instant));
                    }
                    Some(problem) => notes.push(format!(
                        "the date-time '{}' cannot be stored under `{}`, which {problem}, \
                         so only its date is kept",
                        date_str.trim(),
                        key.key
                    )),
                }
            }
            Time::Omitted(why) => notes.push(format!(
                "the date-time '{}' {why}, so only its date is kept",
                date_str.trim()
            )),
            Time::Absent => {}
        }

        // The secondary column's time, when the cell has one, goes under
        // `<key>_time`; a time that cannot be kept is a note, and the date is
        // kept as before.
        if let Some((sd, raw, second)) = secondary {
            txn.meta.insert(
                sd.meta_key.clone(),
                rustledger_core::MetaValue::Date(second.date),
            );
            match (second.time, &time.secondary_time_key) {
                (Time::Kept(instant), Some(key)) => {
                    let taken = txn.meta.contains_key(&key.key);
                    match (&key.problem, taken) {
                        (None, false) => {
                            txn.meta.insert(
                                key.key.clone(),
                                rustledger_core::MetaValue::String(instant),
                            );
                        }
                        (problem, _) => notes.push(format!(
                            "the {} date-time '{raw}' cannot be stored under `{}`, which {}, \
                             so only its date is kept",
                            sd.meta_key,
                            key.key,
                            problem
                                .as_deref()
                                .unwrap_or("is also the key of another value of the row")
                        )),
                    }
                }
                (Time::Omitted(why), _) => notes.push(format!(
                    "the {} date-time '{raw}' {why}, so only its date is kept",
                    sd.meta_key
                )),
                _ => {}
            }
        }

        // A source-assigned transaction id becomes a `^csv-<id>` link (#2387),
        // the CSV counterpart of OFX's `^ofx-<FITID>`: dedup trusts an equal
        // id link as identity. A configured column that cannot be read is a
        // config error, like `currency_column`; a blank cell adds no link.
        if let Some(col) = &csv_config.transaction_id_column {
            let cell = self
                .get_column(record, col, header_map)
                .context("failed to read configured transaction id column")
                .map_err(RowDrop::from_error(ImportCode::ColumnUnreadable))?;
            if let Some(link) =
                rustledger_ops::dedup::id_link(rustledger_ops::dedup::CSV_ID_LINK_PREFIX, cell)
            {
                txn = txn.with_link(link);
            }
        }

        Ok((txn, notes))
    }

    /// The CSV reader every pass over a file uses, so the header that
    /// [`Self::header`] reports is the header extraction reads.
    ///
    /// # Errors
    ///
    /// Returns an error if the delimiter is not one ASCII character
    /// ([`CsvConfig::delimiter_byte`]).
    fn reader<'a>(content: &'a str, csv_config: &CsvConfig) -> Result<csv::Reader<&'a [u8]>> {
        Ok(csv::ReaderBuilder::new()
            .has_headers(csv_config.has_header)
            .delimiter(csv_config.delimiter_byte()?)
            .from_reader(content.as_bytes()))
    }

    /// The header row's column names, in order, or `None` for a headerless
    /// config.
    fn read_header(
        reader: &mut csv::Reader<&[u8]>,
        csv_config: &CsvConfig,
    ) -> Result<Option<Vec<String>>> {
        if !csv_config.has_header {
            return Ok(None);
        }
        Ok(Some(
            reader.headers()?.iter().map(ToString::to_string).collect(),
        ))
    }

    /// The column names of `content`'s header row as extraction would read
    /// them under `csv_config` (its delimiter and `has_header`; `skip_rows`
    /// skips data rows after the header, so it does not move the header), or
    /// `None` when the config says the file has no header.
    ///
    /// For choosing between importer entries by the columns a file has
    /// (#2295): it shares the reader with extraction, so a column this
    /// reports is one a column name in the config will find.
    ///
    /// # Errors
    ///
    /// Returns an error when the header row is not valid CSV, or the
    /// delimiter is not one ASCII character.
    pub fn header(content: &str, csv_config: &CsvConfig) -> Result<Option<Vec<String>>> {
        Self::read_header(&mut Self::reader(content, csv_config)?, csv_config)
    }

    /// Reject duplicate headers only when a configured column refers to them
    /// by name. Unreferenced duplicate headers are harmless, and index-based
    /// configuration remains unambiguous.
    fn check_duplicate_column_names(headers: &[String], csv_config: &CsvConfig) -> Result<()> {
        if !csv_config.has_header {
            return Ok(());
        }

        // Keyed by the setting name users write (`importers.toml` key, and
        // the `--<key>` CLI flag), so the error can name the setting to fix.
        let columns = [
            ("date_column", Some(&csv_config.date_column)),
            ("narration_column", csv_config.narration_column.as_ref()),
            ("payee_column", csv_config.payee_column.as_ref()),
            ("amount_column", Self::amount_column_in_use(csv_config)),
            ("debit_column", csv_config.debit_column.as_ref()),
            ("credit_column", csv_config.credit_column.as_ref()),
            ("currency_column", csv_config.currency_column.as_ref()),
            (
                "secondary_date_column",
                csv_config.secondary_date.as_ref().map(|s| &s.column),
            ),
            (
                "transaction_id_column",
                csv_config.transaction_id_column.as_ref(),
            ),
        ];

        for (key, spec) in columns {
            let Some(ColumnSpec::Name(name)) = spec else {
                continue;
            };

            let positions: Vec<usize> = headers
                .iter()
                .enumerate()
                .filter_map(|(index, header)| (header == name).then_some(index))
                .collect();

            if let [first, ..] = positions[..]
                && positions.len() > 1
            {
                let listed = positions
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                anyhow::bail!(
                    "{key} {name:?} matches more than one column of the CSV header \
                     (0-based positions {listed}); give the 0-based index of the one \
                     you mean instead, e.g. {key} = {first}"
                );
            }
        }

        Ok(())
    }

    /// The `amount_column` the importer actually reads: none when a debit or
    /// credit column is configured, since `parse_amount` then ignores it (the
    /// builder's default `"Amount"` included).
    const fn amount_column_in_use(csv_config: &CsvConfig) -> Option<&ColumnSpec> {
        if csv_config.debit_column.is_some() || csv_config.credit_column.is_some() {
            None
        } else {
            csv_config.amount_column.as_ref()
        }
    }

    /// A configured column that a file with a header doesn't have: the
    /// setting `key` names a header that isn't there, or an index past the
    /// last column. `None` when the column exists.
    fn missing_column(key: &str, spec: &ColumnSpec, names: &[&str]) -> Option<anyhow::Error> {
        match spec {
            ColumnSpec::Name(name) if !names.contains(&name.as_str()) => {
                let close = names
                    .iter()
                    .find(|h| h.trim().eq_ignore_ascii_case(name.trim()));
                let hint = close.map_or(String::new(), |h| format!("; did you mean {h:?}?"));
                Some(anyhow::Error::new(ColumnNotInFile(format!(
                    "{key} {name:?} is not a column of this file (its columns: {}){hint}",
                    names.join(", ")
                ))))
            }
            ColumnSpec::Index(i) if *i >= names.len() => {
                Some(anyhow::Error::new(ColumnNotInFile(format!(
                    "{key} {i} is past the last column of this file \
                     (it has {} columns, numbered from 0)",
                    names.len()
                ))))
            }
            _ => None,
        }
    }

    /// A column the config needs on every row (date, amount, debit, credit,
    /// currency) that the header lacks, caught once, up front: nothing in the
    /// file could import, so one error naming the setting beats rejecting
    /// every row with the same `COLUMN_UNREADABLE`, like the other
    /// configuration checks here (a duplicate header, `transaction_id_column`,
    /// no currency). The optional text columns (narration, payee, secondary
    /// date) still read as blank when missing. A headerless file has no names
    /// to check; its out-of-range indices stay per-row.
    fn check_columns_present(csv_config: &CsvConfig, headers: &[String]) -> Result<()> {
        if !csv_config.has_header {
            return Ok(());
        }
        // The header as written, blank and repeated names included: an index
        // is checked against the header's width, not its distinct names.
        let names: Vec<&str> = headers.iter().map(String::as_str).collect();
        let required = [
            ("date_column", Some(&csv_config.date_column)),
            ("amount_column", Self::amount_column_in_use(csv_config)),
            ("debit_column", csv_config.debit_column.as_ref()),
            ("credit_column", csv_config.credit_column.as_ref()),
            ("currency_column", csv_config.currency_column.as_ref()),
        ];
        for (key, spec) in required {
            if let Some(error) = spec.and_then(|spec| Self::missing_column(key, spec, &names)) {
                return Err(error);
            }
        }
        Ok(())
    }

    /// Misconfigurations of `transaction_id_column` caught once, up front,
    /// with a message naming the key, rather than as one context-free warning
    /// per row followed by "no transactions were extracted" (or, worse, as
    /// links that make `extract --existing` match the wrong rows):
    ///
    /// - a name the header lacks, with a hint when it differs from a header
    ///   only in case or surrounding whitespace;
    /// - an index past the header's last column;
    /// - the same column as one the importer already reads for something else
    ///   (`amount_column`, `date_column`, ...): those values are not unique per
    ///   transaction, and id dedup trusts an equal id with equal money as the
    ///   same transaction on any date.
    fn check_transaction_id_column(
        id_col: &ColumnSpec,
        csv_config: &CsvConfig,
        headers: &[String],
    ) -> Result<()> {
        if !csv_config.has_header {
            return Ok(());
        }
        // The header as written (see `check_columns_present`): `names[i]` is
        // the header of column `i` even when names repeat or are blank.
        let names: Vec<&str> = headers.iter().map(String::as_str).collect();
        if let Some(error) = Self::missing_column("transaction_id_column", id_col, &names) {
            return Err(error);
        }
        // A name resolves as `get_column` does: through the name->index map,
        // whose last occurrence wins. A name used by a setting that repeats
        // in the header was refused by `check_duplicate_column_names`.
        let resolve = |spec: &ColumnSpec| match spec {
            ColumnSpec::Name(n) => names.iter().rposition(|h| h == n),
            ColumnSpec::Index(i) => Some(*i),
        };
        let Some(index) = resolve(id_col) else {
            return Ok(());
        };
        let others = [
            ("date_column", Some(&csv_config.date_column)),
            ("amount_column", Self::amount_column_in_use(csv_config)),
            ("debit_column", csv_config.debit_column.as_ref()),
            ("credit_column", csv_config.credit_column.as_ref()),
            ("narration_column", csv_config.narration_column.as_ref()),
            ("payee_column", csv_config.payee_column.as_ref()),
            ("currency_column", csv_config.currency_column.as_ref()),
            (
                "secondary_date_column",
                csv_config.secondary_date.as_ref().map(|s| &s.column),
            ),
        ];
        for (key, spec) in others {
            if spec.and_then(resolve) == Some(index) {
                anyhow::bail!(
                    "transaction_id_column names the same column as `{key}` ({:?}); \
                     it must be a column whose value is unique per transaction",
                    names[index]
                );
            }
        }
        Ok(())
    }

    /// Build the categorization [`rustledger_ops::categorize::RulesEngine`] from
    /// a CSV config — the single source consulted by BOTH the plain
    /// (`extract`/`extract_string`) and enriched (`extract_string_enriched`)
    /// paths. Loads field- and direction-aware mappings, legacy substring and
    /// regex mappings in that order, followed by the built-in merchant
    /// dictionary (when `use_merchant_dict`). Previously the plain path used
    /// a bespoke matcher that silently skipped `regex_mappings`.
    fn build_rules_engine(csv_config: &CsvConfig) -> rustledger_ops::categorize::RulesEngine {
        let mut engine = rustledger_ops::categorize::RulesEngine::new();
        for mapping in &csv_config.mapping_rules {
            // The same account both ways (the `account` form) is one
            // direction-less rule; otherwise one rule per configured side.
            let targets: Vec<(&String, Option<RuleDirection>)> =
                match (&mapping.outflow, &mapping.inflow) {
                    (Some(out), Some(inn)) if out == inn => vec![(out, None)],
                    (out, inn) => [
                        (out, Some(RuleDirection::Outflow)),
                        (inn, Some(RuleDirection::Inflow)),
                    ]
                    .into_iter()
                    .filter_map(|(account, direction)| account.as_ref().map(|a| (a, direction)))
                    .collect(),
                };
            for (account, direction) in targets {
                let pattern = match mapping.mode {
                    MappingMode::Contains => RulePattern::Substring(mapping.pattern.to_lowercase()),
                    MappingMode::Exact => RulePattern::Exact(mapping.pattern.to_lowercase()),
                };
                engine.add_rule_for_field_and_direction(
                    Rule {
                        name: None,
                        pattern,
                        account: account.clone(),
                        priority: 0,
                    },
                    mapping.field,
                    direction,
                );
            }
        }
        engine.load_from_mappings(&csv_config.mappings);
        if !csv_config.regex_mappings.is_empty() {
            engine.load_from_regex_mappings(&csv_config.regex_mappings);
        }
        if csv_config.use_merchant_dict {
            engine.load_merchant_dict();
        }
        engine
    }

    /// The commodity a `currency_column` cell names (#2516).
    ///
    /// A cell the parser cannot read as a commodity used to be written into
    /// the posting as is, and failed much later as "canonical formatter
    /// failed to re-parse", naming neither the row, the column nor the value.
    /// It is now a row error naming the column and the value (the caller adds
    /// the row number).
    ///
    /// A lower- or mixed-case code (`usd`, `Eur`) is upper-cased: commodities
    /// are upper-case in the ledger, the cell comes from the bank's file
    /// where the user cannot fix it, and an ISO 4217 code means the same in
    /// either case, so `usd` can only mean `USD`. Only the case changes; a
    /// value that is still not a commodity after it (`€`, `US$`) is refused.
    /// This differs on purpose from a configured `currency = "usd"`, which
    /// the CLI refuses: that value is the user's own and fixed once at its
    /// source.
    fn cell_currency(cell: &str, col: &ColumnSpec) -> Result<String> {
        if rustledger_parser::is_valid_currency(cell) {
            return Ok(cell.to_string());
        }
        // Validated AFTER the case change, so only a value that is a
        // commodity once upper-cased gets through: `to_ascii_uppercase`
        // leaves non-ASCII alone, so full-width `ｕｓｄ` stays invalid. The
        // caller has already trimmed surrounding whitespace.
        let upper = cell.to_ascii_uppercase();
        if rustledger_parser::is_valid_currency(&upper) {
            return Ok(upper);
        }
        let column = match col {
            ColumnSpec::Name(name) => format!("{name:?}"),
            ColumnSpec::Index(i) => format!("{i}"),
        };
        // Worded like the configured-currency check in the CLI (#2498):
        // "<source> is <value>, which is not a valid commodity (...)".
        anyhow::bail!(
            "currency_column {column} is {cell:?}, which is not a valid commodity \
             (commodities are upper-case, like `USD` or `EUR`)"
        )
    }

    fn get_column<'a>(
        &self,
        record: &'a csv::StringRecord,
        spec: &ColumnSpec,
        header_map: &HashMap<String, usize>,
    ) -> Result<&'a str> {
        let index = match spec {
            ColumnSpec::Index(i) => *i,
            ColumnSpec::Name(name) => *header_map
                .get(name)
                .with_context(|| format!("Column '{name}' not found in header"))?,
        };

        record
            .get(index)
            .with_context(|| format!("Column index {index} out of bounds"))
    }

    /// A column index (setting `key`) past this row's last cell, as
    /// `COLUMN_UNREADABLE` naming the setting, the index and the row's
    /// width: in a headerless file that is the only place an out-of-range
    /// index shows (#3589 for the amount, debit and credit columns, #3626
    /// for the date and currency columns). `None` for a name, or an index
    /// the row has.
    fn index_past_row_end(
        record: &csv::StringRecord,
        key: &str,
        spec: &ColumnSpec,
    ) -> Option<RowDrop> {
        match spec {
            ColumnSpec::Index(i) if *i >= record.len() => Some(RowDrop::new(
                ImportCode::ColumnUnreadable,
                format!(
                    "{key} {i} is past the last cell of this row \
                     (it has {} cells, numbered from 0)",
                    record.len()
                ),
            )),
            _ => None,
        }
    }

    /// The cell an amount, debit or credit column (setting `key`) names on
    /// this row; an index past the row's end is
    /// [`Self::index_past_row_end`]'s error.
    fn amount_cell<'a>(
        &self,
        record: &'a csv::StringRecord,
        key: &str,
        spec: &ColumnSpec,
        header_map: &HashMap<String, usize>,
    ) -> std::result::Result<&'a str, RowDrop> {
        if let Some(drop) = Self::index_past_row_end(record, key, spec) {
            return Err(drop);
        }
        self.get_column(record, spec, header_map)
            .map_err(RowDrop::from_error(ImportCode::ColumnUnreadable))
    }

    fn parse_amount(
        &self,
        record: &csv::StringRecord,
        csv_config: &CsvConfig,
        amount_format: &AmountFormat,
        header_map: &HashMap<String, usize>,
    ) -> std::result::Result<Decimal, RowDrop> {
        // If we have separate debit/credit columns
        if csv_config.debit_column.is_some() || csv_config.credit_column.is_some() {
            let mut amount = Decimal::ZERO;
            // Track whether ANY non-blank cell failed to parse. A blank cell
            // is normal (banks leave one of debit/credit blank), but a non-
            // blank cell that won't parse is a malformed row — surface it
            // instead of silently importing 0 (which becomes a real 0.00
            // transaction once `--include-zero-amounts` is set).
            let mut any_parse_failure = false;

            // A configured column that is missing from the header or the row
            // is a misconfiguration (`COLUMN_UNREADABLE`, as for a single
            // amount column), not a blank cell: reading it as 0 would hide it.
            if let Some(debit_col) = &csv_config.debit_column {
                let debit_str = self.amount_cell(record, "debit_column", debit_col, header_map)?;
                if !debit_str.trim().is_empty() {
                    match amount_format.parse(debit_str) {
                        Ok(val) => amount -= val, // Debits are negative
                        Err(_) => any_parse_failure = true,
                    }
                }
            }

            if let Some(credit_col) = &csv_config.credit_column {
                let credit_str =
                    self.amount_cell(record, "credit_column", credit_col, header_map)?;
                if !credit_str.trim().is_empty() {
                    match amount_format.parse(credit_str) {
                        Ok(val) => amount += val, // Credits are positive
                        Err(_) => any_parse_failure = true,
                    }
                }
            }

            // Strict: any non-blank cell that fails to parse is a malformed
            // row, regardless of what the other side produced. Returning a
            // half-credit value would silently mask the error (e.g. typo'd
            // debit "abc" + credit "100" would import as +100, dropping the
            // true debit).
            if any_parse_failure {
                return Err(RowDrop::new(
                    ImportCode::InvalidAmount,
                    "Failed to parse debit/credit amount",
                ));
            }

            return Ok(amount);
        }

        // Single amount column
        let amount_col = csv_config.amount_column.as_ref().ok_or_else(|| {
            RowDrop::new(ImportCode::ColumnUnreadable, "No amount column configured")
        })?;

        let amount_str = self.amount_cell(record, "amount_column", amount_col, header_map)?;

        // The whole chain, so the row warning names the cell and the pattern.
        amount_format.parse(amount_str).map_err(|e| {
            RowDrop::new(
                ImportCode::InvalidAmount,
                format!("Failed to parse amount {amount_str:?}: {e:#}"),
            )
        })
    }
}

/// Why a row produced no transaction: a code whose status is skipped or
/// rejected, and the message (without the `Row N:` the caller adds).
struct RowDrop {
    code: ImportCode,
    message: String,
}

impl RowDrop {
    fn new(code: ImportCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    /// Wrap an error as a drop with `code`, its message the error's own
    /// outermost context (what the row warning always said).
    fn from_error(code: ImportCode) -> impl FnOnce(anyhow::Error) -> Self {
        move |e| Self::new(code, e.to_string())
    }
}

/// What a cell says about the time of day.
enum Time {
    /// The cell is a date.
    Absent,
    /// The instant, as an RFC 3339 string with an offset.
    Kept(String),
    /// A time that cannot be written as one: no offset and no `time_zone`
    /// to read it in, a local time that is not one instant there (a DST gap
    /// or fold), an offset with seconds, a zone name in the cell. Never
    /// guessed or rounded: the row keeps its date and says so
    /// (`TIME_OMITTED`). The text completes "the date-time '…' ".
    Omitted(String),
}

/// A date-time cell resolved: the entry's date, and what became of its time.
struct Stamp {
    date: Date,
    time: Time,
}

/// Read `text` with `format` and date it. `format` is a strftime-style
/// format, or `rfc3339` for strict RFC 3339 with an offset.
///
/// - A date-only cell is its date; nothing else changes.
/// - A cell with an offset keeps its instant, written as RFC 3339. It is
///   dated in `zone` when there is one (so `2024-01-15T23:30:00Z` is
///   2024-01-16 in Berlin), else as written.
/// - A cell with a time and no offset is read as local time in `zone`, whose
///   offset at that instant is the one written. With no `zone`, or a local
///   time that does not exist or happens twice there, the time is
///   [`Time::Omitted`] and the date is the one written.
///
/// # Errors
///
/// Returns an error if the cell does not parse.
fn read_stamp(format: &str, text: &str, zone: Option<&TimeZone>) -> Result<Stamp> {
    if format == "rfc3339" {
        return rfc3339_stamp(text, zone);
    }
    let tm = jiff::fmt::strtime::parse(format, text)?;
    let date = tm.to_date()?;
    // An hour is what makes a cell a date-time (`to_time` alone reads a
    // format with no hour as midnight); `%I` without `%p` has none to read.
    if tm.hour().is_none() && !format_carries_time(format) {
        return Ok(Stamp {
            date,
            time: Time::Absent,
        });
    }
    let omitted = |why: String| Stamp {
        date,
        time: Time::Omitted(why),
    };
    // `%Q` can name a zone in the cell; reading it as the importer's own
    // would be wrong, and honoring it is not supported.
    if tm.iana_time_zone().is_some() {
        return Ok(omitted(
            "names a time zone (`%Q`), which is not read; use an offset (`%:z`)".to_string(),
        ));
    }
    let time = match tm.to_time() {
        Ok(time) => time,
        Err(e) => {
            return Ok(omitted(format!(
                "has a time of day that cannot be read: {e}"
            )));
        }
    };
    let dt = date.to_datetime(time);
    Ok(match tm.offset() {
        Some(offset) => match offset.to_timestamp(dt) {
            Err(e) => omitted(format!("is out of range: {e}")),
            Ok(instant) => Stamp {
                date: zone.map_or(date, |z| z.to_datetime(instant).date()),
                time: rfc3339(dt, offset).map_or_else(Time::Omitted, Time::Kept),
            },
        },
        None => match zone {
            None => omitted("has no UTC offset and the importer sets no `time_zone`".to_string()),
            Some(z) => omitted_or_kept(
                date,
                z.to_ambiguous_timestamp(dt)
                    .unambiguous()
                    .map_err(|e| format!("is not one instant in {}: {e}", zone_name(z)))
                    .and_then(|ts| rfc3339(dt, z.to_offset(ts))),
            ),
        },
    })
}

fn omitted_or_kept(date: Date, time: std::result::Result<String, String>) -> Stamp {
    Stamp {
        date,
        time: time.map_or_else(Time::Omitted, Time::Kept),
    }
}

/// A strict RFC 3339 date-time with an offset, kept exactly as written.
///
/// Read with [`rustledger_core::parse_rfc3339_instant`], the one reading of
/// the `time` convention (stricter than `jiff` alone). The source text is
/// what is kept, so a leap second keeps its `:60` while its instant, and so
/// the date in `zone`, is that of `:59`.
fn rfc3339_stamp(text: &str, zone: Option<&TimeZone>) -> Result<Stamp> {
    let instant = rustledger_core::parse_rfc3339_instant(text)?;
    // Accepted, so the first ten bytes are an ASCII date.
    let written: Date = text[..10].parse()?;
    Ok(Stamp {
        date: zone.map_or(written, |z| z.to_datetime(instant).date()),
        time: Time::Kept(text.to_string()),
    })
}

/// `dt` with `offset`, as RFC 3339: only what RFC 3339 can write, and
/// never rounded.
fn rfc3339(dt: DateTime, offset: Offset) -> std::result::Result<String, String> {
    let seconds = offset.seconds();
    if seconds % 60 != 0 {
        return Err("has a UTC offset with seconds, which RFC 3339 cannot write".to_string());
    }
    let minutes = seconds.abs() / 60;
    if minutes >= 24 * 60 {
        return Err("has a UTC offset past 23:59, which RFC 3339 cannot write".to_string());
    }
    if !(0..=9999).contains(&dt.year()) {
        return Err("has a year RFC 3339 cannot write".to_string());
    }
    let sign = if seconds < 0 { '-' } else { '+' };
    Ok(format!("{dt}{sign}{:02}:{:02}", minutes / 60, minutes % 60))
}

fn zone_name(zone: &TimeZone) -> &str {
    zone.iana_name().unwrap_or("the configured time zone")
}

/// The 1-based physical line the record at `position` starts on.
///
/// The csv reader positions a record where it started reading it, which is
/// before any empty lines it passed over on the way, so a record after a
/// blank line would be placed on the blank line. The line terminators
/// between that position and the record's first byte are counted on top.
fn record_line(content: &str, position: &csv::Position) -> u64 {
    let start = usize::try_from(position.byte()).unwrap_or(usize::MAX);
    let mut extra = 0;
    let mut rest = content.get(start..).unwrap_or_default().as_bytes();
    while let [b'\r', b'\n', tail @ ..] | [b'\n' | b'\r', tail @ ..] = rest {
        extra += 1;
        rest = tail;
    }
    position.line() + extra
}

/// The locator of data row `row` that starts on `line`.
fn row_source(row: usize, line: Option<u64>) -> SourceRef {
    SourceRef::row(
        u32::try_from(row).unwrap_or(u32::MAX),
        line.map(|l| u32::try_from(l).unwrap_or(u32::MAX)),
    )
}

#[cfg(test)]
mod tests {
    use format_num_pattern::Locale;

    use super::*;
    use crate::config::{AmountFormat, ImporterType};
    use std::str::FromStr;

    /// `header` reads the header row with the config's delimiter, and is
    /// `None` for a headerless config.
    #[test]
    fn header_reads_the_row_extraction_reads() {
        let semicolons = CsvConfig {
            delimiter: ';',
            ..CsvConfig::default()
        };
        assert_eq!(
            CsvImporter::header("Date;Amount (EUR)\n2024-01-01;1\n", &semicolons).unwrap(),
            Some(vec!["Date".to_string(), "Amount (EUR)".to_string()])
        );
        let headerless = CsvConfig {
            has_header: false,
            ..CsvConfig::default()
        };
        assert_eq!(
            CsvImporter::header("2024-01-01,1\n", &headerless).unwrap(),
            None
        );
    }

    #[test]
    fn test_parse_money_string() {
        let amount_format = AmountFormat::default();

        assert_eq!(amount_format.parse("100.00").unwrap(), Decimal::from(100));
        assert_eq!(amount_format.parse("$100.00").unwrap(), Decimal::from(100));
        assert_eq!(
            amount_format.parse("1,234.56").unwrap(),
            Decimal::from_str("1234.56").unwrap()
        );
        assert_eq!(amount_format.parse("-50.00").unwrap(), Decimal::from(-50));
        assert_eq!(amount_format.parse("(50.00)").unwrap(), Decimal::from(-50));
        assert!(amount_format.parse("").is_err());
        assert!(amount_format.parse("N/A").is_err());
    }

    #[test]
    fn test_parse_custom_format() {
        // Through `compile_amount_format`, as the importer builds it (the
        // default locale is POSIX).
        let amount_format = CsvConfig {
            amount_format: Some("0,0,0,0.0".to_string()),
            ..CsvConfig::default()
        }
        .compile_amount_format()
        .unwrap();

        assert_eq!(
            amount_format.parse("1,2,3,4.0").unwrap(),
            Decimal::from(1234)
        );

        // The pattern must cover the whole cell: format_num_pattern 0.9
        // read a cell shorter than the pattern as its prefix (`1,2,3` -> 123).
        assert!(amount_format.parse("1,2,3,4").is_err());
        assert!(amount_format.parse("1,2,3").is_err());
        assert!(amount_format.parse("1,2,3.0").is_err(),);
    }

    #[test]
    fn test_csv_import_basic() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .date_format("%m/%d/%Y")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
01/15/2024,Coffee Shop,-4.50
01/16/2024,Salary Deposit,2500.00
01/17/2024,Grocery Store,-85.23
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 3);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    }

    #[test]
    fn test_extract_duplicate_header_by_name_is_an_error() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("EUR")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .date_format("%Y-%m-%d")
            .build()
            .unwrap();
        let csv = "Date,Description,Amount,Currency,Amount,Balance\n2024-01-02,Coffee,-3.50,EUR,0.00,96.50\n";
        let err = CsvImporter.extract_string(csv, &config).unwrap_err();
        assert_eq!(
            err.to_string(),
            "amount_column \"Amount\" matches more than one column of the CSV header \
             (0-based positions 2, 4); give the 0-based index of the one you mean \
             instead, e.g. amount_column = 2"
        );
    }

    #[test]
    fn test_extract_duplicate_header_by_index_is_allowed() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("EUR")
            .date_column("Date")
            .narration_column("Description")
            .amount_column_index(2)
            .date_format("%Y-%m-%d")
            .build()
            .unwrap();
        let csv = "Date,Description,Amount,Currency,Amount,Balance\n2024-01-02,Coffee,-3.50,EUR,0.00,96.50\n";
        let result = CsvImporter.extract_string(csv, &config).unwrap();
        assert_eq!(result.directives.len(), 1);
        let Directive::Transaction(txn) = &result.directives[0] else {
            panic!("expected a transaction");
        };
        let amount = txn.postings[0].amount().unwrap();
        assert_eq!(amount.number.to_string(), "-3.50");
    }

    #[test]
    fn test_extract_unreferenced_duplicate_headers_are_allowed() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("EUR")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .date_format("%Y-%m-%d")
            .build()
            .unwrap();
        let csv = "Date,Description,Amount,Note,Note\n2024-01-02,Coffee,-3.50,first,second\n";
        let result = CsvImporter.extract_string(csv, &config).unwrap();
        assert_eq!(result.directives.len(), 1);
    }

    #[test]
    fn test_csv_import_preserves_secondary_date() {
        // A statement with both a booking date and a value date: the booking
        // date is the directive date, the value date is preserved as metadata
        // instead of being silently dropped (#1623).
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("USD")
            .date_column("Booking Date")
            .narration_column("Description")
            .amount_column("Amount")
            .date_format("%Y-%m-%d")
            .secondary_date("Value Date", "%Y-%m-%d", "value_date")
            .build()
            .unwrap();

        let csv_content = r"Booking Date,Description,Value Date,Amount
2024-01-15,Coffee Shop,2024-01-17,-4.50
";
        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);
        let Directive::Transaction(txn) = &result.directives[0] else {
            panic!("expected a transaction");
        };
        assert_eq!(txn.date.to_string(), "2024-01-15");
        match txn.meta.get("value_date") {
            Some(rustledger_core::MetaValue::Date(d)) => assert_eq!(d.to_string(), "2024-01-17"),
            other => panic!("expected value_date metadata, got {other:?}"),
        }
    }

    /// #2464: there is no built-in currency. A config naming none, with no
    /// currency column, is refused; a blank currency cell with no default is
    /// a row error. Neither becomes USD.
    #[test]
    fn test_csv_import_without_a_currency_is_refused() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();
        let csv = "Date,Description,Amount\n2024-01-15,Coffee,-4.50\n";
        let err = CsvImporter.extract_string(csv, &config).unwrap_err();
        assert!(err.to_string().contains("no currency configured"), "{err}");

        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .currency_column("Ccy")
            .build()
            .unwrap();
        let csv =
            "Date,Description,Amount,Ccy\n2024-01-15,Coffee,-4.50,EUR\n2024-01-16,Tea,-2.00,\n";
        let result = CsvImporter.extract_string(csv, &config).unwrap();
        assert_eq!(result.directives.len(), 1);
        assert!(
            result.diagnostics[0].message.contains("no currency"),
            "{:?}",
            result.diagnostics
        );
    }

    #[test]
    fn test_csv_import_transaction_id_becomes_a_link() {
        // #2387: the id column becomes a `^csv-` link, sanitized to the link
        // charset; a blank cell adds none.
        let config = ImporterConfig::csv()
            .account("Assets:Monzo")
            .currency("GBP")
            .transaction_id_column("Transaction ID")
            .build()
            .unwrap();
        let csv_content = "Transaction ID,Date,Description,Amount\n\
                           tx_00A1,2024-01-15,Coffee,-4.50\n\
                           a b:c,2024-01-15,Tea,-2.00\n\
                           ,2024-01-16,Cake,-3.00\n";
        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        let links: Vec<Vec<String>> = result
            .directives
            .iter()
            .map(|d| match d {
                Directive::Transaction(t) => {
                    t.links().iter().map(|l| l.as_str().to_string()).collect()
                }
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            links,
            vec![
                vec!["csv-tx_00A1".to_string()],
                vec!["csv-a-b-c".to_string()],
                vec![]
            ]
        );

        // A configured column the file does not have is a config error, not
        // a silent "no ids" (see the up-front check's own test).
        let csv_content = "Date,Description,Amount\n2024-01-15,Coffee,-4.50\n";
        assert!(CsvImporter.extract_string(csv_content, &config).is_err());
    }

    /// A CSV saved on Windows (CRLF line ends, a stray trailing space) still
    /// yields clean id links: no `\r` and no separator leaks into the link.
    #[test]
    fn test_csv_import_transaction_id_survives_crlf() {
        let config = ImporterConfig::csv()
            .account("Assets:Monzo")
            .currency("GBP")
            .transaction_id_column("Id")
            .build()
            .unwrap();
        let csv_content = "Id,Date,Description,Amount\r\ntx_1,2024-01-15,Coffee,-4.50\r\ntx_2 ,2024-01-15,Tea,-2.00\r\n";
        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        let links: Vec<String> = result
            .directives
            .iter()
            .filter_map(|d| match d {
                Directive::Transaction(t) => t.links().first().map(|l| l.as_str().to_string()),
                _ => None,
            })
            .collect();
        assert_eq!(links, ["csv-tx_1", "csv-tx_2"]);
    }

    /// A `transaction_id_column` the header lacks fails once, naming the
    /// column and the file's columns, instead of one warning per row.
    #[test]
    fn test_csv_import_missing_transaction_id_column_fails_up_front() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("EUR")
            .transaction_id_column("Id")
            .build()
            .unwrap();
        let csv = "Date,Description,Amount\n2024-01-15,Coffee,-4.50\n2024-01-16,Tea,-2.00\n";
        let err = CsvImporter
            .extract_string(csv, &config)
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("transaction_id_column \"Id\" is not a column of this file (its columns: Date, Description, Amount)"),
            "{err}"
        );
    }

    /// An index is checked against the header's width, blank and repeated
    /// names included, not against its distinct names (regression from
    /// #3477: `Date,,,Amount` had "3 columns" and refused index 3).
    #[test]
    fn test_extract_index_checked_against_header_width() {
        let extract = |csv: &str, amount: usize| {
            let config = ImporterConfig::csv()
                .account("Assets:Bank")
                .currency("USD")
                .date_column("Date")
                .amount_column_index(amount)
                .date_format("%Y-%m-%d")
                .build()
                .unwrap();
            CsvImporter.extract_string(csv, &config)
        };
        let amount_of = |result: ImportResult| {
            let Directive::Transaction(txn) = &result.directives[0] else {
                panic!("expected a transaction");
            };
            txn.postings[0].amount().unwrap().number
        };
        let minus_five = Decimal::from(-5);
        // Blank headers.
        let r = extract("Date,,,Amount\n2024-01-01,a,b,-5.00\n", 3).unwrap();
        assert_eq!(amount_of(r), minus_five);
        // Duplicate headers.
        let r = extract("Date,X,X,Amount\n2024-01-01,a,b,-5.00\n", 3).unwrap();
        assert_eq!(amount_of(r), minus_five);
        // The last of a duplicated name, the index the duplicate-name error
        // offers for it, and the first.
        let csv = "Date,Amount,Amount\n2024-01-01,1.00,-5.00\n";
        assert_eq!(amount_of(extract(csv, 2).unwrap()), minus_five);
        assert_eq!(amount_of(extract(csv, 1).unwrap()), Decimal::from(1));
        // Past the real width is still refused, with the real width.
        let e = extract("Date,,,Amount\n2024-01-01,a,b,-5.00\n", 4)
            .unwrap_err()
            .to_string();
        assert!(
            e.contains("amount_column 4 is past the last column of this file (it has 4 columns"),
            "{e}"
        );
    }

    /// `transaction_id_column` is checked against the header as written: an
    /// index into repeated names is in range, and the "same column as"
    /// message names the header at that index, not a shifted one.
    #[test]
    fn test_transaction_id_column_with_duplicate_headers() {
        let run = |id: usize| {
            let mut config = ImporterConfig::csv()
                .account("Assets:Bank")
                .currency("USD")
                .date_column("Date")
                .amount_column_index(3)
                .date_format("%Y-%m-%d")
                .build()
                .unwrap();
            let ImporterType::Csv(c) = &mut config.importer_type;
            c.transaction_id_column = Some(ColumnSpec::Index(id));
            CsvImporter.extract_string("X,X,Date,Amount\nt1,t2,2024-01-01,-5.00\n", &config)
        };
        for id in [0, 1] {
            let r = run(id).unwrap();
            assert_eq!(r.directives.len(), 1, "{:?}", r.diagnostics);
        }
        let e = run(2).unwrap_err().to_string();
        assert!(
            e.contains("the same column as `date_column` (\"Date\")"),
            "{e}"
        );
        let e = run(3).unwrap_err().to_string();
        assert!(
            e.contains("the same column as `amount_column` (\"Amount\")"),
            "{e}"
        );
        let e = run(4).unwrap_err().to_string();
        assert!(
            e.contains(
                "transaction_id_column 4 is past the last column of this file (it has 4 columns"
            ),
            "{e}"
        );
    }

    /// Misconfigured id columns fail once with a message naming the key: a
    /// near-miss name gets a hint, an index past the end is caught, and a
    /// column already read for something else is refused.
    #[test]
    fn test_csv_import_misconfigured_transaction_id_column() {
        let csv = "Id,Date,Description,Amount\nt1,2024-01-15,Coffee,-4.50\n";
        let err = |col: ColumnSpec| {
            let mut config = ImporterConfig::csv()
                .account("Assets:Bank")
                .currency("EUR")
                .build()
                .unwrap();
            let ImporterType::Csv(c) = &mut config.importer_type;
            c.transaction_id_column = Some(col);
            CsvImporter
                .extract_string(csv, &config)
                .unwrap_err()
                .to_string()
        };
        let e = err(ColumnSpec::Name(" id".into()));
        assert!(e.ends_with("; did you mean \"Id\"?"), "{e}");
        let e = err(ColumnSpec::Index(9));
        assert!(
            e.contains(
                "transaction_id_column 9 is past the last column of this file (it has 4 columns"
            ),
            "{e}"
        );
        let e = err(ColumnSpec::Name("Amount".into()));
        assert!(
            e.contains(
                "transaction_id_column names the same column as `amount_column` (\"Amount\")"
            ),
            "{e}"
        );
        let e = err(ColumnSpec::Index(1));
        assert!(
            e.contains("the same column as `date_column` (\"Date\")"),
            "{e}"
        );
    }

    /// Ids that repeat within one statement are reported: a column that is
    /// not unique per transaction would make id dedup match the wrong rows.
    #[test]
    fn test_csv_import_warns_on_repeated_transaction_ids() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("EUR")
            .transaction_id_column("Kind")
            .build()
            .unwrap();
        let csv = "Kind,Date,Description,Amount\nfood,2024-01-15,Coffee,-4.50\nrent,2024-01-15,Rent,-900\n\
                   food,2024-01-16,Tea,-2.00\nrent,2024-02-15,Rent,-900\nx1,2024-02-16,Cake,-3\n";
        let result = CsvImporter.extract_string(csv, &config).unwrap();
        assert_eq!(result.directives.len(), 5);
        // One diagnostic per row whose id is on another row too, each at
        // its row and directive and naming the other rows, in row order:
        // every such row, not the first few.
        let repeats: Vec<(Option<SourceRef>, Option<usize>)> = result
            .diagnostics
            .iter()
            .map(|d| {
                assert_eq!(d.code, ImportCode::RepeatedTransactionId, "{d:?}");
                (d.source.clone(), d.directive)
            })
            .collect();
        assert_eq!(
            repeats,
            [
                (Some(SourceRef::row(1, Some(2))), Some(0)),
                (Some(SourceRef::row(2, Some(3))), Some(1)),
                (Some(SourceRef::row(3, Some(4))), Some(2)),
                (Some(SourceRef::row(4, Some(5))), Some(3)),
            ]
        );
        assert!(
            result.diagnostics[0]
                .message
                .starts_with("Row 1: transaction id ^csv-food is also on row(s) 3;"),
            "{:?}",
            result.diagnostics
        );
        assert!(
            result.diagnostics[0]
                .message
                .contains("`transaction_id_column` should name a column that is unique"),
            "{:?}",
            result.diagnostics
        );

        // Unique ids, and blank cells, warn about nothing.
        let csv = "Kind,Date,Description,Amount\na,2024-01-15,Coffee,-4.50\n,2024-01-16,Tea,-2.00\n,2024-01-17,Cake,-3\n";
        let diagnostics = CsvImporter
            .extract_string(csv, &config)
            .unwrap()
            .diagnostics;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }

    #[test]
    fn test_csv_import_debit_credit_columns() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank:Checking")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .debit_column("Debit")
            .credit_column("Credit")
            .date_format("%Y-%m-%d")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Debit,Credit
2024-01-15,Coffee Shop,4.50,
2024-01-16,Salary Deposit,,2500.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);

        // First transaction should be a debit (negative)
        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from_str("-4.50").unwrap());
        }

        // Second transaction should be a credit (positive)
        if let Directive::Transaction(txn) = &result.directives[1] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from_str("2500.00").unwrap());
        }
    }

    #[test]
    fn test_csv_import_malformed_debit_or_credit_warns() {
        // Per Copilot review on PR #982: a non-blank debit/credit cell that
        // fails to parse should surface as a warning, not silently become a
        // 0.00 (or half-valued) transaction. Blank cells remain normal.
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .debit_column("Debit")
            .credit_column("Credit")
            .build()
            .unwrap();

        // Both sides non-blank: debit malformed, credit valid. The credit-only
        // path would silently import +100 and drop the typo'd debit; we want
        // the row rejected with a warning instead.
        let csv = "Date,Description,Debit,Credit\n2024-01-15,Bad debit,abc,100.00\n";
        let result = CsvImporter.extract_string(csv, &config).unwrap();
        assert!(
            result.directives.is_empty(),
            "malformed debit must not produce a transaction"
        );
        assert_eq!(result.diagnostics.len(), 1);
        assert!(
            result.diagnostics[0].message.contains("parse"),
            "warning should mention parse failure: {}",
            result.diagnostics[0].message
        );

        // Both blank: no warning, only the note that the row is skipped as
        // zero (by default).
        let csv_blank = "Date,Description,Debit,Credit\n2024-01-15,Empty,,\n";
        let result = CsvImporter.extract_string(csv_blank, &config).unwrap();
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
        let codes: Vec<ImportCode> = result.diagnostics.iter().map(|d| d.code).collect();
        assert_eq!(codes, [ImportCode::ZeroAmount], "blank cells must not warn");
    }

    #[test]
    fn test_csv_import_missing_debit_or_credit_header_is_a_config_error() {
        // A configured debit/credit column absent from the header fails the
        // file once, naming the setting, whichever side is missing, even when
        // the other side holds a value or zeros are kept.
        for (header, row, expected) in [
            (
                "Date,Description,Credit",
                "2024-01-15,Missing debit,100.00",
                r#"debit_column "Debit" is not a column of this file (its columns: Date, Description, Credit)"#,
            ),
            (
                "Date,Description,Debit",
                "2024-01-15,Missing credit,100.00",
                r#"credit_column "Credit" is not a column of this file (its columns: Date, Description, Debit)"#,
            ),
            (
                "Date,Description,Credit",
                "2024-01-15,Missing debit,",
                r#"debit_column "Debit" is not a column of this file (its columns: Date, Description, Credit)"#,
            ),
        ] {
            for skip_zero in [true, false] {
                let config = ImporterConfig::csv()
                    .account("Assets:Bank")
                    .currency("USD")
                    .date_column("Date")
                    .narration_column("Description")
                    .debit_column("Debit")
                    .credit_column("Credit")
                    .skip_zero_amounts(skip_zero)
                    .build()
                    .unwrap();
                let csv = format!("{header}\n{row}\n");
                let err = CsvImporter.extract_string(&csv, &config).unwrap_err();
                assert_eq!(err.to_string(), expected, "{csv}");
            }
        }
    }

    #[test]
    fn test_csv_import_missing_required_column_suggests_a_close_header() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("amount")
            .build()
            .unwrap();
        let err = CsvImporter
            .extract_string(
                "Date,Description,Amount\n2024-01-15,Coffee,-4.50\n",
                &config,
            )
            .unwrap_err();
        assert_eq!(
            err.to_string(),
            r#"amount_column "amount" is not a column of this file (its columns: Date, Description, Amount); did you mean "Amount"?"#
        );
    }

    #[test]
    fn test_csv_import_missing_optional_text_column_still_reads_blank() {
        // Narration and payee are optional text: a missing one reads as blank,
        // as before, rather than failing the file.
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Memo")
            .payee_column("Payee")
            .amount_column("Amount")
            .build()
            .unwrap();
        let result = CsvImporter
            .extract_string("Date,Amount\n2024-01-15,-4.50\n", &config)
            .unwrap();
        assert_eq!(result.directives.len(), 1);
    }

    #[test]
    fn test_csv_import_blank_debit_or_credit_cell_with_both_headers_still_works() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .debit_column("Debit")
            .credit_column("Credit")
            .build()
            .unwrap();
        let csv = "Date,Description,Debit,Credit\n2024-01-15,Out,5.00,\n2024-01-16,In,,7.00\n";
        let result = CsvImporter.extract_string(csv, &config).unwrap();
        assert_eq!(result.directives.len(), 2);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    }

    #[test]
    fn test_csv_import_skip_rows() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .skip_rows(2)
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
Some header info
More info
2024-01-15,Coffee,-5.00
2024-01-16,Lunch,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);
    }

    #[test]
    fn test_csv_import_invert_sign() {
        let config = ImporterConfig::csv()
            .account("Liabilities:CreditCard")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .invert_sign(true)
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Purchase,50.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from_str("-50.00").unwrap());
        }
    }

    #[test]
    fn test_csv_import_semicolon_delimiter() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("EUR")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .delimiter(';')
            .build()
            .unwrap();

        let csv_content = r"Date;Description;Amount
2024-01-15;Coffee;-5.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);
    }

    #[test]
    fn test_csv_import_column_by_index() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column_index(0)
            .narration_column_index(1)
            .amount_column_index(2)
            .has_header(false)
            .build()
            .unwrap();

        let csv_content = r"2024-01-15,Coffee,-5.00
2024-01-16,Lunch,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);
    }

    #[test]
    fn test_csv_import_with_payee() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .payee_column("Payee")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Payee,Description,Amount
2024-01-15,Coffee Shop,Morning coffee,-5.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.payee.as_deref(), Some("Coffee Shop"));
            assert_eq!(txn.narration.as_str(), "Morning coffee");
        }
    }

    #[test]
    fn test_csv_import_empty_csv() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
    }

    #[test]
    fn test_csv_import_with_currency_symbol() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Purchase,$100.00
2024-01-16,Refund,-$25.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from(100));
        }
    }

    #[test]
    fn test_csv_import_per_row_currency_column() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .currency_column("Currency")
            .build()
            .unwrap();

        // Row 3 has a blank currency cell → falls back to the config default.
        let csv_content = "Date,Description,Amount,Currency\n\
2024-01-02,Coffee,-5.00,EUR\n\
2024-01-05,Salary,2000.00,USD\n\
2024-01-08,NoCcy,1.00,\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 3);
        let ccy = |i: usize| match &result.directives[i] {
            Directive::Transaction(txn) => txn.postings[0].amount().unwrap().currency.clone(),
            _ => panic!("expected transaction"),
        };
        assert_eq!(ccy(0), "EUR");
        assert_eq!(ccy(1), "USD");
        assert_eq!(ccy(2), "USD", "blank currency cell falls back to default");
    }

    /// #2516: a `currency_column` cell that is not a commodity is a row
    /// error naming the row, the column and the value, not a posting that
    /// fails to re-parse later. The other rows still import.
    #[test]
    fn a_currency_cell_that_is_not_a_commodity_is_a_row_error() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .currency_column("Currency")
            .build()
            .unwrap();
        let csv_content = "Date,Description,Amount,Currency\n\
2024-01-02,Coffee,-5.00,EUR\n\
2024-01-03,Euro sign,-1.00,€\n\
2024-01-04,Dollar sign,-2.00,US$\n\
2024-01-05,Digit first,-3.00,1USD\n\
2024-01-06,Full width,-4.00,\u{ff55}\u{ff53}\u{ff44}\n\
2024-01-07,Inner space,-5.00,U SD\n";
        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1, "{:?}", result.diagnostics);
        assert_eq!(result.diagnostics.len(), 5, "{:?}", result.diagnostics);
        assert!(
            result.diagnostics[0].message.starts_with(
                "Row 2: currency_column \"Currency\" is \"€\", which is not a valid commodity \
                 (commodities are upper-case, like `USD` or `EUR`)"
            ),
            "{:?}",
            result.diagnostics
        );
        assert!(
            result.diagnostics[1].message.starts_with("Row 3: "),
            "{:?}",
            result.diagnostics
        );
        assert!(
            result.diagnostics[1].message.contains("\"US$\""),
            "{:?}",
            result.diagnostics
        );
        assert!(
            result.diagnostics[2].message.contains("\"1USD\""),
            "{:?}",
            result.diagnostics
        );

        // By index, the column is named by its number.
        let by_index = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .currency_column_index(3)
            .build()
            .unwrap();
        let result = CsvImporter
            .extract_string(
                "Date,Description,Amount,Currency\n2024-01-03,X,-1.00,€\n",
                &by_index,
            )
            .unwrap();
        assert!(
            result.diagnostics[0]
                .message
                .starts_with("Row 1: currency_column 3 is \"€\""),
            "{:?}",
            result.diagnostics
        );
    }

    /// #2516: a lower- or mixed-case code is the same ISO code, so it is
    /// upper-cased rather than refused (the bank's file cannot be fixed).
    #[test]
    fn a_lowercase_currency_cell_is_uppercased() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .currency_column("Currency")
            .build()
            .unwrap();
        let csv_content = "Date,Description,Amount,Currency\n\
2024-01-02,Coffee,-5.00,usd\n\
2024-01-03,Tea,-1.00, Eur \n\
2024-01-04,Juice,-2.00,usd \n";
        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        let ccy: Vec<String> = result
            .directives
            .iter()
            .map(|d| match d {
                Directive::Transaction(txn) => {
                    txn.postings[0].amount().unwrap().currency.to_string()
                }
                _ => panic!("expected transaction"),
            })
            .collect();
        assert_eq!(ccy, ["USD", "EUR", "USD"]);
    }

    #[test]
    fn test_csv_import_missing_currency_column_warns_not_silent() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .currency_column("Nonexistent")
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount,Currency\n2024-01-02,Coffee,-5.00,EUR\n";
        // A misconfigured currency column must NOT silently fall back to the
        // default currency: the file fails once, naming the setting.
        let err = CsvImporter
            .extract_string(csv_content, &config)
            .unwrap_err();
        assert_eq!(
            err.to_string(),
            r#"currency_column "Nonexistent" is not a column of this file (its columns: Date, Description, Amount, Currency)"#
        );
    }

    #[test]
    fn test_csv_import_with_special_locale() {
        // da_DK locale uses '.' for thousands separation and ',' for decimals.
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .amount_locale(Locale::da_DK)
            .delimiter(';')
            .build()
            .unwrap();

        let csv_content = r"Date;Description;Amount
2024-01-15;Purchase;1.000,00
2024-01-16;Refund;-25.000.000,00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from(1000));
        }

        if let Directive::Transaction(txn) = &result.directives[1] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from(-25_000_000));
        }
    }

    #[test]
    fn test_csv_import_parentheses_negative() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Withdrawal,(50.00)
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from(-50));
        }
    }

    #[test]
    fn test_csv_import_comma_thousands() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r#"Date,Description,Amount
2024-01-15,Large deposit,"1,234.56"
"#;

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from_str("1234.56").unwrap());
        }
    }

    #[test]
    fn test_csv_importer_new() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .build()
            .unwrap();
        let importer = CsvImporter;
        // Verify construction succeeds by using the importer
        let empty_result = importer.extract_string("Date,Amount\n", &config);
        assert!(empty_result.is_ok());
    }

    #[test]
    fn test_parse_money_string_edge_cases() {
        let amount_format = AmountFormat::default();
        // Whitespace
        assert_eq!(
            amount_format.parse("  100.00  ").unwrap(),
            Decimal::from(100)
        );
        // Empty after strip
        assert!(amount_format.parse("   ").is_err());
        // Just currency symbol
        assert!(amount_format.parse("$").is_err());
        // Negative with currency
        assert_eq!(
            amount_format.parse("-$100.00").unwrap(),
            Decimal::from(-100)
        );
    }

    #[test]
    fn test_csv_import_invalid_date_generates_warning() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
not-a-date,Coffee,-5.00
2024-01-15,Valid,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        // Only the valid row should be imported
        assert_eq!(result.directives.len(), 1);
        // Should have a warning about the invalid date
        assert_eq!(result.diagnostics.len(), 1);
        assert!(
            result.diagnostics[0]
                .message
                .contains("failed to parse date")
        );
    }

    #[test]
    fn test_csv_import_empty_date_skips_row() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
,Empty date row,-5.00
2024-01-15,Valid,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        // The empty-date row is skipped, and says so (#3398): it is also
        // where a wrong `date_column` hides.
        assert_eq!(result.directives.len(), 1);
        assert_eq!(result.diagnostics.len(), 1, "{:?}", result.diagnostics);
        assert_eq!(result.diagnostics[0].code, ImportCode::BlankDate);
        assert_eq!(
            result.diagnostics[0].source,
            Some(SourceRef::row(1, Some(2)))
        );
        assert_eq!(result.sources, [Some(SourceRef::row(2, Some(3)))]);
    }

    #[test]
    fn test_csv_import_zero_amount_skips_row() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Zero amount,0.00
2024-01-16,Valid,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        // Zero amount row should be skipped, with a note at its row.
        assert_eq!(result.directives.len(), 1);
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.narration.as_str(), "Valid");
        }
        assert_eq!(result.diagnostics.len(), 1, "{:?}", result.diagnostics);
        assert_eq!(result.diagnostics[0].code, ImportCode::ZeroAmount);
        assert_eq!(
            result.diagnostics[0].source,
            Some(SourceRef::row(1, Some(2)))
        );
    }

    #[test]
    fn test_csv_import_zero_amount_preserved_when_opted_in() {
        // Issue #972 follow-up: skip_zero_amounts(false) keeps the row.
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .skip_zero_amounts(false)
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Zero balance marker,0.00
2024-01-16,Normal,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2, "both rows should be kept");
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.narration.as_str(), "Zero balance marker");
        }
    }

    #[test]
    fn test_csv_import_income_contra_account() {
        // Negative amount = money out = expense, positive = money in = income
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Salary,2500.00
2024-01-16,Coffee,-5.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);

        // Positive amount (money in) -> Income:Unknown contra
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Income:Unknown");
        }

        // Negative amount (money out) -> Expenses:Unknown contra
        if let Directive::Transaction(txn) = &result.directives[1] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Unknown");
        }
    }

    #[test]
    fn test_csv_import_empty_payee_filtered() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .payee_column("Payee")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Payee,Description,Amount
2024-01-15,,Empty payee,-5.00
2024-01-16,  ,Whitespace payee,-10.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 2);

        // Empty payee should be None
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert!(txn.payee.is_none());
        }

        // Whitespace-only payee should also be None after trim
        if let Directive::Transaction(txn) = &result.directives[1] {
            assert!(txn.payee.is_none());
        }
    }

    #[test]
    fn test_csv_import_missing_column_error() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("NonExistentColumn")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Coffee,-5.00
";

        // A date column the header lacks fails the file once, naming the setting.
        let err = CsvImporter
            .extract_string(csv_content, &config)
            .unwrap_err();
        assert_eq!(
            err.to_string(),
            r#"date_column "NonExistentColumn" is not a column of this file (its columns: Date, Description, Amount)"#
        );
    }

    #[test]
    fn test_csv_import_column_index_out_of_bounds() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column_index(0)
            .narration_column_index(1)
            .amount_column_index(99) // Out of bounds
            .has_header(false)
            .build()
            .unwrap();

        let csv_content = r"2024-01-15,Coffee,-5.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        // Row should fail with a warning
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
        assert_eq!(result.diagnostics.len(), 1);
        assert!(
            result.diagnostics[0].message.contains(
                "amount_column 99 is past the last cell of this row (it has 3 cells, numbered from 0)"
            ),
            "{:?}",
            result.diagnostics
        );
    }

    /// #3626: a headerless date or currency column index past the row's
    /// end names the setting, the index and the row's width, as the amount
    /// columns do (#3589).
    #[test]
    fn test_csv_import_date_and_currency_index_past_row_end() {
        let build = |date: usize, currency: Option<usize>| {
            let builder = ImporterConfig::csv()
                .account("Assets:Bank")
                .currency("USD")
                .date_column_index(date)
                .narration_column_index(1)
                .amount_column_index(2)
                .has_header(false);
            match currency {
                Some(c) => builder.currency_column_index(c),
                None => builder,
            }
            .build()
            .unwrap()
        };
        let csv_content = "2024-01-15,Coffee,-5.00\n";
        for (config, want) in [
            (
                build(9, None),
                "Row 1: date_column 9 is past the last cell of this row (it has 3 cells, numbered from 0)",
            ),
            (
                build(0, Some(5)),
                "Row 1: currency_column 5 is past the last cell of this row (it has 3 cells, numbered from 0)",
            ),
        ] {
            let result = CsvImporter.extract_string(csv_content, &config).unwrap();
            assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
            let [diag] = &result.diagnostics[..] else {
                panic!("{:?}", result.diagnostics);
            };
            assert_eq!(diag.code, ImportCode::ColumnUnreadable);
            assert_eq!(diag.message, want);
        }
    }

    #[test]
    fn test_csv_import_no_amount_column_error() {
        // Build manually to avoid default amount_column
        let csv_config = CsvConfig {
            date_column: ColumnSpec::Name("Date".to_string()),
            date_format: "%Y-%m-%d".to_string(),
            narration_column: Some(ColumnSpec::Name("Description".to_string())),
            payee_column: None,
            amount_column: None,
            currency_column: None,
            amount_format: None,
            amount_locale: None,
            debit_column: None,
            credit_column: None,
            has_header: true,
            delimiter: ',',
            skip_rows: 0,
            invert_sign: false,
            default_expense: None,
            default_income: None,
            mappings: Vec::new(),
            mapping_rules: Vec::new(),
            regex_mappings: Vec::new(),
            use_merchant_dict: false,
            skip_zero_amounts: true,
            secondary_date: None,
            transaction_id_column: None,
            time_zone: None,
            time_key: None,
        };

        let importer = CsvImporter;
        let config = ImporterConfig {
            account: "Assets:Bank".to_string(),
            currency: Some("USD".to_string()),
            importer_type: ImporterType::Csv(csv_config),
        };

        let csv_content = r"Date,Description
2024-01-15,Coffee
";

        let result = importer.extract_string(csv_content, &config).unwrap();
        // Should have warning about no amount column
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
        assert_eq!(result.diagnostics.len(), 1);
        assert!(result.diagnostics[0].message.contains("No amount column"));
    }

    #[test]
    fn test_csv_import_debit_only_column() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .debit_column("Debit")
            // No credit column
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Debit
2024-01-15,Withdrawal,100.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            // Debit should be negative
            assert_eq!(amount.number, Decimal::from_str("-100.00").unwrap());
        }
    }

    #[test]
    fn test_csv_import_credit_only_column() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .credit_column("Credit")
            // No debit column
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Credit
2024-01-15,Deposit,100.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            // Credit should be positive
            assert_eq!(amount.number, Decimal::from_str("100.00").unwrap());
        }
    }

    #[test]
    fn test_csv_import_empty_debit_credit() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .debit_column("Debit")
            .credit_column("Credit")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Debit,Credit
2024-01-15,Empty both,,
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        // Zero amount should be skipped
        assert_eq!(result.directives, [] as [rustledger_core::Directive; 0]);
    }

    #[test]
    fn test_csv_import_with_positive_amount_sign() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv_content = r"Date,Description,Amount
2024-01-15,Deposit,+100.00
";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            let amount = txn.postings[0].amount().unwrap();
            assert_eq!(amount.number, Decimal::from(100));
        }
    }

    #[test]
    fn test_csv_import_with_mappings() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .mappings(vec![
                ("WHOLE FOODS".to_string(), "Expenses:Groceries".to_string()),
                ("NETFLIX".to_string(), "Expenses:Entertainment".to_string()),
            ])
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n\
            2024-01-15,WHOLE FOODS MARKET #123,-50.00\n\
            2024-01-16,NETFLIX SUBSCRIPTION,-15.99\n\
            2024-01-17,RANDOM STORE,-25.00\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 3);

        // First transaction should map to Expenses:Groceries
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Groceries");
        } else {
            panic!("Expected transaction");
        }

        // Second should map to Expenses:Entertainment
        if let Directive::Transaction(txn) = &result.directives[1] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Entertainment");
        } else {
            panic!("Expected transaction");
        }

        // Third should fall back to Expenses:Unknown (negative = money out = expense)
        if let Directive::Transaction(txn) = &result.directives[2] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Unknown");
        } else {
            panic!("Expected transaction");
        }
    }

    #[test]
    fn test_merchant_dict_categorizes_account_when_enabled() {
        // Regression for OUTSTANDING #20: with use_merchant_dict, the regular
        // extract path (used by the CLI) must apply the dictionary's account,
        // not leave a known merchant at the default expense account.
        let account_for = |description: &str, enable: bool| -> String {
            let config = ImporterConfig::csv()
                .account("Assets:Bank")
                .currency("USD")
                .date_column("Date")
                .narration_column("Description")
                .amount_column("Amount")
                .use_merchant_dict(enable)
                .build()
                .unwrap();
            let csv = format!("Date,Description,Amount\n2024-03-08,{description},-15.99\n");
            let result = CsvImporter.extract_string(&csv, &config).unwrap();
            match &result.directives[0] {
                Directive::Transaction(txn) => txn.postings[1].account.as_str().to_string(),
                _ => panic!("expected transaction"),
            }
        };
        assert_eq!(
            account_for("NETFLIX.COM", false),
            "Expenses:Unknown",
            "disabled stays default"
        );
        assert_eq!(
            account_for("NETFLIX.COM", true),
            "Expenses:Subscriptions:Streaming",
            "enabled: NETFLIX maps to the merchant-dict account"
        );
        // An `AMAZON|AMZN`-style alternation pattern must match too — a plain
        // substring match would miss the second alternative entirely.
        assert_eq!(
            account_for("AMZN MKTP US", true),
            "Expenses:Shopping:Amazon",
            "enabled: AMZN matches the AMAZON|AMZN alternation pattern"
        );
    }

    #[test]
    fn test_regex_and_directional_mappings_match_on_plain_and_enriched_paths() {
        // Regression: the plain path must honor regex mappings, and both
        // extraction paths must use the same signed direction for mappings.
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .payee_column("Payee")
            .narration_column("Description")
            .amount_column("Amount")
            .skip_zero_amounts(false)
            .invert_sign(true)
            .mapping_rules(vec![
                crate::config::AccountMapping {
                    pattern: "Juniper Supply".into(),
                    outflow: Some("Expenses:Supplies".into()),
                    inflow: Some("Income:Refunds".into()),
                    field: rustledger_ops::categorize::RuleField::Payee,
                    mode: MappingMode::Exact,
                },
                // One-sided: only an outflow matches; an inflow must miss.
                crate::config::AccountMapping {
                    pattern: "Morrow Transit".into(),
                    outflow: Some("Expenses:Transit".into()),
                    inflow: None,
                    field: rustledger_ops::categorize::RuleField::Payee,
                    mode: MappingMode::Exact,
                },
            ])
            .regex_mappings(vec![(
                "STARBUCKS|SBUX".to_string(),
                "Expenses:Coffee".to_string(),
            )])
            .build()
            .unwrap();
        // "SBUX" matches only the regex alternation, not a plain substring of
        // "STARBUCKS" — the exact case the plain path used to drop.
        let csv = "Date,Payee,Description,Amount\n\
2024-03-08,SBUX STORE #123,SBUX STORE #123,4.50\n\
2024-03-09,Juniper Supply,Juniper Supply,12.00\n\
2024-03-10,Juniper Supply,Juniper Supply,-12.00\n\
2024-03-11,Juniper Supply,Juniper Supply,0.00\n\
2024-03-12,Morrow Transit,Morrow Transit,3.00\n\
2024-03-13,Morrow Transit,Morrow Transit,-3.00\n";

        let plain = CsvImporter.extract_string(csv, &config).unwrap();
        let plain_accounts: Vec<_> = plain
            .directives
            .iter()
            .map(|directive| match directive {
                Directive::Transaction(txn) => txn.postings[1].account.as_str(),
                _ => panic!("expected transaction"),
            })
            .collect();
        assert_eq!(
            plain_accounts,
            [
                "Expenses:Coffee",
                "Expenses:Supplies",
                "Income:Refunds",
                "Income:Refunds",   // zero counts as inflow
                "Expenses:Transit", // inverted outflow matches the outflow-only mapping
                "Income:Unknown",   // inverted inflow misses it, so the default income
            ],
            "plain extraction must apply regex and signed-direction mappings"
        );

        let enriched = CsvImporter.extract_string_enriched(csv, &config).unwrap();
        let enriched_accounts: Vec<_> = enriched
            .entries
            .iter()
            .map(|(directive, _)| match directive {
                Directive::Transaction(txn) => txn.postings[1].account.as_str(),
                _ => panic!("expected transaction"),
            })
            .collect();
        assert_eq!(
            plain_accounts, enriched_accounts,
            "plain and enriched contra-accounts must agree"
        );
        // Per row: a direction miss (the inflow row of an outflow-only mapping)
        // must enrich as a Default miss, which only a signed-amount
        // pass-through in `enrich_directive` can produce.
        let outcomes: Vec<_> = enriched
            .entries
            .iter()
            .map(|(_, enrichment)| (enrichment.confidence, enrichment.method.clone()))
            .collect();
        assert_eq!(
            outcomes,
            [
                (1.0, CategorizationMethod::Rule),
                (1.0, CategorizationMethod::Rule),
                (1.0, CategorizationMethod::Rule),
                (1.0, CategorizationMethod::Rule),
                (1.0, CategorizationMethod::Rule),
                (0.0, CategorizationMethod::Default),
            ]
        );
    }

    #[test]
    fn test_csv_import_mappings_case_insensitive() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .mappings(vec![(
                "amazon".to_string(),
                "Expenses:Shopping".to_string(),
            )])
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n\
            2024-01-15,AMAZON MARKETPLACE,-30.00\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Shopping");
        } else {
            panic!("Expected transaction");
        }
    }

    #[test]
    fn test_csv_import_mappings_payee_priority() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .payee_column("Payee")
            .narration_column("Description")
            .amount_column("Amount")
            .mappings(vec![(
                "WALMART".to_string(),
                "Expenses:Shopping".to_string(),
            )])
            .build()
            .unwrap();

        let csv_content = "Date,Payee,Description,Amount\n\
            2024-01-15,Walmart,STORE #1234 PURCHASE,-75.00\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Shopping");
        } else {
            panic!("Expected transaction");
        }
    }

    #[test]
    fn test_csv_import_custom_default_expense() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .default_expense("Expenses:Uncategorized")
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n\
            2024-01-15,Coffee Shop,-5.00\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        // Negative amount (money out) → expense side → should use custom default_expense
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Uncategorized");
        } else {
            panic!("Expected transaction");
        }
    }

    #[test]
    fn test_csv_import_custom_default_income() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .default_income("Income:Other")
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n\
            2024-01-15,Deposit,100.00\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        // Positive amount (money in) → income side → should use custom default_income
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Income:Other");
        } else {
            panic!("Expected transaction");
        }
    }

    // ===== Enriched extraction tests =====

    #[test]
    fn test_enriched_extraction_basic() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();
        let importer = CsvImporter;

        let csv_content =
            "Date,Description,Amount\n2024-01-15,Coffee Shop,-5.00\n2024-01-16,Salary,2500.00\n";

        let result = importer
            .extract_string_enriched(csv_content, &config)
            .unwrap();
        assert_eq!(result.entries.len(), 2);

        // Each entry should have a directive and enrichment
        for (directive, enrichment) in &result.entries {
            assert!(matches!(
                directive,
                rustledger_core::Directive::Transaction(_)
            ));
            // Fingerprint should be present for transactions
            assert!(enrichment.fingerprint.is_some());
        }
    }

    #[test]
    fn test_enriched_confidence_mapping_match_vs_default() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .mappings(vec![("coffee".to_string(), "Expenses:Dining".to_string())])
            .build()
            .unwrap();
        let importer = CsvImporter;

        let csv_content = "Date,Description,Amount\n2024-01-15,Coffee Shop,-5.00\n2024-01-16,Random Store,-10.00\n";

        let result = importer
            .extract_string_enriched(csv_content, &config)
            .unwrap();
        assert_eq!(result.entries.len(), 2);

        // First entry matches "coffee" rule → confidence 1.0
        let (_, enrichment0) = &result.entries[0];
        assert!((enrichment0.confidence - 1.0).abs() < f64::EPSILON);
        assert_eq!(
            enrichment0.method,
            rustledger_ops::enrichment::CategorizationMethod::Rule
        );

        // Second entry has no match → confidence 0.0, method Default
        let (_, enrichment1) = &result.entries[1];
        assert!((enrichment1.confidence - 0.0).abs() < f64::EPSILON);
        assert_eq!(
            enrichment1.method,
            rustledger_ops::enrichment::CategorizationMethod::Default
        );
    }

    #[test]
    fn test_enriched_merchant_dict_categorization() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .use_merchant_dict(true)
            .build()
            .unwrap();
        let importer = CsvImporter;

        // Use a well-known merchant name that should be in the merchant dict
        let csv_content = "Date,Description,Amount\n2024-01-15,AMAZON,-50.00\n";

        let result = importer
            .extract_string_enriched(csv_content, &config)
            .unwrap();
        assert_eq!(result.entries.len(), 1);

        let (_, enrichment) = &result.entries[0];
        // If merchant dict has "amazon", confidence should be 1.0 and method MerchantDict.
        // If not, it falls back to Default with 0.0. Either way the enrichment is populated.
        assert!(enrichment.fingerprint.is_some());
        assert!(enrichment.confidence >= 0.0 && enrichment.confidence <= 1.0);
    }

    #[test]
    fn test_enriched_warnings_propagated() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();
        let importer = CsvImporter;

        let csv_content =
            "Date,Description,Amount\nnot-a-date,Coffee,-5.00\n2024-01-15,Valid,-10.00\n";

        let result = importer
            .extract_string_enriched(csv_content, &config)
            .unwrap();
        // One valid entry, one warning
        assert_eq!(result.entries.len(), 1);
        assert_eq!(result.diagnostics.len(), 1);
        assert!(
            result.diagnostics[0]
                .message
                .contains("failed to parse date")
        );
    }

    #[test]
    fn test_csv_import_empty_mappings() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .mappings(vec![])
            .build()
            .unwrap();

        let csv_content = "Date,Description,Amount\n\
            2024-01-15,Test,-10.00\n";

        let result = CsvImporter.extract_string(csv_content, &config).unwrap();
        assert_eq!(result.directives.len(), 1);

        // Should fall back to default (negative = expense)
        if let Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Unknown");
        } else {
            panic!("Expected transaction");
        }
    }
}
