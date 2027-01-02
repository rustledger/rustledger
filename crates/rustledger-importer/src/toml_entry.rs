//! The `importers.toml` entry schema and its mapping onto [`ImporterConfig`].
//!
//! This is the canonical parser for one `[[importers]]` entry — the schema
//! documented in `docs/commands/extract.md`. It lives here (not in the CLI)
//! so every consumer of the declarative config speaks the same dialect: the
//! `rledger extract` command and the WASI component's `importer` interface
//! both build their [`ImporterConfig`] through [`build_config_from_entry`].
//! File *discovery* (search paths, `~` expansion, the `wasm_importer_dir`
//! setting) stays CLI-side — it is filesystem policy, not schema.
//!
//! Gated behind the `toml-config` feature so slim builds don't pull
//! `toml`/`serde`.

use crate::ImporterConfig;
use crate::config::{
    AccountMapping, ColumnSpec, CsvConfig, CsvConfigBuilder, ImporterType, MappingMode,
};
use crate::payees::PayeeRules;
use anyhow::{Result, anyhow};
use format_num_pattern::Locale;
use rustledger_ops::categorize::RuleField;
use serde::Deserialize;
use std::str::FromStr;

/// Which built-in parser an entry configures.
///
/// `importers.toml` was CSV-only by construction until #2260: every entry
/// built a `CsvConfig`, and `--importer <name>` forced `CsvImporter`, so an
/// OFX statement named through the config was parsed as CSV while one
/// dispatched by extension ignored the entry entirely. Declaring the format
/// makes an entry reachable by the parser it was written for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EntryFormat {
    /// Delimited text. The default, and what every field below configures.
    #[default]
    Csv,
    /// OFX/QFX. Only `account`, `currency` and `filename_pattern` apply; the
    /// column-mapping fields have no meaning for a self-describing format.
    Ofx,
}

/// A single importer entry in `importers.toml`.
///
/// Unknown keys are rejected. A silently-ignored key is indistinguishable
/// from a working one, and `type = "ofx"` was accepted-and-ignored before
/// this field existed (#2260).
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImporterEntry {
    /// Name used to select this importer via --importer flag.
    pub name: String,

    /// Which built-in parser this entry configures: `csv` (the default) or
    /// `ofx`. `qfx` is accepted as a spelling of `ofx`, since Quicken exports
    /// carry that extension and users reach for it.
    #[serde(rename = "type")]
    pub format: Option<String>,
    /// Optional glob pattern to auto-identify this importer by filename.
    pub filename_pattern: Option<String>,
    /// Target account for imported transactions.
    pub account: Option<String>,
    /// Currency of the imported amounts. Required for CSV unless every row
    /// carries one in `currency_column`; the CLI can also take it from the
    /// account's `open` directive (`--ledger` / `--existing`). There is no
    /// default: a guessed currency silently corrupts the ledger (#2464).
    pub currency: Option<String>,
    /// Date column name or 0-based index.
    pub date_column: Option<toml::Value>,
    /// Date format (strftime-style).
    pub date_format: Option<String>,
    /// Narration/description column name or index.
    pub narration_column: Option<toml::Value>,
    /// Payee column name or index.
    pub payee_column: Option<toml::Value>,
    /// Amount column name or index.
    pub amount_column: Option<toml::Value>,
    /// Per-row currency column name or index.
    pub currency_column: Option<toml::Value>,
    /// Column holding a source-assigned transaction id, by name or index.
    /// Each row's id becomes a `^csv-<id>` link that `extract --existing`
    /// treats as identity when deduplicating (#2387).
    pub transaction_id_column: Option<toml::Value>,
    /// Debit column name or index.
    pub debit_column: Option<toml::Value>,
    /// Credit column name or index.
    pub credit_column: Option<toml::Value>,
    /// A second date column (header name or 0-based index) to preserve as
    /// transaction metadata — e.g. a value date alongside the booking
    /// `date_column` (#1623).
    pub secondary_date_column: Option<toml::Value>,
    /// strftime-style format for `secondary_date_column` (default: `date_format`).
    pub secondary_date_format: Option<String>,
    /// Metadata key the secondary date is stored under (default: a slug of the
    /// column name, e.g. `value_date`; `secondary_date` for a column given by
    /// index).
    pub secondary_date_key: Option<String>,
    /// IANA time zone (`Europe/Berlin`) the importer works in. A date-time
    /// cell with no offset is read as local time in it, and the entry's date
    /// is the date of the instant in it (#3472). Without it a cell with no
    /// offset keeps its date only, reported as `TIME_OMITTED`.
    pub time_zone: Option<String>,
    /// Metadata key the date column's time is stored under (default `time`);
    /// the secondary date column's time goes under `<its key>_time`.
    pub time_key: Option<String>,
    /// Amount locale for number parsing (e.g. `de_DE` so `21,12` reads as
    /// 21.12). Mirrors the `--amount-locale` CLI flag.
    pub amount_locale: Option<String>,
    /// Amount format pattern (`format_num_pattern` style). Mirrors the
    /// `--amount-format` CLI flag.
    pub amount_format: Option<String>,
    /// CSV delimiter character.
    pub delimiter: Option<String>,
    /// Number of rows to skip.
    pub skip_rows: Option<usize>,
    /// Whether the CSV has a header row.
    #[serde(default)]
    pub skip_header: Option<bool>,
    /// Whether to invert amount signs.
    #[serde(default)]
    pub invert_amounts: Option<bool>,
    /// Default expense account for unmatched negative-amount (money out) transactions.
    pub default_expense: Option<String>,
    /// Default income account for unmatched positive-amount (money in) transactions.
    pub default_income: Option<String>,
    /// Account mappings, in the order the file lists them.
    ///
    /// Order matters: longer patterns are tried first, and among patterns of
    /// equal length the one written first wins (#2423).
    #[serde(default)]
    pub mappings: Mappings,
    /// Payee rewrites for this entry: pattern → canonical payee, in file
    /// order (#2550). Tried before the file's top-level `[payees]` table;
    /// the first pattern that matches wins. See [`crate::payees`].
    #[serde(default)]
    pub payees: PayeeTable,
    /// Categorize via the built-in merchant dictionary (off by default).
    pub use_merchant_dict: Option<bool>,
    /// External preprocessing command (argv array). When set, the command
    /// runs BEFORE format detection and extraction: any `{input}` argument
    /// is replaced by the statement's path, stdout becomes the content the
    /// rest of the pipeline (inference, column mapping) consumes. This is
    /// how PDF and other unsupported formats import today, until a native
    /// parser exists.
    ///
    /// This is an ARGV ARRAY, not a shell command line: there is no shell, so
    /// `|`, `>` and `&&` are ordinary arguments rather than operators. A
    /// single program:
    ///
    /// ```toml
    /// preprocess = ["pdftotext", "-layout", "{input}", "-"]
    /// ```
    ///
    /// A pipeline needs a shell, asked for explicitly — and the path goes in
    /// as a POSITIONAL argument, never spliced into the command string:
    ///
    /// ```toml
    /// preprocess = ["sh", "-c", "pdftotext -layout \"$1\" - | to-csv", "_", "{input}"]
    /// ```
    ///
    /// `sh -c` parses its argument as source, so a `{input}` written inside it
    /// would let a filename become code: `a;rm -rf ~;b.pdf` is three commands.
    /// The filename is not the config author's — importing files you
    /// downloaded is the point — so the CLI REJECTS that shape. `{input}` as
    /// its own argv element is always safe; a shell never re-parses `$1`.
    ///
    /// **Trust model**: this executes a program named by the config, so the
    /// CLI honors it only when the config is yours — passed with `--config`,
    /// or in your user config directory. A `./importers.toml` picked up from
    /// the current directory is IGNORED for this field, with a warning,
    /// because that file belongs to whoever put it there rather than to you.
    /// Honored by the CLI only; the WASI component cannot exec and rejects
    /// entries that set it (the host runs the preprocessor and passes its
    /// output as content instead).
    #[serde(default)]
    pub preprocess: Option<Vec<String>>,
}

/// An `[importers.mappings]` table, kept in file order.
///
/// A `HashMap` here made equal-length overlapping patterns (`"foo"` and
/// `"bar"` both matching `foobar`) pick an account at random per run, since
/// only length ordered the rules (#2423). This keeps the order the file wrote
/// them in, which is the tie-break: among patterns of equal length, the first
/// one listed wins. (A plain map cannot: `toml` without `preserve_order`
/// yields keys sorted, and turning that feature on would reorder every other
/// table the workspace serializes.)
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Mappings(Vec<AccountMapping>);

impl Mappings {
    /// The common account mapped to `pattern`, if it is the same in both directions.
    #[must_use]
    pub fn get(&self, pattern: &str) -> Option<&String> {
        self.0
            .iter()
            .find(|mapping| mapping.pattern == pattern)
            .and_then(|mapping| {
                mapping
                    .outflow
                    .as_ref()
                    .filter(|account| mapping.inflow.as_ref() == Some(*account))
            })
    }

    /// Number of mappings.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are no mappings.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The mappings in file order.
    pub fn iter(&self) -> impl Iterator<Item = &AccountMapping> {
        self.0.iter()
    }
}

impl FromIterator<(String, String)> for Mappings {
    fn from_iter<I: IntoIterator<Item = (String, String)>>(iter: I) -> Self {
        Self(
            iter.into_iter()
                .map(|(pattern, account)| AccountMapping {
                    pattern,
                    outflow: Some(account.clone()),
                    inflow: Some(account),
                    field: RuleField::Any,
                    mode: MappingMode::Contains,
                })
                .collect(),
        )
    }
}

#[derive(Deserialize)]
#[serde(remote = "RuleField", rename_all = "lowercase")]
enum Field {
    Any,
    Payee,
    Narration,
}

const fn any_field() -> RuleField {
    RuleField::Any
}

/// The table form of a mapping entry. Unknown keys are refused by name.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DetailedMapping {
    #[serde(default)]
    account: Option<String>,
    #[serde(default)]
    outflow: Option<String>,
    #[serde(default)]
    inflow: Option<String>,
    #[serde(default = "any_field", with = "Field")]
    field: RuleField,
    #[serde(default)]
    mode: MappingMode,
}

/// Reads one `pattern = …` entry's value and validates it on the spot, so a
/// bad entry is reported at its own line (not at the table header) and an
/// unknown key or value is named, rather than lost behind an untagged enum's
/// generic "expecting" message.
struct MappingSeed<'a>(&'a str);

impl<'de> serde::de::DeserializeSeed<'de> for MappingSeed<'_> {
    type Value = AccountMapping;

    fn deserialize<D: serde::Deserializer<'de>>(
        self,
        deserializer: D,
    ) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> serde::de::Visitor<'de> for MappingSeed<'_> {
    type Value = AccountMapping;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "mapping {:?}: an account string or a table {{ account | outflow and/or inflow, \
             field = any|payee|narration, mode = contains|exact }}",
            self.0
        )
    }

    fn visit_str<E: serde::de::Error>(self, account: &str) -> Result<Self::Value, E> {
        Ok(AccountMapping {
            pattern: self.0.to_owned(),
            outflow: Some(account.to_owned()),
            inflow: Some(account.to_owned()),
            field: RuleField::Any,
            mode: MappingMode::Contains,
        })
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
        let pattern = self.0;
        let mapping =
            DetailedMapping::deserialize(serde::de::value::MapAccessDeserializer::new(map))
                .map_err(|e| serde::de::Error::custom(format!("mapping {pattern:?}: {e}")))?;
        let has_directions = mapping.outflow.is_some() || mapping.inflow.is_some();
        let (outflow, inflow) = match mapping.account {
            Some(_) if has_directions => {
                return Err(serde::de::Error::custom(format!(
                    "mapping {pattern:?}: `account` cannot be combined with `outflow` or `inflow`"
                )));
            }
            Some(account) => (Some(account.clone()), Some(account)),
            None if has_directions => (mapping.outflow, mapping.inflow),
            None => {
                return Err(serde::de::Error::custom(format!(
                    "mapping {pattern:?} must set `account`, `outflow`, or `inflow`"
                )));
            }
        };
        Ok(AccountMapping {
            pattern: pattern.to_owned(),
            outflow,
            inflow,
            field: mapping.field,
            mode: mapping.mode,
        })
    }
}

impl<'de> Deserialize<'de> for Mappings {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = Mappings;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a table of account mappings")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let mut entries = Vec::with_capacity(map.size_hint().unwrap_or(0));
                while let Some(key) = map.next_key::<toml::Spanned<String>>()? {
                    let mapping = map.next_value_seed(MappingSeed(key.get_ref()))?;
                    entries.push((key.span().start, mapping));
                }
                // File order, whatever order the TOML spelling yields (#2423).
                entries.sort_by_key(|(start, _)| *start);
                Ok(Mappings(entries.into_iter().map(|(_, m)| m).collect()))
            }
        }
        deserializer.deserialize_map(Visitor)
    }
}

/// A `[payees]` / `[importers.payees]` table: pattern → canonical payee, kept
/// in file order, because the first pattern that matches wins (#2550).
///
/// A key is a case-insensitive substring, or a case-insensitive regular
/// expression when written between slashes (`"/^AMZN Mktp/"`). The table is
/// only parsed here; [`PayeeTable::extend_rules`] compiles and validates it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PayeeTable(Vec<(String, String)>);

impl PayeeTable {
    /// Whether the table is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The `(pattern, payee)` pairs in file order.
    pub fn iter(&self) -> impl Iterator<Item = &(String, String)> {
        self.0.iter()
    }

    /// Append this table's rules to `rules`, tried after the ones already
    /// there. `source` names the table in an error.
    ///
    /// # Errors
    ///
    /// An invalid regular expression, an empty pattern or an empty payee;
    /// see [`PayeeRules::extend_from`].
    pub fn extend_rules(&self, rules: &mut PayeeRules, source: &str) -> Result<()> {
        rules.extend_from(source, &self.0)
    }
}

impl FromIterator<(String, String)> for PayeeTable {
    fn from_iter<I: IntoIterator<Item = (String, String)>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

impl<'de> Deserialize<'de> for PayeeTable {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserialize_ordered_pairs(deserializer, "a table of pattern = \"Payee\" strings")
            .map(PayeeTable)
    }
}

/// Read a table of string keys to values in the order the FILE wrote
/// them.
///
/// The `toml` deserializer hands table keys over sorted, not in file order,
/// so each key's span is read and the file's order restored from that. (A
/// plain map cannot: `toml` without `preserve_order` yields keys sorted, and
/// turning that feature on would reorder every other table the workspace
/// serializes.)
fn deserialize_ordered_pairs<'de, D: serde::Deserializer<'de>, V: Deserialize<'de>>(
    deserializer: D,
    expecting: &'static str,
) -> Result<Vec<(String, V)>, D::Error> {
    struct Visitor<V>(&'static str, std::marker::PhantomData<V>);
    impl<'de, V: Deserialize<'de>> serde::de::Visitor<'de> for Visitor<V> {
        type Value = Vec<(String, V)>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(self.0)
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> Result<Self::Value, A::Error> {
            let mut pairs = Vec::with_capacity(map.size_hint().unwrap_or(0));
            while let Some((key, value)) = map.next_entry::<toml::Spanned<String>, V>()? {
                pairs.push((key.span().start, key.into_inner(), value));
            }
            pairs.sort_by_key(|(start, _, _)| *start);
            Ok(pairs.into_iter().map(|(_, k, v)| (k, v)).collect())
        }
    }
    deserializer.deserialize_map(Visitor(expecting, std::marker::PhantomData))
}

impl ImporterEntry {
    /// Parse a single entry from a bare TOML table, e.g.
    /// `name = "bank"\ndate_column = "Date"`. This is the config shape the
    /// component's `importer.extract` accepts — one entry, no
    /// `[[importers]]` wrapper.
    ///
    /// # Errors
    /// Returns an error when the TOML is malformed or missing `name`.
    pub fn from_toml_str(toml_str: &str) -> Result<Self> {
        toml::from_str(toml_str).map_err(|e| anyhow!("invalid importer config: {e}"))
    }

    /// The payee rewrite rules for a statement this entry imports: its own
    /// `[importers.payees]` first, then `shared` (a file's top-level
    /// `[payees]` table), each in file order (#2550).
    ///
    /// # Errors
    ///
    /// A bad pattern or payee in either table, naming this entry or the
    /// shared table.
    pub fn payee_rules(&self, shared: Option<&PayeeTable>) -> Result<PayeeRules> {
        let mut rules = PayeeRules::new();
        self.payees.extend_rules(
            &mut rules,
            &format!("importer '{}': [importers.payees]", self.name),
        )?;
        if let Some(shared) = shared {
            shared.extend_rules(&mut rules, SHARED_PAYEES)?;
        }
        Ok(rules)
    }
}

/// How an error names the top-level `[payees]` table of `importers.toml`.
pub const SHARED_PAYEES: &str = "the top-level [payees] table";

/// Apply a CSV column flag that may be a header name or a bare 0-based index.
///
/// CSV column flags are documented as "name or index". A value that parses as a
/// non-negative integer is treated as a positional index (so headerless CSVs
/// import correctly); anything else is a column name. Shared by the CLI-argument
/// and `importers.toml` config paths so both honor numeric columns.
pub fn apply_column(
    builder: CsvConfigBuilder,
    col: &str,
    by_index: impl FnOnce(CsvConfigBuilder, usize) -> CsvConfigBuilder,
    by_name: impl FnOnce(CsvConfigBuilder, &str) -> CsvConfigBuilder,
) -> CsvConfigBuilder {
    match col.parse::<usize>() {
        Ok(i) => by_index(builder, i),
        Err(_) => by_name(builder, col),
    }
}

/// Parse a TOML value as a column spec string (either a string name or integer index).
#[must_use]
pub fn parse_column_value(value: &toml::Value) -> Option<String> {
    match value {
        toml::Value::String(s) => Some(s.clone()),
        toml::Value::Integer(i) => Some(i.to_string()),
        _ => None,
    }
}

/// Like [`parse_column_value`], but a wrong TOML type is an ERROR naming the
/// field — a mistyped `amount_column = 2.0` must not silently fall back to
/// the builder's default column (review finding on the 3.5.0 component
/// surface; previously the CLI silently ignored such values too).
fn require_column_value(field: &str, value: &toml::Value) -> Result<String> {
    parse_column_value(value).ok_or_else(|| {
        anyhow!("`{field}` must be a column name (string) or 0-based index (integer), got: {value}")
    })
}

/// Parse an amount-locale name (e.g. `de_DE`, `en_US`) into a [`Locale`].
///
/// Emits a consistent error for an unrecognized name. Shared by the CLI's
/// `--amount-locale` flag and the `amount_locale` config field.
///
/// # Errors
/// Returns an error when `name` is not a recognized locale.
pub fn parse_amount_locale(name: &str) -> Result<Locale> {
    Locale::from_str(name).map_err(|_| anyhow!("{name} is not a valid locale"))
}

impl ImporterEntry {
    /// The columns this entry configures BY NAME, as `(key, name)` pairs in
    /// key order: each column key the entry sets whose value is a header name
    /// rather than a 0-based index. Columns the entry leaves to the built-in
    /// defaults are not listed, and neither are index columns.
    ///
    /// These are what a file's header can confirm or rule out, which is how
    /// `rledger extract` chooses between several entries that all match a
    /// file by name (#2295). Read off the config [`build_config_from_entry`]
    /// builds, so a name and an index are told apart exactly as extraction
    /// tells them apart (`"3"` is an index there too).
    ///
    /// # Errors
    ///
    /// Returns an error when the entry does not build into a config.
    pub fn named_columns(&self) -> Result<Vec<(&'static str, String)>> {
        let config = build_config_from_entry(self)?;
        let ImporterType::Csv(csv) = &config.importer_type;
        let configured = [
            (
                "date_column",
                self.date_column.is_some(),
                Some(&csv.date_column),
            ),
            (
                "narration_column",
                self.narration_column.is_some(),
                csv.narration_column.as_ref(),
            ),
            (
                "payee_column",
                self.payee_column.is_some(),
                csv.payee_column.as_ref(),
            ),
            (
                "amount_column",
                self.amount_column.is_some(),
                csv.amount_column.as_ref(),
            ),
            (
                "currency_column",
                self.currency_column.is_some(),
                csv.currency_column.as_ref(),
            ),
            (
                "transaction_id_column",
                self.transaction_id_column.is_some(),
                csv.transaction_id_column.as_ref(),
            ),
            (
                "debit_column",
                self.debit_column.is_some(),
                csv.debit_column.as_ref(),
            ),
            (
                "credit_column",
                self.credit_column.is_some(),
                csv.credit_column.as_ref(),
            ),
            (
                "secondary_date_column",
                self.secondary_date_column.is_some(),
                csv.secondary_date.as_ref().map(|s| &s.column),
            ),
        ];
        Ok(configured
            .into_iter()
            .filter_map(|(key, set, spec)| match (set, spec) {
                (true, Some(ColumnSpec::Name(name))) => Some((key, name.clone())),
                _ => None,
            })
            .collect())
    }

    /// The declared format, defaulting to CSV.
    ///
    /// # Errors
    /// Returns an error for an unrecognized `type`, rather than silently
    /// treating it as CSV — the failure mode this field exists to end.
    pub fn entry_format(&self) -> Result<EntryFormat> {
        match self.format.as_deref() {
            None | Some("csv") => Ok(EntryFormat::Csv),
            Some("ofx" | "qfx") => Ok(EntryFormat::Ofx),
            Some(other) => Err(anyhow::anyhow!(
                "importer '{}': unknown type '{other}' (expected \"csv\" or \"ofx\")",
                self.name
            )),
        }
    }
}

/// Build an [`ImporterConfig`] from a named importer entry.
///
/// # Errors
/// Returns an error when a field fails to validate (e.g. an unknown
/// `amount_locale`) or the assembled config is incomplete.
pub fn build_config_from_entry(entry: &ImporterEntry) -> Result<ImporterConfig> {
    // Validate `type` here as well as at dispatch. This is the other consumer
    // of an entry — the WASI component's importer interface calls it without
    // going through the CLI's dispatcher — so validating only at dispatch left
    // `type = "nonsense"` accepted and ignored on this path, which is the
    // silent-misconfiguration failure the field was added to end (#2260).
    //
    // An `ofx` entry is NOT rejected: `account` and `currency` are meaningful
    // to it, and the column fields it does not use are simply absent from the
    // built config. Only an unrecognized value is an error.
    entry.entry_format()?;
    // The same reasoning for `[importers.payees]`: the payee rewrite runs
    // after extraction, but a pattern that cannot compile is a config error
    // on every path that reads the entry, not only the ones that apply it.
    entry.payee_rules(None)?;

    let mut builder = ImporterConfig::csv();

    if let Some(ref account) = entry.account {
        builder = builder.account(account);
    }
    if let Some(ref currency) = entry.currency {
        builder = builder.currency(currency);
    }
    if let Some(ref val) = entry.date_column {
        let col = require_column_value("date_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::date_column_index,
            |b, n| b.date_column(n),
        );
    }
    if let Some(ref fmt) = entry.date_format {
        builder = builder.date_format(fmt);
    }
    if let Some(ref val) = entry.secondary_date_column {
        let col = require_column_value("secondary_date_column", val)?;
        // Format defaults to the primary date format; key defaults to a slug of
        // the column name (e.g. "Value Date" -> "value_date"), or to
        // `secondary_date` for an index, which names no column (#3589).
        let fmt = entry
            .secondary_date_format
            .clone()
            .or_else(|| entry.date_format.clone())
            .unwrap_or_else(|| "%Y-%m-%d".to_string());
        let key = |default: String| entry.secondary_date_key.clone().unwrap_or(default);
        builder = apply_column(
            builder,
            &col,
            |b, i| b.secondary_date_index(i, fmt.clone(), key("secondary_date".to_string())),
            |b, n| {
                let slug = n
                    .trim()
                    .to_lowercase()
                    .replace(|c: char| !c.is_ascii_alphanumeric(), "_");
                b.secondary_date(n, fmt.clone(), key(slug))
            },
        );
    }
    if let Some(ref zone) = entry.time_zone {
        builder = builder.time_zone(zone);
    }
    if let Some(ref key) = entry.time_key {
        builder = builder.time_key(key);
    }
    if let Some(ref val) = entry.narration_column {
        let col = require_column_value("narration_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::narration_column_index,
            |b, n| b.narration_column(n),
        );
    }
    if let Some(ref val) = entry.payee_column {
        let col = require_column_value("payee_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::payee_column_index,
            |b, n| b.payee_column(n),
        );
    }
    if let Some(ref val) = entry.amount_column {
        let col = require_column_value("amount_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::amount_column_index,
            |b, n| b.amount_column(n),
        );
    }
    if let Some(ref val) = entry.currency_column {
        let col = require_column_value("currency_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::currency_column_index,
            |b, n| b.currency_column(n),
        );
    }
    if let Some(ref val) = entry.transaction_id_column {
        let col = require_column_value("transaction_id_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::transaction_id_column_index,
            |b, n| b.transaction_id_column(n),
        );
    }
    if let Some(ref val) = entry.debit_column {
        let col = require_column_value("debit_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::debit_column_index,
            |b, n| b.debit_column(n),
        );
    }
    if let Some(ref val) = entry.credit_column {
        let col = require_column_value("credit_column", val)?;
        builder = apply_column(
            builder,
            &col,
            CsvConfigBuilder::credit_column_index,
            |b, n| b.credit_column(n),
        );
    }
    if let Some(ref locale) = entry.amount_locale {
        builder = builder.amount_locale(parse_amount_locale(locale)?);
    }
    if let Some(ref format) = entry.amount_format {
        builder = builder.amount_format(format);
    }
    if let Some(ref delim) = entry.delimiter {
        builder = builder.delimiter(CsvConfig::delimiter_from_setting(delim)?);
    }
    if let Some(skip) = entry.skip_rows {
        builder = builder.skip_rows(skip);
    }
    if let Some(skip_header) = entry.skip_header {
        builder = builder.has_header(!skip_header);
    }
    if let Some(invert) = entry.invert_amounts {
        builder = builder.invert_sign(invert);
    }
    if let Some(ref account) = entry.default_expense {
        builder = builder.default_expense(account);
    }
    if let Some(ref account) = entry.default_income {
        builder = builder.default_income(account);
    }
    if !entry.mappings.is_empty() {
        // Longest pattern first, so a specific pattern outranks a shorter one
        // it contains. The sort is stable, so patterns of equal length keep
        // file order: the first one written wins, on every run (#2423).
        let mut rules = entry.mappings.0.clone();
        rules.sort_by_key(|rule| std::cmp::Reverse(rule.pattern.len()));
        // Don't split a mixed table into two lists: that would reorder ties.
        // Plain `pattern = "Account"` rules keep the legacy pair list; any
        // field, mode or direction makes the whole table rules.
        let all_plain = rules.iter().all(|rule| {
            rule.field == RuleField::Any
                && rule.mode == MappingMode::Contains
                && rule.outflow.is_some()
                && rule.outflow == rule.inflow
        });
        builder = if all_plain {
            builder.mappings(
                rules
                    .into_iter()
                    .filter_map(|rule| rule.outflow.map(|account| (rule.pattern, account)))
                    .collect(),
            )
        } else {
            builder.mapping_rules(rules)
        };
    }

    if let Some(enable) = entry.use_merchant_dict {
        builder = builder.use_merchant_dict(enable);
    }

    builder.build()
}

/// Render an inferred CSV mapping as an `importers.toml` entry (bare table).
///
/// The output round-trips through [`ImporterEntry::from_toml_str`] +
/// [`build_config_from_entry`], so a host can show it to the user, let them
/// edit it, and pass it straight back to an extract call. Only inferred
/// fields are emitted; account/currency are the caller's to add.
///
/// # Errors
/// Serialization of a flat table of scalars should not fail; the error is
/// still propagated rather than swallowed so a future non-scalar field
/// can't silently produce an empty config.
pub fn entry_toml_from_inferred(
    name: &str,
    inferred: &crate::csv_inference::InferredCsvConfig,
) -> Result<String> {
    use crate::config::ColumnSpec;
    use toml::Value;

    fn col(spec: &ColumnSpec) -> Value {
        match spec {
            ColumnSpec::Name(n) => Value::String(n.clone()),
            #[allow(clippy::cast_possible_wrap)]
            ColumnSpec::Index(i) => Value::Integer(*i as i64),
        }
    }

    let mut t = toml::value::Table::new();
    t.insert("name".into(), Value::String(name.to_string()));
    t.insert(
        "delimiter".into(),
        Value::String(inferred.delimiter.to_string()),
    );
    if !inferred.has_header {
        t.insert("skip_header".into(), Value::Boolean(true));
    }
    t.insert("date_column".into(), col(&inferred.date_column));
    t.insert(
        "date_format".into(),
        Value::String(inferred.date_format.clone()),
    );
    if let Some(ref c) = inferred.amount_column {
        t.insert("amount_column".into(), col(c));
    }
    if let Some(ref c) = inferred.debit_column {
        t.insert("debit_column".into(), col(c));
    }
    if let Some(ref c) = inferred.credit_column {
        t.insert("credit_column".into(), col(c));
    }
    if let Some(ref c) = inferred.narration_column {
        t.insert("narration_column".into(), col(c));
    }
    if let Some(ref c) = inferred.payee_column {
        t.insert("payee_column".into(), col(c));
    }
    if let Some(ref c) = inferred.currency_column {
        t.insert("currency_column".into(), col(c));
    }
    if let Some(ref sd) = inferred.secondary_date {
        t.insert("secondary_date_column".into(), col(&sd.column));
        t.insert(
            "secondary_date_format".into(),
            Value::String(sd.format.clone()),
        );
        t.insert(
            "secondary_date_key".into(),
            Value::String(sd.meta_key.clone()),
        );
    }
    if let Some(locale) = inferred.amount_locale {
        // `Locale`'s variant names ARE the locale codes (`de_DE`, `en_US`),
        // so the Debug form round-trips through `Locale::from_str` /
        // `parse_amount_locale`. Pinned by `inferred_locale_round_trips`.
        t.insert("amount_locale".into(), Value::String(format!("{locale:?}")));
    }
    toml::to_string(&Value::Table(t)).map_err(|e| anyhow!("serializing inferred config: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::ImporterType;

    #[derive(Debug, Deserialize)]
    struct EntriesWrapper {
        importers: Vec<ImporterEntry>,
    }

    /// Regression for #1133: `amount_locale` / `amount_format` set in
    /// `importers.toml` were silently ignored — only the matching CLI flags
    /// (`--amount-locale` / `--amount-format`) applied them.
    /// The bare-table form the component's `importer.extract` parses keeps
    /// mappings in file order too, and the built config breaks length ties
    /// by it (#2423).
    #[test]
    fn mappings_keep_file_order_through_build() {
        let entry = ImporterEntry::from_toml_str(
            "name = \"t\"\n[mappings]\n\"zz\" = \"A:Z\"\n\"long one\" = \"A:L\"\n\"aa\" = \"A:A\"\n",
        )
        .unwrap();
        let keys: Vec<&str> = entry
            .mappings
            .iter()
            .map(|mapping| mapping.pattern.as_str())
            .collect();
        assert_eq!(keys, ["zz", "long one", "aa"]);
        let crate::config::ImporterType::Csv(csv) =
            build_config_from_entry(&entry).unwrap().importer_type;
        let patterns: Vec<&str> = csv.mappings.iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(patterns, ["long one", "zz", "aa"]);
    }

    #[test]
    fn test_mappings_match_only_the_selected_field_and_keep_one_order() {
        let entry = ImporterEntry::from_toml_str(
            r#"
name = "kites"
account = "Assets:Bank"
currency = "USD"
payee_column = "Payee"
use_merchant_dict = true
[mappings]
"beam" = "Expenses:Short"
"Moonbeam" = { account = "Expenses:Hobbies", field = "payee", mode = "exact" }
"workshop" = { account = "Expenses:Classes", field = "narration" }
"supplies" = "Expenses:Materials"
"zips" = "Expenses:Fasteners"
"Café" = { account = "Expenses:Dining", mode = "exact" }
"arts" = { account = "Expenses:Arts", field = "payee", mode = "exact" }
"Netflix" = { account = "Expenses:Custom", field = "any", mode = "contains" }
"#,
        )
        .unwrap();
        let config = build_config_from_entry(&entry).unwrap();
        let csv = "Date,Payee,Description,Amount
2026-01-01,MOONBEAM,other,-1
2026-01-02,,Moonbeam,-1
2026-01-03,Moonbeam Kites,other,-1
2026-01-04,Workshop,other,-1
2026-01-05,Supplies,kite workshop,-1
2026-01-06,Arts,zips,-1
2026-01-07,Arts,supplies,-1
2026-01-08,zips,CAFÉ,-1
2026-01-09,Netflix.com,other,-1
";
        let result = crate::csv_importer::CsvImporter
            .extract_string(csv, &config)
            .unwrap();
        let accounts: Vec<_> = result
            .directives
            .iter()
            .map(|directive| {
                let txn = directive.as_transaction().expect("expected transaction");
                txn.postings[1].account.as_str()
            })
            .collect();
        assert_eq!(
            accounts,
            [
                "Expenses:Hobbies",   // longer exact beats earlier substring
                "Expenses:Short",     // no payee, no fallback to narration for Moonbeam
                "Expenses:Short",     // payee is not an exact match
                "Expenses:Unknown",   // narration-only rule ignores payee
                "Expenses:Classes",   // equal lengths: structured first
                "Expenses:Fasteners", // equal lengths: plain first
                "Expenses:Materials", // exact does not outrank a longer key
                "Expenses:Dining",    // byte length, not character count; default field is any
                "Expenses:Custom",    // before the merchant dictionary
            ]
        );
    }

    #[test]
    fn test_directional_mappings_follow_inverted_sign_and_default_on_miss() {
        let entry = ImporterEntry::from_toml_str(
            r#"
name = "directions"
account = "Assets:Demo:Checking"
currency = "USD"
date_column = "Date"
payee_column = "Payee"
narration_column = "Description"
amount_column = "Amount"
invert_amounts = true
default_expense = "Expenses:Default"
default_income = "Income:Default"
[mappings]
"Juniper Supply" = { field = "payee", mode = "exact", outflow = "Expenses:Supplies", inflow = "Income:Refunds" }
"Morrow Transit" = { field = "payee", mode = "exact", outflow = "Expenses:Transit" }
"Cedar Kite" = { field = "payee", mode = "exact", inflow = "Income:Zero" }
"#,
        )
        .unwrap();
        let mut config = build_config_from_entry(&entry).unwrap();
        let ImporterType::Csv(csv_config) = &mut config.importer_type;
        csv_config.skip_zero_amounts = false;

        let csv = "Date,Payee,Description,Amount\n\
2026-01-01,Juniper Supply,Juniper Supply,12.00\n\
2026-01-02,Juniper Supply,Juniper Supply,-12.00\n\
2026-01-03,Morrow Transit,Morrow Transit,24.00\n\
2026-01-04,Morrow Transit,Morrow Transit,-24.00\n\
2026-01-05,Cedar Kite,Cedar Kite,0.00\n";
        let result = crate::csv_importer::CsvImporter
            .extract_string(csv, &config)
            .unwrap();
        let accounts: Vec<_> = result
            .directives
            .iter()
            .map(|directive| {
                directive
                    .as_transaction()
                    .expect("expected transaction")
                    .postings[1]
                    .account
                    .as_str()
            })
            .collect();
        assert_eq!(
            accounts,
            [
                "Expenses:Supplies", // positive source amount inverted to outflow
                "Income:Refunds",    // negative source amount inverted to inflow
                "Expenses:Transit",
                "Income:Default", // outflow-only match falls through to default
                "Income:Zero",    // zero follows the default's inflow branch
            ]
        );
    }

    #[test]
    fn test_legacy_mapping_strings_and_account_tables_still_match_both_directions() {
        let entry = ImporterEntry::from_toml_str(
            r#"
name = "legacy"
account = "Assets:Demo:Checking"
currency = "USD"
date_column = "Date"
payee_column = "Payee"
narration_column = "Description"
amount_column = "Amount"
[mappings]
"Juniper Supply" = "Expenses:LegacyString"
"Cedar Kite" = { account = "Expenses:LegacyTable" }
"#,
        )
        .unwrap();
        let config = build_config_from_entry(&entry).unwrap();
        let csv = "Date,Payee,Description,Amount\n\
2026-01-01,Juniper Supply,Juniper Supply,-12.00\n\
2026-01-02,Juniper Supply,Juniper Supply,12.00\n\
2026-01-03,Cedar Kite,Cedar Kite,-3.00\n\
2026-01-04,Cedar Kite,Cedar Kite,3.00\n";
        let result = crate::csv_importer::CsvImporter
            .extract_string(csv, &config)
            .unwrap();
        let accounts: Vec<_> = result
            .directives
            .iter()
            .map(|directive| {
                directive
                    .as_transaction()
                    .expect("expected transaction")
                    .postings[1]
                    .account
                    .as_str()
            })
            .collect();
        assert_eq!(
            accounts,
            [
                "Expenses:LegacyString",
                "Expenses:LegacyString",
                "Expenses:LegacyTable",
                "Expenses:LegacyTable",
            ]
        );
    }

    /// Contra account (second posting) of every transaction, in row order.
    fn contra_accounts(csv: &str, config: &crate::config::ImporterConfig) -> Vec<String> {
        crate::csv_importer::CsvImporter
            .extract_string(csv, config)
            .unwrap()
            .directives
            .iter()
            .map(|directive| {
                directive
                    .as_transaction()
                    .expect("expected transaction")
                    .postings[1]
                    .account
                    .to_string()
            })
            .collect()
    }

    const DIRECTION_CSV_PREFIX: &str = "name = \"d\"\naccount = \"Assets:Demo:Checking\"\ncurrency = \"USD\"\ndate_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\ndefault_expense = \"Expenses:Default\"\ndefault_income = \"Income:Default\"\n";

    #[test]
    fn test_one_directional_mapping_falls_through_to_later_rules_then_default() {
        let entry = ImporterEntry::from_toml_str(&format!(
            "{DIRECTION_CSV_PREFIX}[mappings]\n\"kite\" = {{ outflow = \"Expenses:First\" }}\n\"kit\" = \"Expenses:Later\"\n\"zzz\" = {{ inflow = \"Income:Never\" }}\n"
        ))
        .unwrap();
        let config = build_config_from_entry(&entry).unwrap();
        let csv = "Date,Description,Amount\n\
2026-01-01,kite,-1.00\n\
2026-01-02,kite,1.00\n\
2026-01-03,zzz,-1.00\n";
        assert_eq!(
            contra_accounts(csv, &config),
            [
                "Expenses:First",   // outflow rule matches the outflow row
                "Expenses:Later",   // outflow-only rule skipped; later both-way rule matches
                "Expenses:Default", // inflow-only rule skipped; no other rule; default
            ]
        );
    }

    #[test]
    fn test_mapping_direction_agrees_with_default_account_direction() {
        // `from_signed_amount` is the one sign rule: for each amount, the
        // mapping's chosen direction must equal the default account's.
        let with_mapping = ImporterEntry::from_toml_str(&format!(
            "{DIRECTION_CSV_PREFIX}[mappings]\n\"kite\" = {{ outflow = \"Expenses:Mapped\", inflow = \"Income:Mapped\" }}\n"
        ))
        .unwrap();
        let mut mapped = build_config_from_entry(&with_mapping).unwrap();
        let without_mapping = ImporterEntry::from_toml_str(DIRECTION_CSV_PREFIX).unwrap();
        let mut unmapped = build_config_from_entry(&without_mapping).unwrap();
        for config in [&mut mapped, &mut unmapped] {
            let ImporterType::Csv(csv) = &mut config.importer_type;
            csv.skip_zero_amounts = false;
        }
        let amounts = ["-1.00", "-0.00", "0.00", "0.01", "1.00"];
        let rows = |description: &str| {
            let mut csv = String::from("Date,Description,Amount\n");
            for amount in amounts {
                csv.push_str(&format!("2026-01-01,{description},{amount}\n"));
            }
            csv
        };
        let kind = |account: &String| account.split(':').next().unwrap().to_string();
        let mapped_kinds: Vec<_> = contra_accounts(&rows("kite"), &mapped)
            .iter()
            .map(kind)
            .collect();
        let default_kinds: Vec<_> = contra_accounts(&rows("other"), &unmapped)
            .iter()
            .map(kind)
            .collect();
        assert_eq!(mapped_kinds, default_kinds);
        assert_eq!(
            mapped_kinds,
            ["Expenses", "Income", "Income", "Income", "Income"]
        );
    }

    #[test]
    fn test_mappings_reject_unknown_options_and_missing_account() {
        for options in [
            r#"account = "Expenses:Art", direction = "out""#,
            r#"account = "Expenses:Art", field = "memo""#,
            r#"account = "Expenses:Art", mode = "regex""#,
            r#"field = "any""#,
            r#"account = "Expenses:Art", outflow = "Expenses:Out""#,
            r#"account = "Expenses:Art", inflow = "Income:In""#,
            r#"account = "Expenses:Art", outflow = "Expenses:Out", inflow = "Income:In""#,
            "outflow = 1",
            "inflow = 1",
            "account = 1",
        ] {
            let config =
                format!("[[importers]]\nname = \"t\"\n[importers.mappings]\nx = {{ {options} }}");
            assert!(
                toml::from_str::<EntriesWrapper>(&config).is_err(),
                "{options}"
            );
        }
    }

    #[test]
    fn test_mapping_errors_name_the_pattern_and_the_valid_options() {
        let message = |options: &str| {
            toml::from_str::<EntriesWrapper>(&format!(
                "[[importers]]\nname = \"t\"\n[importers.mappings]\nx = {{ {options} }}"
            ))
            .unwrap_err()
            .to_string()
        };
        let both = message(r#"account = "Expenses:Art", outflow = "Expenses:Out""#);
        assert!(
            both.contains(
                r#"mapping "x": `account` cannot be combined with `outflow` or `inflow`"#
            ),
            "{both}"
        );
        let none = message(r#"field = "any""#);
        assert!(
            none.contains(r#"mapping "x" must set `account`, `outflow`, or `inflow`"#),
            "{none}"
        );
        // An unknown key is named, with the valid keys.
        let key = message(r#"account = "Expenses:Art", direction = "out""#);
        assert!(key.contains(r#"mapping "x""#), "{key}");
        assert!(key.contains("`direction`"), "{key}");
        for valid in ["account", "outflow", "inflow", "field", "mode"] {
            assert!(key.contains(valid), "{valid} missing: {key}");
        }
        // An unknown value is named, with the valid values.
        let value = message(r#"account = "Expenses:Art", field = "memo""#);
        assert!(value.contains("memo"), "{value}");
        for valid in ["any", "payee", "narration"] {
            assert!(value.contains(valid), "{valid} missing: {value}");
        }
    }

    /// A bad entry is reported at its own line, not at the table header.
    #[test]
    fn test_mapping_error_points_at_the_entry_line() {
        let config = "[[importers]]\nname = \"t\"\n[importers.mappings]\n\
                      ok = \"Expenses:Ok\"\n\
                      bad = { account = \"Expenses:Art\", outflow = \"Expenses:Out\" }\n";
        let err = toml::from_str::<EntriesWrapper>(config)
            .unwrap_err()
            .to_string();
        assert!(err.contains("line 5"), "{err}");
        assert!(err.contains(r#"mapping "bad""#), "{err}");
    }

    /// File order must survive every TOML spelling of the table, in an
    /// `[[importers]]` array with several entries as the CLI loads it.
    #[test]
    fn mappings_keep_file_order_in_every_toml_spelling() {
        #[derive(Deserialize)]
        struct File {
            importers: Vec<ImporterEntry>,
        }
        let keys = |e: &ImporterEntry| -> Vec<String> {
            e.mappings
                .iter()
                .map(|mapping| mapping.pattern.clone())
                .collect()
        };
        let text = r#"
[[importers]]
name = "subtable"
[importers.mappings]
"zz" = "A:Z"
'mm literal' = "A:M"
aa = "A:A"

[[importers]]
name = "inline"
mappings = { "zz" = "A:Z", "mm" = "A:M", "aa" = "A:A" }

[[importers]]
name = "dotted"
mappings."zz" = "A:Z"
mappings.mm = "A:M"
mappings."a a" = "A:A"

[[importers]]
name = "unicode"
[importers.mappings]
"ü" = "A:U"
"é" = "A:E"
"a" = "A:A"
"#;
        let file: File = toml::from_str(text).unwrap();
        assert_eq!(keys(&file.importers[0]), ["zz", "mm literal", "aa"]);
        assert_eq!(keys(&file.importers[1]), ["zz", "mm", "aa"]);
        assert_eq!(keys(&file.importers[2]), ["zz", "mm", "a a"]);
        assert_eq!(keys(&file.importers[3]), ["ü", "é", "a"]);

        // An empty table, and an entry without one, are both empty.
        let file: File = toml::from_str(
            "[[importers]]\nname = \"a\"\nmappings = {}\n[[importers]]\nname = \"b\"\n",
        )
        .unwrap();
        assert!(file.importers[0].mappings.is_empty());
        assert!(file.importers[1].mappings.is_empty());

        // A non-string account is still an error, not a silent skip.
        assert!(
            toml::from_str::<File>("[[importers]]\nname = \"a\"\n[importers.mappings]\nx = 1\n")
                .is_err()
        );
    }

    #[test]
    fn entry_format_defaults_to_csv_and_reads_ofx() {
        let csv: ImporterEntry = toml::from_str("name = \"a\"").unwrap();
        assert_eq!(csv.entry_format().unwrap(), EntryFormat::Csv);

        let explicit: ImporterEntry = toml::from_str("name = \"a\"\ntype = \"csv\"").unwrap();
        assert_eq!(explicit.entry_format().unwrap(), EntryFormat::Csv);

        for t in ["ofx", "qfx"] {
            let e: ImporterEntry =
                toml::from_str(&format!("name = \"a\"\ntype = \"{t}\"")).unwrap();
            assert_eq!(e.entry_format().unwrap(), EntryFormat::Ofx, "type = {t}");
        }
    }

    /// Copilot review on #2261: validating only at dispatch left the other
    /// consumer — the component's importer interface, which calls
    /// `build_config_from_entry` directly — accepting and ignoring a bad type.
    #[test]
    fn build_config_from_entry_also_rejects_an_unknown_type() {
        let entry: ImporterEntry = toml::from_str("name = \"a\"\ntype = \"nonsense\"").unwrap();
        let err = build_config_from_entry(&entry).unwrap_err().to_string();
        assert!(err.contains("unknown type 'nonsense'"), "got: {err}");
    }

    /// `named_columns` lists what the entry names by header, in key order,
    /// and leaves out index columns (including a numeric string, which
    /// extraction reads as an index too) and columns left to the defaults.
    #[test]
    fn named_columns_lists_only_columns_named_by_header() {
        let entry: ImporterEntry = toml::from_str(
            "name = \"a\"\namount_column = \"Amount (GBP)\"\ndate_column = 0\n\
             payee_column = \"3\"\ndebit_column = \"Out\"\nsecondary_date_column = \"Value Date\"",
        )
        .unwrap();
        assert_eq!(
            entry.named_columns().unwrap(),
            [
                ("amount_column", "Amount (GBP)".to_string()),
                ("debit_column", "Out".to_string()),
                ("secondary_date_column", "Value Date".to_string()),
            ]
        );
        let bare: ImporterEntry = toml::from_str("name = \"b\"").unwrap();
        assert_eq!(
            bare.named_columns().unwrap(),
            [] as [(&str, std::string::String); 0]
        );
    }

    /// An `ofx` entry is not rejected there: account/currency still apply.
    #[test]
    fn build_config_from_entry_accepts_an_ofx_entry() {
        let entry: ImporterEntry = toml::from_str(
            "name = \"a\"\ntype = \"ofx\"\naccount = \"Liabilities:Card\"\ncurrency = \"EUR\"",
        )
        .unwrap();
        let cfg = build_config_from_entry(&entry).expect("ofx entries build a config");
        assert_eq!(cfg.account, "Liabilities:Card");
        assert_eq!(cfg.currency.as_deref(), Some("EUR"));
    }

    /// An unrecognized `type` must not quietly mean CSV — that is the failure
    /// this field exists to end (#2260).
    #[test]
    fn entry_format_rejects_an_unknown_type() {
        let e: ImporterEntry = toml::from_str("name = \"a\"\ntype = \"nonsense\"").unwrap();
        let err = e.entry_format().unwrap_err().to_string();
        assert!(err.contains("unknown type 'nonsense'"), "got: {err}");
        assert!(err.contains('a'), "the error should name the entry: {err}");
    }

    /// Before #2260 `type = "ofx"` parsed fine and did nothing, and so did any
    /// typo. Unknown keys are now an error.
    #[test]
    fn unknown_keys_are_rejected() {
        let err = toml::from_str::<ImporterEntry>("name = \"a\"\ntotally_bogus = 1")
            .unwrap_err()
            .to_string();
        assert!(err.contains("totally_bogus"), "got: {err}");
    }

    #[test]
    fn build_config_from_entry_applies_amount_locale_and_format() {
        let src = r##"
[[importers]]
name = "de-locale"
account = "Assets:Bank"
amount_locale = "de_DE"

[[importers]]
name = "de-format"
account = "Assets:Bank"
amount_locale = "de_DE"
amount_format = "#,##0.00"
"##;
        let file: EntriesWrapper = toml::from_str(src).expect("toml parses");

        // amount_locale: in de_DE the comma is the decimal separator, so
        // "21,12" reads as 21.12 (the #1133 bug read it as 2112).
        let cfg = build_config_from_entry(&file.importers[0]).expect("config builds");
        let ImporterType::Csv(csv) = &cfg.importer_type;
        let fmt = csv.compile_amount_format().expect("format compiles");
        assert_eq!(
            fmt.parse("21,12").expect("amount parses").to_string(),
            "21.12"
        );

        // amount_format also flows through from the toml entry.
        let cfg = build_config_from_entry(&file.importers[1]).expect("config builds");
        let ImporterType::Csv(csv) = &cfg.importer_type;
        assert_eq!(csv.amount_format.as_deref(), Some("#,##0.00"));
        // In a pattern `,` is a grouping place and `.` the decimal place
        // whatever the locale; de_DE supplies `.` and `,` for them.
        let fmt = csv.compile_amount_format().expect("format compiles");
        assert_eq!(
            fmt.parse("1.234,56").expect("amount parses").to_string(),
            "1234.56"
        );
    }

    /// The component's config shape: one bare TOML table, no `[[importers]]`.
    #[test]
    fn entry_parses_from_bare_table() {
        let entry = ImporterEntry::from_toml_str(
            r#"
name = "bank"
account = "Assets:Bank"
date_column = "Date"
amount_column = 2
"#,
        )
        .expect("bare table parses");
        assert_eq!(entry.name, "bank");
        // Numeric columns survive as indices.
        assert_eq!(
            parse_column_value(entry.amount_column.as_ref().expect("set")),
            Some("2".to_string())
        );
        build_config_from_entry(&entry).expect("config builds");
    }

    #[test]
    fn preprocess_parses_as_argv() {
        let entry = ImporterEntry::from_toml_str(
            "name = \"pdf\"\npreprocess = [\"pdftotext\", \"-layout\", \"{input}\", \"-\"]",
        )
        .expect("parses");
        assert_eq!(
            entry.preprocess.as_deref(),
            Some(
                &[
                    "pdftotext".to_string(),
                    "-layout".into(),
                    "{input}".into(),
                    "-".into()
                ][..]
            )
        );
    }

    #[test]
    fn entry_without_name_is_rejected() {
        assert!(ImporterEntry::from_toml_str("account = \"Assets:Bank\"").is_err());
    }

    /// Inference output round-trips: serialize → parse → build a config.
    #[test]
    fn inferred_entry_toml_round_trips() {
        let content =
            "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n2026-07-02,Salary,2500.00\n";
        let inferred = crate::csv_inference::infer_csv_config(content).expect("inferable");
        let toml_str = entry_toml_from_inferred("inferred", &inferred).expect("serializes");
        let entry = ImporterEntry::from_toml_str(&toml_str).expect("round-trips");
        assert_eq!(entry.name, "inferred");
        build_config_from_entry(&entry).expect("config builds");
    }

    /// A mistyped column value is an error, not a silent fallback to the
    /// default column.
    #[test]
    fn wrong_column_type_is_rejected() {
        let entry = ImporterEntry::from_toml_str(
            "name = \"bad\"\naccount = \"Assets:Bank\"\namount_column = 2.0",
        )
        .expect("parses as TOML");
        let err = build_config_from_entry(&entry).expect_err("must reject");
        assert!(err.to_string().contains("amount_column"), "{err}");
    }

    /// Drift guard: the TOML round-trip path (`entry_toml_from_inferred` →
    /// `build_config_from_entry`) must agree with the canonical direct
    /// mapping (`InferredCsvConfig::to_csv_config`) on the same inference.
    #[test]
    fn inferred_toml_path_matches_to_csv_config() {
        let content = "Booking Date,Value Date,Description,Amount\n\
                       2026-07-01,2026-07-02,Coffee,-4.50\n\
                       2026-07-03,2026-07-04,Salary,2500.00\n";
        let inferred = crate::csv_inference::infer_csv_config(content).expect("inferable");
        let direct = inferred.to_csv_config();

        let toml_str = entry_toml_from_inferred("x", &inferred).expect("serializes");
        let entry = ImporterEntry::from_toml_str(&toml_str).expect("round-trips");
        let via_toml = build_config_from_entry(&entry).expect("config builds");
        let ImporterType::Csv(via_toml) = &via_toml.importer_type;

        assert_eq!(
            format!("{:?}", via_toml.date_column),
            format!("{:?}", direct.date_column)
        );
        assert_eq!(via_toml.date_format, direct.date_format);
        assert_eq!(
            format!("{:?}", via_toml.amount_column),
            format!("{:?}", direct.amount_column)
        );
        assert_eq!(
            format!("{:?}", via_toml.narration_column),
            format!("{:?}", direct.narration_column)
        );
        assert_eq!(via_toml.delimiter, direct.delimiter);
        assert_eq!(via_toml.has_header, direct.has_header);
        assert_eq!(
            format!("{:?}", via_toml.secondary_date),
            format!("{:?}", direct.secondary_date),
            "secondary date must survive the TOML round trip"
        );
    }

    /// The invariant `entry_toml_from_inferred`'s Name-only secondary-date
    /// match relies on: inference never emits an Index secondary column.
    #[test]
    fn inferred_secondary_date_is_always_named() {
        let content = "Booking Date,Value Date,Description,Amount\n\
                       2026-07-01,2026-07-02,Coffee,-4.50\n";
        let inferred = crate::csv_inference::infer_csv_config(content).expect("inferable");
        if let Some(sd) = inferred.secondary_date {
            assert!(matches!(sd.column, crate::config::ColumnSpec::Name(_)));
        }
    }

    /// The Debug form of `Locale` is the locale code and parses back —
    /// the contract `entry_toml_from_inferred` relies on.
    #[test]
    fn inferred_locale_round_trips() {
        let locale = parse_amount_locale("de_DE").expect("valid locale");
        assert_eq!(
            parse_amount_locale(&format!("{locale:?}")).expect("round-trips"),
            locale
        );
    }
}
