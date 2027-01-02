//! Configuration for importers.

use anyhow::{Context, Result};
use format_num_pattern::{CurrencySym, Locale, NumberFormat, NumberSymbols, fmt_to, parse_fmt};
use rust_decimal::Decimal;
use rustledger_ops::categorize::RuleField;
use std::{fmt::Display, ops::Neg};

/// Configuration for an importer.
///
/// Carries the common config (target account, currency) plus a
/// format-specific carrier in `importer_type`. Format-specific
/// configuration (CSV column mappings, amount parser locale, etc.)
/// lives inside `importer_type` so the parent struct stays minimal.
#[derive(Debug, Clone)]
pub struct ImporterConfig {
    /// The target account for imported transactions.
    pub account: String,
    /// The currency for amounts (if not specified in the file).
    pub currency: Option<String>,
    /// The importer type and its specific configuration.
    pub importer_type: ImporterType,
}

/// Type of importer with its specific configuration.
///
/// `ImporterType` carries *format-specific* configuration. OFX/QFX
/// extraction doesn't need any format-specific config beyond what's
/// already in [`ImporterConfig`] (target account, currency), so OFX
/// has no variant here — it's identified by `Importer::identify` on
/// path extension and dispatched via the trait. If OFX ever grows
/// format-specific knobs (e.g., balance-assertion emission), add an
/// `Ofx(OfxConfig)` variant.
#[derive(Debug, Clone)]
pub enum ImporterType {
    /// CSV file importer.
    Csv(CsvConfig),
}

/// How a case-insensitive account mapping compares its pattern.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(
    feature = "toml-config",
    derive(serde::Deserialize),
    serde(rename_all = "lowercase")
)]
pub enum MappingMode {
    /// Match anywhere in the field.
    #[default]
    Contains,
    /// Match the whole field.
    Exact,
}

/// A CSV account mapping with explicit matching options.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccountMapping {
    /// Text to match against the configured field(s).
    pub pattern: String,
    /// Account for negative signed amounts (money out), if configured.
    pub outflow: Option<String>,
    /// Account for non-negative signed amounts (money in, including zero), if configured.
    pub inflow: Option<String>,
    /// Which source text to match.
    pub field: RuleField,
    /// How to match the pattern.
    pub mode: MappingMode,
}

/// Configuration specific to CSV imports.
#[derive(Debug, Clone)]
pub struct CsvConfig {
    /// The column name or index for the date.
    pub date_column: ColumnSpec,
    /// The date format (strftime-style).
    pub date_format: String,
    /// The column name or index for the narration/description.
    pub narration_column: Option<ColumnSpec>,
    /// The column name or index for the payee.
    pub payee_column: Option<ColumnSpec>,
    /// The column name or index for the amount.
    pub amount_column: Option<ColumnSpec>,
    /// The column name or index for a per-row currency code. When set, each
    /// row's currency is read from this column (falling back to the config
    /// default currency / USD when the cell is blank).
    pub currency_column: Option<ColumnSpec>,
    /// Amount locale, see <https://docs.rs/format_num_pattern/latest/format_num_pattern/index.html>
    pub amount_locale: Option<Locale>,
    /// Amount format, see <https://docs.rs/format_num_pattern/latest/format_num_pattern/index.html>
    pub amount_format: Option<String>,
    /// The column name or index for debit amounts (if separate from credit).
    pub debit_column: Option<ColumnSpec>,
    /// The column name or index for credit amounts (if separate from debit).
    pub credit_column: Option<ColumnSpec>,
    /// Whether the CSV has a header row.
    pub has_header: bool,
    /// The field delimiter.
    pub delimiter: char,
    /// Number of rows to skip at the beginning.
    pub skip_rows: usize,
    /// Whether to invert the sign of amounts.
    pub invert_sign: bool,
    /// Default expense account for unmatched negative-amount (money out) transactions.
    /// Defaults to "Expenses:Unknown".
    pub default_expense: Option<String>,
    /// Default income account for unmatched positive-amount (money in) transactions.
    /// Defaults to "Income:Unknown".
    pub default_income: Option<String>,
    /// Account mappings: pattern → account name, for both signed directions.
    /// Patterns are matched case-insensitively against payee and narration fields.
    /// First match wins.
    pub mappings: Vec<(String, String)>,
    /// Field- or direction-aware mappings, tried in order before `mappings`.
    /// TOML puts every entry here when any mapping uses a non-default field,
    /// mode, or direction, preserving their relative order.
    pub mapping_rules: Vec<AccountMapping>,
    /// Regex-based account mappings: pattern → account name.
    /// Patterns are compiled as case-insensitive regexes.
    pub regex_mappings: Vec<(String, String)>,
    /// Whether to use the built-in merchant dictionary as a fallback.
    /// The dictionary provides common merchant patterns at low priority.
    pub use_merchant_dict: bool,
    /// Whether to drop rows whose amount parses to exactly zero. Defaults to
    /// true for back-compat: most banks emit zero-amount rows for status
    /// markers and importing them as transactions adds noise. Set false to
    /// preserve every source row (matches the user's expectation when
    /// auditing migrated data — see issue #972).
    pub skip_zero_amounts: bool,
    /// A second date column to preserve as metadata (e.g. when a statement has
    /// both a posted/booking date and a value date). The primary `date_column`
    /// stays the directive date; this column's value is attached as metadata so
    /// it isn't silently discarded (#1623).
    pub secondary_date: Option<SecondaryDate>,
    /// The column holding a source-assigned transaction id (e.g. a bank's
    /// "Transaction ID"). When set, each row's id becomes a `^csv-<id>` link,
    /// which `extract --existing` treats as identity when deduplicating
    /// (#2387). A blank cell adds no link.
    pub transaction_id_column: Option<ColumnSpec>,
    /// The IANA time zone (`Europe/Berlin`) the importer works in (#3472).
    ///
    /// A date-time cell with no offset is read as local time in this zone,
    /// and the zone is the one a cell with an offset is dated in: the entry's
    /// date is the date of the instant there. Without it a cell that carries
    /// an offset is dated as written, and one that does not keeps its date
    /// only (reported as `TIME_OMITTED`): the importer never guesses an
    /// offset, UTC or the machine's zone.
    pub time_zone: Option<String>,
    /// Metadata key the date column's time is stored under (default `time`).
    /// The secondary date column's time goes under `<its key>_time`.
    pub time_key: Option<String>,
}

/// A secondary date column preserved as directive metadata.
///
/// For example a value date alongside the booking date. The importer reads
/// `column` with `format` and attaches the parsed date under `meta_key` on the
/// imported transaction.
#[derive(Debug, Clone)]
pub struct SecondaryDate {
    /// The CSV column holding the secondary date.
    pub column: ColumnSpec,
    /// strftime-style format used to parse the column.
    pub format: String,
    /// Metadata key the parsed date is stored under (derived from the column
    /// header, e.g. `value_date`).
    pub meta_key: String,
}

impl Default for CsvConfig {
    fn default() -> Self {
        Self {
            date_column: ColumnSpec::Name("Date".to_string()),
            date_format: "%Y-%m-%d".to_string(),
            narration_column: Some(ColumnSpec::Name("Description".to_string())),
            payee_column: None,
            amount_column: Some(ColumnSpec::Name("Amount".to_string())),
            currency_column: None,
            amount_locale: Some(Locale::POSIX),
            amount_format: None,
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
        }
    }
}

impl CsvConfig {
    /// Compile the user's `amount_format` pattern and `amount_locale`
    /// into a runtime [`AmountFormat`] suitable for `AmountFormat::parse`.
    ///
    /// CSV parsing is locale- and format-sensitive (`"1.234,56"` vs
    /// `"1,234.56"` etc.); this builds the parser from the user's
    /// declarative inputs. Compile once per extract call, not per row.
    ///
    /// # Errors
    ///
    /// Returns an error if `amount_format` is set to an invalid pattern.
    pub fn compile_amount_format(&self) -> Result<AmountFormat> {
        Ok(match (&self.amount_format, &self.amount_locale) {
            (None, None) => AmountFormat::Symbols(NumberSymbols::monetary(Locale::POSIX)),
            (None, Some(locale)) => AmountFormat::Symbols(NumberSymbols::monetary(*locale)),
            (Some(fmt), None) => AmountFormat::Format(
                NumberFormat::news(fmt, PATTERN_DEFAULT_SYMBOLS)
                    .with_context(|| format!("invalid amount_format {fmt:?}"))?,
            ),
            (Some(fmt), Some(locale)) => AmountFormat::Format(
                NumberFormat::news(fmt, pattern_symbols(*locale))
                    .with_context(|| format!("invalid amount_format {fmt:?}"))?,
            ),
        })
    }
}

/// A metadata key a time is stored under, and what keeps a row from using
/// it, if anything, so the row can say why its time was left out.
#[derive(Debug)]
pub(crate) struct TimeKey {
    pub(crate) key: String,
    pub(crate) problem: Option<String>,
}

impl TimeKey {
    fn new(key: String) -> Self {
        let problem = if !is_meta_key(&key) {
            Some("is not a metadata key".to_string())
        } else if RESERVED_META_KEYS.contains(&key.as_str()) {
            Some("is a key the loader or the import pipeline writes itself".to_string())
        } else {
            None
        };
        Self { key, problem }
    }
}

/// The time settings of a [`CsvConfig`], checked and compiled once per
/// extract call (#3472).
#[derive(Debug)]
pub(crate) struct TimeSettings {
    pub(crate) zone: Option<jiff::tz::TimeZone>,
    /// Where the date column's time goes.
    pub(crate) time_key: TimeKey,
    /// Where the secondary date column's time goes, when there is one.
    pub(crate) secondary_time_key: Option<TimeKey>,
}

/// Keys the loader and the import pipeline write themselves.
const RESERVED_META_KEYS: [&str; 3] = ["filename", "lineno", "import-reconcile"];

/// Whether the Beancount lexer reads `key` as a metadata key.
fn is_meta_key(key: &str) -> bool {
    use rustledger_parser::logos_lexer::{Token, tokenize};
    let source = format!("{key}:");
    matches!(tokenize(&source).as_slice(), [(Token::MetaKey(k), _)] if *k == source)
}

/// Whether `format` reads a time of day: the `rfc3339` sentinel always does,
/// a `strftime` format when it has an hour or a composite time directive.
pub(crate) fn format_carries_time(format: &str) -> bool {
    if format == "rfc3339" {
        return true;
    }
    let mut chars = format.chars();
    while let Some(c) = chars.next() {
        if c == '%' {
            let conversion = chars
                .by_ref()
                .find(|c| !matches!(c, '-' | '_' | '^' | '#' | ':' | '.' | '0'..='9'));
            if matches!(
                conversion,
                Some('H' | 'I' | 'k' | 'l' | 'T' | 'R' | 'X' | 'c' | 'r')
            ) {
                return true;
            }
        }
    }
    false
}

/// The one check behind [`CsvConfig::delimiter_byte`] and
/// [`CsvConfig::delimiter_from_setting`]: exactly one ASCII character.
fn delimiter_setting_byte(setting: &str) -> Result<u8> {
    let mut chars = setting.chars();
    let (Some(c), None) = (chars.next(), chars.next()) else {
        anyhow::bail!(
            "invalid delimiter {setting:?}: the CSV reader splits on one ASCII character, \
             and {setting:?} is {} characters",
            setting.chars().count()
        );
    };
    u8::try_from(c).ok().filter(u8::is_ascii).with_context(|| {
        format!(
            "invalid delimiter {c:?}: the CSV reader splits on one ASCII character, \
             and {c:?} is not one (U+{:04X})",
            u32::from(c)
        )
    })
}

impl CsvConfig {
    /// The delimiter as the one byte the CSV reader splits on.
    ///
    /// The reader takes a byte, so only an ASCII character can be one. A
    /// wider one was cast `as u8` and silently became another character:
    /// `§` (U+00A7) split on byte `0xA7`, a UTF-8 continuation byte, and
    /// `€` on `0xAC` (#3626). The check is [`CsvConfig::delimiter_from_setting`]'s.
    ///
    /// # Errors
    ///
    /// Returns an error if the delimiter is not an ASCII character.
    pub fn delimiter_byte(&self) -> Result<u8> {
        delimiter_setting_byte(self.delimiter.encode_utf8(&mut [0; 4]))
    }

    /// Read a `delimiter` setting written as a string (`importers.toml`).
    ///
    /// It must be exactly one ASCII character, as [`CsvConfig::delimiter_byte`]
    /// requires. A longer one (`";;"`) used to be cut to its first character
    /// without a word, and an empty one fell back to `,`.
    ///
    /// # Errors
    ///
    /// Returns an error naming the setting if it is empty, longer than one
    /// character, or not ASCII.
    pub fn delimiter_from_setting(setting: &str) -> Result<char> {
        delimiter_setting_byte(setting).map(char::from)
    }

    /// Check `time_zone` and `time_key`, and compile the zone.
    ///
    /// An explicit `time_key` that is not a metadata key fails here. So does
    /// one that provably collides: the date column reads a time, and the key
    /// is one the pipeline writes itself, the secondary date's, or the
    /// secondary time's when that column reads a time too. Everything else is
    /// decided row by row: a time whose key is taken is left out with a
    /// `TIME_OMITTED` diagnostic and the row is kept, so a configuration that
    /// worked before (`secondary_date_column = "Time"` stores a date under
    /// `time`) keeps working.
    ///
    /// # Errors
    ///
    /// Returns an error if `time_zone` is not an IANA zone name this build
    /// can load, or if `time_key` is not usable as above.
    pub(crate) fn compile_time(&self) -> Result<TimeSettings> {
        let zone = self
            .time_zone
            .as_deref()
            .map(|name| {
                jiff::tz::TimeZone::get(name)
                    .with_context(|| format!("invalid time_zone {name:?}: not an IANA zone name"))
            })
            .transpose()?;
        let time_key = TimeKey::new(self.time_key.as_deref().unwrap_or("time").to_string());
        let secondary_time_key = self
            .secondary_date
            .as_ref()
            .map(|sd| TimeKey::new(format!("{}_time", sd.meta_key)));
        if let Some(key) = self.time_key.as_deref() {
            anyhow::ensure!(
                is_meta_key(key),
                "time_key {key:?} is not a metadata key: a lowercase letter, then letters, \
                 digits, `-` or `_`, two characters at least"
            );
            if format_carries_time(&self.date_format) {
                anyhow::ensure!(
                    time_key.problem.is_none(),
                    "time_key {key:?} {}",
                    time_key.problem.as_deref().unwrap_or_default()
                );
                if let Some(sd) = &self.secondary_date {
                    let secondary_time = secondary_time_key
                        .as_ref()
                        .filter(|_| format_carries_time(&sd.format));
                    anyhow::ensure!(
                        key != sd.meta_key && secondary_time.is_none_or(|s| s.key != key),
                        "time_key {key:?} is also a key the secondary date column \
                         (secondary_date_key {:?}) writes, so one would overwrite the \
                         other; give them different keys",
                        sd.meta_key
                    );
                }
            }
        }
        Ok(TimeSettings {
            zone,
            time_key,
            secondary_time_key,
        })
    }
}

/// The symbols an `amount_format` pattern is read with when no
/// `amount_locale` is set: `.` decimal point, `,` grouping, `$` currency.
///
/// Spelled out rather than taken from `NumberSymbols::default()`: that
/// default became `monetary(Locale::POSIX)` (no grouping, no currency
/// symbol) in `format_num_pattern` 1.0, which would stop `#,##0.00` from
/// reading `1,234.56` (#3295).
const PATTERN_DEFAULT_SYMBOLS: NumberSymbols = NumberSymbols {
    decimal_sep: '.',
    decimal_grp: Some(','),
    negative_sym: '-',
    positive_sym: ' ',
    exponent_upper_sym: 'E',
    exponent_lower_sym: 'e',
    currency_sym: CurrencySym::new("$"),
};

/// The symbols an `amount_format` pattern is read with under `locale`.
///
/// A `,` in a pattern is a grouping place. A locale with no monetary
/// grouping separator (POSIX — the importer's default — `ar_SA`, `kab_DZ`)
/// reads it as `,`. `format_num_pattern` 0.9 accepted *any* character there,
/// so `0.01` under `#,##0.00` read as `1`; 1.0 skips the place, which would
/// reject `1,234.56` outright (#3295).
fn pattern_symbols(locale: Locale) -> NumberSymbols {
    let mut sym = NumberSymbols::monetary(locale);
    if sym.decimal_grp.is_none() {
        sym.decimal_grp = Some(',');
    }
    sym
}

/// Specification for a column in the source file.
#[derive(Debug, Clone)]
pub enum ColumnSpec {
    /// Column specified by name (from header).
    Name(String),
    /// Column specified by zero-based index.
    Index(usize),
}

/// Localized/custom amount parsing
#[derive(Debug, Clone)]
pub enum AmountFormat {
    /// Override only symbols.
    Symbols(NumberSymbols),
    /// Override format.
    Format(NumberFormat),
}

// Do not replace with `format_num_pattern::parse_sym` (`core::parse_sym` before 1.0): its `clean_num` strips post-decimal
// leading zeros, so "0.00" fails and "0.01" silently parses as 0.1. See issue #972.
//
// A strict reader (#3459): an amount cell is, in order, an optional sign and
// currency symbol, the number, and an optional currency symbol and sign
// (whitespace anywhere between them), or that inside parentheses for a
// negative. Anything else is an error, never dropped: dropping characters it
// did not recognize read the decimal-comma `"12,34"` as 1234 and `1x2` as 12.
//
// - At most one sign: `-`, U+2212, the locale's minus or `+`, leading or
//   trailing. Parentheses (and a `DR`/`CR` marker, see `AmountFormat::parse`)
//   are a sign too, so `(-3)` is refused rather than read as 3.
// - Grouping separators (the locale's, `,` for a locale without one, any
//   space for a locale that groups with a space, either apostrophe for one
//   that groups with an apostrophe) only between digits of the integer
//   part, in groups of three after the first (one to three digits), or the
//   Indian lakh grouping (`1,23,456`: groups of two, then three).
// - At most one currency symbol: the locale's own, a common symbol (`$`,
//   `€`, `CHF`, ...; see `CURRENCY_SYMBOLS`), or a three-letter ISO 4217
//   style code (`USD`, `XDR`).
// - Exact: a number `Decimal` cannot hold (more than 28 decimal places, or
//   out of range) is refused rather than rounded.
fn parse_with_symbols(cell: &str, sym: &NumberSymbols) -> Result<Decimal> {
    let cell = cell.trim();
    let (inner, parens) = match cell.strip_prefix('(').and_then(|c| c.strip_suffix(')')) {
        Some(inner) => (inner, true),
        None => (cell, false),
    };
    let chars: Vec<char> = inner.chars().collect();
    let mut i = 0;
    let mut negative = parens;
    let mut signed = parens;
    let mut currency = false;

    // An optional sign and currency symbol, in either order, before and after
    // the number.
    let mut affixes = |i: &mut usize| -> Result<()> {
        loop {
            while chars.get(*i).is_some_and(|c| c.is_whitespace()) {
                *i += 1;
            }
            let Some(&c) = chars.get(*i) else {
                return Ok(());
            };
            if is_minus(c, sym) || c == '+' {
                if signed {
                    anyhow::bail!("more than one sign");
                }
                signed = true;
                negative = is_minus(c, sym);
                *i += 1;
            } else if let Some(len) = currency_symbol_len(&chars[*i..], sym) {
                if currency {
                    anyhow::bail!("more than one currency symbol");
                }
                currency = true;
                *i += len;
            } else {
                return Ok(());
            }
        }
    };

    affixes(&mut i)?;

    // The integer part, its digit groups as written.
    let mut groups: Vec<usize> = vec![0];
    let mut digits = String::new();
    while let Some(&c) = chars.get(i) {
        let last = groups.len() - 1;
        if c.is_ascii_digit() {
            digits.push(c);
            groups[last] += 1;
        } else if groups[last] > 0
            && is_group_separator(c, sym)
            && chars.get(i + 1).is_some_and(char::is_ascii_digit)
        {
            groups.push(0);
        } else {
            break;
        }
        i += 1;
    }
    let int_digits = digits.len();
    if groups.len() > 1 && !well_grouped(&groups) {
        anyhow::bail!(
            "digit grouping is not in groups of three (a decimal separator other \
             than {:?}? set amount_locale)",
            sym.decimal_sep
        );
    }
    let mut scale = 0usize;
    if chars.get(i) == Some(&sym.decimal_sep) {
        i += 1;
        digits.push('.');
        while let Some(&c) = chars.get(i).filter(|c| c.is_ascii_digit()) {
            digits.push(c);
            scale += 1;
            i += 1;
        }
    }
    if int_digits + scale == 0 {
        match chars.get(i) {
            Some(c) => anyhow::bail!("unexpected character {c:?}"),
            None => anyhow::bail!("no digits"),
        }
    }
    let mut exponent: i64 = 0;
    if chars
        .get(i)
        .is_some_and(|&c| c == sym.exponent_lower_sym || c == sym.exponent_upper_sym)
    {
        // An exponent only when digits follow (`1e3`, `1E-2`); otherwise the
        // letter starts a currency code (`5EUR`).
        let mut j = i + 1;
        let exp_negative = matches!(chars.get(j), Some('-' | '\u{2212}'));
        if matches!(chars.get(j), Some('-' | '+' | '\u{2212}')) {
            j += 1;
        }
        let start = j;
        while chars.get(j).is_some_and(char::is_ascii_digit) {
            j += 1;
        }
        if j > start {
            let text: String = chars[start..j].iter().collect();
            let magnitude: i64 = text
                .parse()
                .ok()
                .filter(|e| *e <= 28 + 29)
                .context("exponent out of range")?;
            exponent = if exp_negative { -magnitude } else { magnitude };
            i = j;
        }
    }

    affixes(&mut i)?;
    if let Some(c) = chars.get(i) {
        anyhow::bail!("unexpected character {c:?}");
    }

    // Trailing zeros past what `Decimal` holds do not change the value.
    if scale > 28 {
        let trimmed = digits.trim_end_matches('0');
        let keep = trimmed.len().max(digits.len() - (scale - 28));
        digits.truncate(keep);
    }
    let mut value = Decimal::from_str_exact(&digits)
        .map_err(|e| anyhow::anyhow!("not exactly representable: {e}"))?;
    if exponent < 0 {
        let scale = value.scale() + u32::try_from(-exponent).unwrap_or(u32::MAX);
        value
            .set_scale(scale)
            .map_err(|_| anyhow::anyhow!("not exactly representable: too many decimal places"))?;
    } else {
        for _ in 0..exponent {
            value = value
                .checked_mul(Decimal::TEN)
                .context("not exactly representable: out of range")?;
        }
    }
    Ok(if negative { value.neg() } else { value })
}

/// Common currency symbols an amount cell may carry beside its number,
/// longest first so `US$` is not read as `US` and `$`. The locale's own
/// symbol and three-letter codes are recognized as well
/// (`currency_symbol_len`).
const CURRENCY_SYMBOLS: &[&str] = &[
    "US$", "NZ$", "HK$", "R$", "A$", "C$", "S$", "kr.", "Fr.", "kr", "zł", "Kč", "Ft", "$", "€",
    "£", "¥", "￥", "₹", "₩", "₽", "₺", "₪", "฿", "₫", "₴", "₦", "₱", "¢", "₡", "₲", "₵", "₸", "₼",
    "₾", "₿", "元", "円",
];

/// The length in chars of the currency symbol `chars` starts with, if any.
fn currency_symbol_len(chars: &[char], sym: &NumberSymbols) -> Option<usize> {
    let starts_with = |s: &str| {
        let n = s.chars().count();
        (n > 0 && chars.len() >= n && chars.iter().take(n).copied().eq(s.chars())).then_some(n)
    };
    if let Some(n) = starts_with(sym.currency_sym.as_str().trim()) {
        return Some(n);
    }
    if let Some(n) = CURRENCY_SYMBOLS.iter().find_map(|s| starts_with(s)) {
        return Some(n);
    }
    // A three-letter code: `USD`, `CHF`, `XDR`.
    let code = chars.len() >= 3
        && chars[..3].iter().all(char::is_ascii_uppercase)
        && !chars.get(3).is_some_and(|c| c.is_alphabetic());
    code.then_some(3)
}

/// A minus sign: ASCII `-`, U+2212, or the locale's. ASCII '-' is always
/// read, even where the locale's minus differs: otherwise the sign silently
/// flips.
const fn is_minus(c: char, sym: &NumberSymbols) -> bool {
    c == '-' || c == '\u{2212}' || c == sym.negative_sym
}

/// A grouping separator in `sym`'s locale: its own (`,` when it has none, `.`
/// when its decimal separator is `,`), any space when it groups with a space
/// (exports write a plain, a no-break or a narrow no-break space
/// interchangeably), and either apostrophe when it groups with one.
fn is_group_separator(c: char, sym: &NumberSymbols) -> bool {
    let grp = sym
        .decimal_grp
        .unwrap_or(if sym.decimal_sep == ',' { '.' } else { ',' });
    if c == sym.decimal_sep {
        return false;
    }
    c == grp
        || (grp.is_whitespace() && c.is_whitespace())
        || (matches!(grp, '\'' | '\u{2019}') && matches!(c, '\'' | '\u{2019}'))
}

/// Digit groups as written are well formed: the first of one to three
/// digits, the rest three each, or the Indian lakh grouping (two each, the
/// last three).
fn well_grouped(groups: &[usize]) -> bool {
    let Some((first, rest)) = groups.split_first() else {
        return true;
    };
    let Some((last, middle)) = rest.split_last() else {
        return true;
    };
    let lakh = !middle.is_empty() && middle.iter().all(|g| *g == 2);
    let thousands = middle.iter().all(|g| *g == 3);
    *last == 3 && ((thousands && (1..=3).contains(first)) || (lakh && (1..=2).contains(first)))
}

impl AmountFormat {
    /// Attempt to parse a string using the given format.
    ///
    /// # Errors
    ///
    /// Returns an error when the cell is not exactly one number: anything
    /// left over, digit groups that are not three digits, more than one sign
    /// (a minus inside parentheses or beside a `DR`/`CR` marker), or a value
    /// `Decimal` cannot hold without rounding (#3459).
    pub fn parse(&self, amount: &str) -> Result<Decimal> {
        let trimmed = amount.trim();

        // DR/CR accounting suffix (e.g. "5.00 DR" debit → negative, "5.00 CR"
        // credit → positive), used by some bank exports. Without this the
        // numeric parser would refuse the letters, or (before #3459) drop
        // them and import a debit with the wrong (positive) sign.
        // Case-insensitive; the marker is the sign, so the remainder must
        // carry none of its own: `-3 CR` is two signs that disagree, and
        // refused rather than guessed (#3459). At most one marker is
        // stripped, without recursing: `5 DR DR` is refused, not read as
        // a double negative, and a cell of thousands of markers is one
        // linear scan rather than a stack overflow.
        if let Some((body, suffix, negative)) = Self::strip_dr_cr(trimmed) {
            if Self::strip_dr_cr(body.trim_end()).is_some() {
                anyhow::bail!("more than one DR/CR marker");
            }
            if body
                .chars()
                .any(|c| matches!(c, '-' | '+' | '\u{2212}' | '(' | ')'))
            {
                anyhow::bail!("a sign as well as a {suffix} marker");
            }
            let magnitude = self.parse_number(body)?;
            return Ok(if negative { -magnitude } else { magnitude });
        }
        self.parse_number(amount)
    }

    /// A trailing `DR`/`CR` marker (any case) split off `cell`: the rest,
    /// the marker, and whether it makes the amount negative. Only a marker
    /// that stands alone counts, i.e. the char before it is a digit or
    /// whitespace, so a currency code that happens to end in those letters
    /// (`100 XDR`, `100 SCR`) is not read as a debit/credit and sign-flipped.
    fn strip_dr_cr(cell: &str) -> Option<(&str, &'static str, bool)> {
        [("DR", true), ("CR", false)]
            .into_iter()
            .find_map(|(suffix, negative)| {
                let split = cell.len().checked_sub(suffix.len())?;
                let (body, marker) = (cell.get(..split)?, cell.get(split..)?);
                (marker.eq_ignore_ascii_case(suffix)
                    && body
                        .chars()
                        .next_back()
                        .is_some_and(|c| c.is_ascii_digit() || c.is_whitespace()))
                .then_some((body, suffix, negative))
            })
    }

    /// [`Self::parse`] for a cell without a `DR`/`CR` marker.
    fn parse_number(&self, amount: &str) -> Result<Decimal> {
        let trimmed = amount.trim();

        let number_format = match self {
            Self::Symbols(number_symbols) => {
                return parse_with_symbols(trimmed, number_symbols).context("not a number");
            }
            Self::Format(number_format) => number_format,
        };

        // Trailing-minus negative convention ("50.00-"), emitted by some bank
        // and mainframe CSV exports. Strip the trailing sign and negate after
        // parsing, since the underlying numeric parsers reject a trailing '-'.
        // Parens negation (handled below) is mutually exclusive and takes
        // precedence, so don't treat a ")-"-style string as trailing-minus.
        let trailing_neg = trimmed.len() > 1 && trimmed.ends_with('-') && !trimmed.starts_with('(');
        let to_parse = if trailing_neg {
            &trimmed[..trimmed.len() - 1]
        } else {
            amount
        };

        // Reject a value carrying BOTH a leading and a trailing minus
        // (e.g. "-50.00-"): the sign is ambiguous, and silently negating the
        // already-negative magnitude to a positive would be surprising.
        if trailing_neg {
            let body = to_parse.trim_start();
            if body.starts_with('-') || body.starts_with('\u{2212}') {
                anyhow::bail!(
                    "ambiguous amount sign (both leading and trailing minus): {amount:?}"
                );
            }
        }

        // A pattern must match the whole cell (format_num_pattern 1.0;
        // 0.9 ignored whatever followed the pattern). Retry without
        // trailing whitespace, so `"5.00 "` and the `"5.00 "` left by
        // stripping a ` DR` marker still read, while a pattern whose
        // trailing places take spaces (`0.00##`) still sees them.
        let value: Decimal = parse_fmt(to_parse, number_format)
            .or_else(|e| {
                let trimmed = to_parse.trim_end();
                if trimmed.len() < to_parse.len() {
                    parse_fmt(trimmed, number_format)
                } else {
                    Err(e)
                }
            })
            .with_context(|| {
                format!(
                    "does not match amount_format {number_format} (it must cover the whole cell)"
                )
            })?;

        // Parens negation and trailing-minus are mutually exclusive (the latter
        // excludes a leading '('), so either one negates the parsed magnitude.
        let parens_neg = trimmed.starts_with('(') && trimmed.ends_with(')');
        if parens_neg || trailing_neg {
            Ok(value.neg())
        } else {
            Ok(value)
        }
    }

    /// Apply formatting to a decimal amount, making it printable.
    ///
    /// The result's `Display` cannot report a failure, so when the amount
    /// does not fit the pattern it writes the plain decimal instead. Use
    /// [`AmountFormat::format`] to get the failure as an error.
    pub const fn apply(&self, amount: Decimal) -> FormattedAmount<'_> {
        FormattedAmount {
            amount,
            formatter: self,
        }
    }

    /// Format a decimal amount with this format.
    ///
    /// # Errors
    ///
    /// Returns an error when the amount does not fit the pattern: more
    /// integer digits than it has places, a negative amount with no place
    /// for the sign, or a rendering longer than the 256 bytes
    /// `format_num_pattern` writes.
    pub fn format(&self, amount: Decimal) -> Result<String> {
        let mut out = String::new();
        match self {
            Self::Symbols(number_symbols) => {
                let format = NumberFormat::news(SYMBOLS_PATTERN, *number_symbols)
                    .expect("SYMBOLS_PATTERN is a valid pattern");
                fmt_to(amount, &format, &mut out).with_context(|| {
                    format!("unable to format {amount} using pattern {SYMBOLS_PATTERN}")
                })?;
            }
            Self::Format(number_format) => {
                fmt_to(amount, number_format, &mut out).with_context(|| {
                    format!("unable to format {amount} using pattern {number_format}")
                })?;
            }
        }
        Ok(out)
    }
}

/// The pattern [`AmountFormat::Symbols`] formats with.
const SYMBOLS_PATTERN: &str = "###,##0.##";

/// Formatted wrapper around a decimal, making it printable.
#[derive(Debug, Clone)]
pub struct FormattedAmount<'a> {
    amount: Decimal,
    formatter: &'a AmountFormat,
}

impl Display for FormattedAmount<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // Render into a buffer first: a failing pattern may have written part
        // of its output, and returning `Err` from `Display` makes
        // `to_string()` panic. Fall back to the plain decimal instead.
        match self.formatter.format(self.amount) {
            Ok(s) => f.write_str(&s),
            Err(_) => write!(f, "{}", self.amount),
        }
    }
}

impl Default for AmountFormat {
    fn default() -> Self {
        Self::Symbols(NumberSymbols::monetary(Locale::POSIX))
    }
}

impl ImporterConfig {
    /// Start building a CSV importer configuration.
    pub fn csv() -> CsvConfigBuilder {
        CsvConfigBuilder::new()
    }
}

/// Builder for CSV importer configuration.
pub struct CsvConfigBuilder {
    account: Option<String>,
    currency: Option<String>,
    config: CsvConfig,
}

impl CsvConfigBuilder {
    /// Create a new CSV config builder.
    pub fn new() -> Self {
        Self {
            account: None,
            currency: None,
            config: CsvConfig::default(),
        }
    }

    /// Set the target account.
    pub fn account(mut self, account: impl Into<String>) -> Self {
        self.account = Some(account.into());
        self
    }

    /// Set the currency for amounts.
    pub fn currency(mut self, currency: impl Into<String>) -> Self {
        self.currency = Some(currency.into());
        self
    }

    /// Set the amount locale
    pub fn amount_locale(mut self, locale: impl Into<Locale>) -> Self {
        self.config.amount_locale = Some(locale.into());
        self
    }

    /// Set the amount format
    pub fn amount_format(mut self, format: impl Into<String>) -> Self {
        self.config.amount_format = Some(format.into());
        self
    }

    /// Set the date column by name.
    pub fn date_column(mut self, name: impl Into<String>) -> Self {
        self.config.date_column = ColumnSpec::Name(name.into());
        self
    }

    /// Set the date column by index.
    pub fn date_column_index(mut self, index: usize) -> Self {
        self.config.date_column = ColumnSpec::Index(index);
        self
    }

    /// Set the date format (strftime-style).
    pub fn date_format(mut self, format: impl Into<String>) -> Self {
        self.config.date_format = format.into();
        self
    }

    /// Preserve a second date column (e.g. a value date alongside the booking
    /// date) as transaction metadata under `meta_key`, parsed with `format`.
    /// Without this the column is silently dropped (#1623).
    #[must_use]
    pub fn secondary_date(
        mut self,
        column: impl Into<String>,
        format: impl Into<String>,
        meta_key: impl Into<String>,
    ) -> Self {
        self.config.secondary_date = Some(SecondaryDate {
            column: ColumnSpec::Name(column.into()),
            format: format.into(),
            meta_key: meta_key.into(),
        });
        self
    }

    /// Like [`Self::secondary_date`], with the column given by zero-based
    /// index instead of header name.
    #[must_use]
    pub fn secondary_date_index(
        mut self,
        index: usize,
        format: impl Into<String>,
        meta_key: impl Into<String>,
    ) -> Self {
        self.config.secondary_date = Some(SecondaryDate {
            column: ColumnSpec::Index(index),
            format: format.into(),
            meta_key: meta_key.into(),
        });
        self
    }

    /// Set the IANA time zone date-time cells are read and dated in (#3472);
    /// see [`CsvConfig::time_zone`].
    #[must_use]
    pub fn time_zone(mut self, zone: impl Into<String>) -> Self {
        self.config.time_zone = Some(zone.into());
        self
    }

    /// Set the metadata key the date column's time is stored under (default
    /// `time`); see [`CsvConfig::time_key`].
    #[must_use]
    pub fn time_key(mut self, key: impl Into<String>) -> Self {
        self.config.time_key = Some(key.into());
        self
    }

    /// Set the narration/description column by name.
    pub fn narration_column(mut self, name: impl Into<String>) -> Self {
        self.config.narration_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set the narration column by index.
    pub fn narration_column_index(mut self, index: usize) -> Self {
        self.config.narration_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set the payee column by name.
    pub fn payee_column(mut self, name: impl Into<String>) -> Self {
        self.config.payee_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set the payee column by index.
    pub fn payee_column_index(mut self, index: usize) -> Self {
        self.config.payee_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set the amount column by name.
    pub fn amount_column(mut self, name: impl Into<String>) -> Self {
        self.config.amount_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set the amount column by index.
    pub fn amount_column_index(mut self, index: usize) -> Self {
        self.config.amount_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set the per-row currency column by name.
    pub fn currency_column(mut self, name: impl Into<String>) -> Self {
        self.config.currency_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set the per-row currency column by index.
    pub fn currency_column_index(mut self, index: usize) -> Self {
        self.config.currency_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set the transaction-id column by name (see
    /// [`CsvConfig::transaction_id_column`]).
    pub fn transaction_id_column(mut self, name: impl Into<String>) -> Self {
        self.config.transaction_id_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set the transaction-id column by index.
    pub fn transaction_id_column_index(mut self, index: usize) -> Self {
        self.config.transaction_id_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set separate debit column by name.
    pub fn debit_column(mut self, name: impl Into<String>) -> Self {
        self.config.debit_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set separate credit column by name.
    pub fn credit_column(mut self, name: impl Into<String>) -> Self {
        self.config.credit_column = Some(ColumnSpec::Name(name.into()));
        self
    }

    /// Set separate debit column by zero-based index.
    pub fn debit_column_index(mut self, index: usize) -> Self {
        self.config.debit_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set separate credit column by zero-based index.
    pub fn credit_column_index(mut self, index: usize) -> Self {
        self.config.credit_column = Some(ColumnSpec::Index(index));
        self
    }

    /// Set whether the CSV has a header row.
    pub const fn has_header(mut self, has_header: bool) -> Self {
        self.config.has_header = has_header;
        self
    }

    /// Set the field delimiter.
    pub const fn delimiter(mut self, delimiter: char) -> Self {
        self.config.delimiter = delimiter;
        self
    }

    /// Set the number of rows to skip.
    pub const fn skip_rows(mut self, count: usize) -> Self {
        self.config.skip_rows = count;
        self
    }

    /// Set whether to invert the sign of amounts.
    pub const fn invert_sign(mut self, invert: bool) -> Self {
        self.config.invert_sign = invert;
        self
    }

    /// Set the default expense account for unmatched negative-amount (money out) transactions.
    pub fn default_expense(mut self, account: impl Into<String>) -> Self {
        self.config.default_expense = Some(account.into());
        self
    }

    /// Set the default income account for unmatched positive-amount (money in) transactions.
    pub fn default_income(mut self, account: impl Into<String>) -> Self {
        self.config.default_income = Some(account.into());
        self
    }

    /// Add account mappings for automatic categorization.
    ///
    /// Each mapping is a `(pattern, account)` pair. Patterns are matched
    /// case-insensitively against payee and narration fields. First match wins.
    /// Patterns are lowercased at build time for efficient matching.
    pub fn mappings(mut self, mappings: Vec<(String, String)>) -> Self {
        self.config.mappings = mappings
            .into_iter()
            .map(|(pattern, account)| (pattern.to_lowercase(), account))
            .collect();
        self
    }

    /// Set field-aware mappings, in first-match order.
    pub fn mapping_rules(mut self, rules: Vec<AccountMapping>) -> Self {
        self.config.mapping_rules = rules;
        self
    }

    /// Set regex-based account mappings: pattern → account name.
    pub fn regex_mappings(mut self, mappings: Vec<(String, String)>) -> Self {
        self.config.regex_mappings = mappings;
        self
    }

    /// Enable the built-in merchant dictionary as a fallback.
    pub const fn use_merchant_dict(mut self, enable: bool) -> Self {
        self.config.use_merchant_dict = enable;
        self
    }

    /// Set whether to drop rows whose amount parses to zero. Default: true.
    /// Pass `false` to preserve every source row, matching auditor expectations
    /// when migrating from another tool (issue #972).
    pub const fn skip_zero_amounts(mut self, skip: bool) -> Self {
        self.config.skip_zero_amounts = skip;
        self
    }

    /// Build the importer configuration. Validates the amount-format
    /// pattern eagerly so misconfigured patterns surface at config
    /// build time rather than per-row at extract time.
    pub fn build(self) -> Result<ImporterConfig> {
        // Validate the amount-format pattern by attempting to compile it.
        // Discard the result; the importer recomputes it at extract time
        // from the CsvConfig inputs.
        let _ = self.config.compile_amount_format()?;
        // Likewise the time zone and the metadata keys (#3472).
        let _ = self.config.compile_time()?;
        // And the delimiter, which the reader takes as one byte (#3626).
        let _ = self.config.delimiter_byte()?;
        Ok(ImporterConfig {
            account: self
                .account
                .unwrap_or_else(|| "Expenses:Unknown".to_string()),
            currency: self.currency,
            importer_type: ImporterType::Csv(self.config),
        })
    }
}

impl Default for CsvConfigBuilder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    // ========== CsvConfig Default Tests ==========

    #[test]
    fn test_csv_config_default() {
        let config = CsvConfig::default();
        assert!(matches!(config.date_column, ColumnSpec::Name(ref s) if s == "Date"));
        assert_eq!(config.date_format, "%Y-%m-%d");
        assert!(config.narration_column.is_some());
        assert!(config.payee_column.is_none());
        assert!(config.amount_column.is_some());
        assert!(config.has_header);
        assert_eq!(config.delimiter, ',');
        assert_eq!(config.skip_rows, 0);
        assert!(!config.invert_sign);
    }

    // ========== CsvConfigBuilder Tests ==========

    #[test]
    fn test_csv_config_builder_new() {
        let builder = CsvConfigBuilder::new();
        assert!(builder.account.is_none());
        assert!(builder.currency.is_none());
    }

    #[test]
    fn test_csv_config_builder_default() {
        let builder = CsvConfigBuilder::default();
        assert!(builder.account.is_none());
    }

    #[test]
    fn test_csv_config_builder_account() {
        let config = CsvConfigBuilder::new()
            .account("Assets:Bank:Checking")
            .build()
            .unwrap();
        assert_eq!(config.account, "Assets:Bank:Checking");
    }

    #[test]
    fn test_csv_config_builder_default_account() {
        let config = CsvConfigBuilder::new().build().unwrap();
        assert_eq!(config.account, "Expenses:Unknown");
    }

    #[test]
    fn test_csv_config_builder_currency() {
        let config = CsvConfigBuilder::new().currency("EUR").build().unwrap();
        assert_eq!(config.currency, Some("EUR".to_string()));
    }

    #[test]
    fn test_csv_config_builder_date_column() {
        let config = CsvConfigBuilder::new()
            .date_column("TransactionDate")
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(
            matches!(csv_config.date_column, ColumnSpec::Name(ref s) if s == "TransactionDate")
        );
    }

    #[test]
    fn test_csv_config_builder_date_column_index() {
        let config = CsvConfigBuilder::new()
            .date_column_index(0)
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(csv_config.date_column, ColumnSpec::Index(0)));
    }

    #[test]
    fn test_csv_config_builder_date_format() {
        let config = CsvConfigBuilder::new()
            .date_format("%m/%d/%Y")
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert_eq!(csv_config.date_format, "%m/%d/%Y");
    }

    #[test]
    fn test_csv_config_builder_narration_column() {
        let config = CsvConfigBuilder::new()
            .narration_column("Memo")
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(
            matches!(csv_config.narration_column, Some(ColumnSpec::Name(ref s)) if s == "Memo")
        );
    }

    #[test]
    fn test_csv_config_builder_narration_column_index() {
        let config = CsvConfigBuilder::new()
            .narration_column_index(2)
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(
            csv_config.narration_column,
            Some(ColumnSpec::Index(2))
        ));
    }

    #[test]
    fn test_csv_config_builder_payee_column() {
        let config = CsvConfigBuilder::new()
            .payee_column("Merchant")
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(
            matches!(csv_config.payee_column, Some(ColumnSpec::Name(ref s)) if s == "Merchant")
        );
    }

    #[test]
    fn test_csv_config_builder_payee_column_index() {
        let config = CsvConfigBuilder::new()
            .payee_column_index(3)
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(
            csv_config.payee_column,
            Some(ColumnSpec::Index(3))
        ));
    }

    #[test]
    fn test_csv_config_builder_amount_column() {
        let config = CsvConfigBuilder::new()
            .amount_column("Value")
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(csv_config.amount_column, Some(ColumnSpec::Name(ref s)) if s == "Value"));
    }

    #[test]
    fn test_csv_config_builder_amount_column_index() {
        let config = CsvConfigBuilder::new()
            .amount_column_index(4)
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(
            csv_config.amount_column,
            Some(ColumnSpec::Index(4))
        ));
    }

    #[test]
    fn test_csv_config_builder_debit_credit_columns() {
        let config = CsvConfigBuilder::new()
            .debit_column("Debit")
            .credit_column("Credit")
            .build()
            .unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(csv_config.debit_column, Some(ColumnSpec::Name(ref s)) if s == "Debit"));
        assert!(matches!(csv_config.credit_column, Some(ColumnSpec::Name(ref s)) if s == "Credit"));
    }

    #[test]
    fn test_csv_config_builder_has_header() {
        let config = CsvConfigBuilder::new().has_header(false).build().unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(!csv_config.has_header);
    }

    #[test]
    fn test_csv_config_builder_delimiter() {
        let config = CsvConfigBuilder::new().delimiter(';').build().unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert_eq!(csv_config.delimiter, ';');
    }

    /// #3626: the reader splits on one byte, so a non-ASCII delimiter is
    /// refused, naming it, where it was cast `as u8` and became another
    /// character (`§` split on byte 0xA7).
    #[test]
    fn test_csv_config_builder_refuses_a_non_ascii_delimiter() {
        for (c, code) in [('§', "U+00A7"), ('€', "U+20AC")] {
            let err = CsvConfigBuilder::new().delimiter(c).build().unwrap_err();
            assert_eq!(
                err.to_string(),
                format!(
                    "invalid delimiter {c:?}: the CSV reader splits on one ASCII character, \
                     and {c:?} is not one ({code})"
                )
            );
        }
        // Every ASCII delimiter is kept.
        for c in [',', ';', '\t', '|', ' '] {
            let config = CsvConfigBuilder::new().delimiter(c).build().unwrap();
            let ImporterType::Csv(csv_config) = &config.importer_type;
            assert_eq!(csv_config.delimiter_byte().unwrap(), c as u8);
        }
    }

    #[test]
    fn test_delimiter_from_setting_refuses_anything_but_one_ascii_character() {
        for (setting, n) in [(";;", 2), ("", 0), ("\\t", 2), ("ab c", 4)] {
            let err = CsvConfig::delimiter_from_setting(setting).unwrap_err();
            assert_eq!(
                err.to_string(),
                format!(
                    "invalid delimiter {setting:?}: the CSV reader splits on one ASCII character, \
                     and {setting:?} is {n} characters"
                )
            );
        }
        // One non-ASCII character gets the same message as `delimiter_byte`.
        assert_eq!(
            CsvConfig::delimiter_from_setting("§")
                .unwrap_err()
                .to_string(),
            "invalid delimiter '§': the CSV reader splits on one ASCII character, \
             and '§' is not one (U+00A7)"
        );
        for c in [',', ';', '\t', '|', ' '] {
            assert_eq!(
                CsvConfig::delimiter_from_setting(&c.to_string()).unwrap(),
                c
            );
        }
    }

    #[test]
    fn test_csv_config_builder_skip_rows() {
        let config = CsvConfigBuilder::new().skip_rows(3).build().unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert_eq!(csv_config.skip_rows, 3);
    }

    #[test]
    fn test_csv_config_builder_invert_sign() {
        let config = CsvConfigBuilder::new().invert_sign(true).build().unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(csv_config.invert_sign);
    }

    #[test]
    fn test_csv_config_builder_full_chain() {
        let config = CsvConfigBuilder::new()
            .account("Assets:Bank:Checking")
            .currency("USD")
            .date_column("Date")
            .date_format("%Y/%m/%d")
            .narration_column("Description")
            .payee_column("Payee")
            .amount_column("Amount")
            .has_header(true)
            .delimiter(',')
            .skip_rows(1)
            .invert_sign(false)
            .build()
            .unwrap();

        assert_eq!(config.account, "Assets:Bank:Checking");
        assert_eq!(config.currency, Some("USD".to_string()));

        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert!(matches!(csv_config.date_column, ColumnSpec::Name(ref s) if s == "Date"));
        assert_eq!(csv_config.date_format, "%Y/%m/%d");
        assert!(csv_config.narration_column.is_some());
        assert!(csv_config.payee_column.is_some());
        assert!(csv_config.amount_column.is_some());
        assert!(csv_config.has_header);
        assert_eq!(csv_config.delimiter, ',');
        assert_eq!(csv_config.skip_rows, 1);
        assert!(!csv_config.invert_sign);
    }

    // ========== ImporterConfig Tests ==========

    #[test]
    fn test_importer_config_csv() {
        let builder = ImporterConfig::csv();
        let config = builder.build().unwrap();
        assert!(matches!(config.importer_type, ImporterType::Csv(_)));
    }

    #[test]
    fn test_importer_config_extract_from_string() {
        let config = ImporterConfig::csv()
            .account("Assets:Bank")
            .currency("USD")
            .date_column("Date")
            .narration_column("Description")
            .amount_column("Amount")
            .build()
            .unwrap();

        let csv = "Date,Description,Amount\n2024-01-15,Test,-10.00\n";
        let result = crate::csv_importer::CsvImporter
            .extract_string(csv, &config)
            .unwrap();
        assert_eq!(result.directives.len(), 1);
    }

    // ========== ColumnSpec Tests ==========

    #[test]
    fn test_column_spec_name() {
        let spec = ColumnSpec::Name("Amount".to_string());
        assert!(matches!(spec, ColumnSpec::Name(ref s) if s == "Amount"));
    }

    #[test]
    fn test_column_spec_index() {
        let spec = ColumnSpec::Index(5);
        assert!(matches!(spec, ColumnSpec::Index(5)));
    }

    // ========== AmountFormat::parse Tests (regression for #972) ==========

    fn assert_matches_oracle(s: &str) {
        let ours = AmountFormat::default()
            .parse(s)
            .unwrap_or_else(|e| panic!("default parser rejected {s:?}: {e:?}"));
        let oracle = Decimal::from_str(s)
            .unwrap_or_else(|e| panic!("oracle Decimal::from_str rejected {s:?}: {e:?}"));
        assert_eq!(
            ours, oracle,
            "default parser disagreed with Decimal::from_str on {s:?}"
        );
    }

    #[test]
    fn parse_default_matches_decimal_from_str_oracle() {
        for s in [
            "0",
            "0.0",
            "0.00",
            "0.000",
            "0.1",
            "0.01",
            "0.001",
            "0.0001",
            "0.10",
            "0.05",
            "0.50",
            "-0",
            "-0.0",
            "-0.00",
            "-0.1",
            "-0.01",
            "-0.001",
            "1",
            "1.0",
            "1.00",
            "1.23",
            "1.230",
            "10",
            "100",
            "1234",
            "1234.56",
            "-1",
            "-1.00",
            "-1.23",
            "-1234.56",
            "1234567890.1234567890",
        ] {
            assert_matches_oracle(s);
        }
    }

    #[test]
    fn parse_default_zero_amount_succeeds() {
        // Direct regression for issue #972 reporter's case.
        assert_eq!(
            AmountFormat::default().parse("0.00").unwrap(),
            Decimal::ZERO
        );
    }

    #[test]
    fn parse_default_one_cent_is_not_ten_cents() {
        // The silent-corruption case: the buggy parser returned 0.1 for "0.01".
        let v = AmountFormat::default().parse("0.01").unwrap();
        assert_eq!(v, Decimal::from_str("0.01").unwrap());
        assert_ne!(v, Decimal::from_str("0.1").unwrap());
    }

    #[test]
    fn parse_default_negative_one_cent() {
        let v = AmountFormat::default().parse("-0.01").unwrap();
        assert_eq!(v, Decimal::from_str("-0.01").unwrap());
    }

    #[test]
    fn parse_default_sub_cent() {
        let v = AmountFormat::default().parse("0.001").unwrap();
        assert_eq!(v, Decimal::from_str("0.001").unwrap());
    }

    #[test]
    fn parse_default_parens_as_negative() {
        // Accountancy convention: (123.45) means -123.45.
        let v = AmountFormat::default().parse("(0.01)").unwrap();
        assert_eq!(v, Decimal::from_str("-0.01").unwrap());
    }

    #[test]
    fn parse_default_dr_cr_suffix() {
        // DR (debit) → negative, CR (credit) → positive; case-insensitive,
        // with or without a space. Used by some bank/mainframe exports.
        let f = AmountFormat::default();
        assert_eq!(
            f.parse("5.00 DR").unwrap(),
            Decimal::from_str("-5.00").unwrap()
        );
        assert_eq!(
            f.parse("5.00 CR").unwrap(),
            Decimal::from_str("5.00").unwrap()
        );
        assert_eq!(f.parse("100CR").unwrap(), Decimal::from(100));
        assert_eq!(f.parse("100dr").unwrap(), Decimal::from(-100));
        assert_eq!(
            f.parse("1,234.56 DR").unwrap(),
            Decimal::from_str("-1234.56").unwrap()
        );
        // A marker and a sign of its own are two signs: refused, even when
        // they agree, rather than one silently overriding the other (#3459).
        assert!(f.parse("-5.00 DR").is_err());
        assert!(f.parse("-3 CR").is_err());
        assert!(f.parse("(3) CR").is_err());
        // A currency code that merely ends in DR/CR letters (preceded by a
        // letter, not a digit/space) is NOT the marker — it parses positive,
        // not sign-flipped. e.g. XDR (IMF SDR), SCR (Seychelles rupee).
        assert_eq!(f.parse("100 XDR").unwrap(), Decimal::from(100));
        assert_eq!(f.parse("100 SCR").unwrap(), Decimal::from(100));
        // Bare markers (no number) fail.
        assert!(f.parse("DR").is_err());
        assert!(f.parse("CR").is_err());
    }

    #[test]
    fn parse_default_one_dr_cr_marker_at_most() {
        let f = AmountFormat::default();
        assert_eq!(f.parse("5 DR").unwrap(), Decimal::from(-5));
        assert_eq!(f.parse("5 CR").unwrap(), Decimal::from(5));
        assert_eq!(f.parse("5 dr").unwrap(), Decimal::from(-5));
        assert_eq!(f.parse("5 Cr").unwrap(), Decimal::from(5));
        // A second marker is refused, not read as a double negative.
        for cell in [
            "5 DR DR", "5 CR DR", "5 DR CR", "5 cr cr", "5 DR  DR", "5DR DR",
        ] {
            let e = f.parse(cell).unwrap_err().to_string();
            assert_eq!(e, "more than one DR/CR marker", "{cell}");
        }
        // `DR` glued to a letter is no marker, so the cell is not a number.
        assert!(f.parse("5DRDR").is_err());
        // Thousands of markers: an error, at once, not a stack overflow.
        let cell = format!("5{}", " DR".repeat(20_000));
        let start = std::time::Instant::now();
        assert!(f.parse(&cell).is_err());
        assert!(start.elapsed() < std::time::Duration::from_secs(5));
        // The pattern path shares the marker handling.
        let p =
            AmountFormat::Format(NumberFormat::news("#,##0.00", PATTERN_DEFAULT_SYMBOLS).unwrap());
        assert_eq!(
            p.parse("1,234.50 DR").unwrap(),
            Decimal::from_str("-1234.50").unwrap()
        );
        assert!(p.parse("1,234.50 DR DR").is_err());
        assert!(p.parse(&cell).is_err());
    }

    #[test]
    fn parse_default_trailing_minus_as_negative() {
        // Trailing-minus convention ("50.00-") from some bank/mainframe exports.
        let f = AmountFormat::default();
        assert_eq!(
            f.parse("50.00-").unwrap(),
            Decimal::from_str("-50.00").unwrap()
        );
        assert_eq!(
            f.parse("1,234.56-").unwrap(),
            Decimal::from_str("-1234.56").unwrap()
        );
        // A lone "-" is not a number.
        assert!(f.parse("-").is_err());
        // Leading minus still works and isn't double-negated.
        assert_eq!(
            f.parse("-50.00").unwrap(),
            Decimal::from_str("-50.00").unwrap()
        );
        // Plain positive unaffected.
        assert_eq!(
            f.parse("50.00").unwrap(),
            Decimal::from_str("50.00").unwrap()
        );
        // Both leading and trailing minus is ambiguous → rejected, not flipped
        // to positive.
        assert!(f.parse("-50.00-").is_err());
        assert!(f.parse("\u{2212}50.00-").is_err());
    }

    #[test]
    fn parse_default_drops_currency_symbols_and_grouping() {
        // POSIX symbols set decimal_sep='.' and no grouping, so `,` groups.
        // A known currency symbol and well-formed grouping are dropped.
        let v = AmountFormat::default().parse("$1,234.56").unwrap();
        assert_eq!(v, Decimal::from_str("1234.56").unwrap());
    }

    /// The cells of #3459, each of which used to import as another number.
    #[test]
    fn test_parse_with_symbols_rejects_malformed_numbers() {
        let f = AmountFormat::default();
        for cell in [
            "12,34",
            "1x2",
            "1.2,3",
            "(-3)",
            "-3 CR",
            "1.00000000000000000000000000001",
            "1-2",
            "1.2.3",
            ",5",
            "1,2,3",
            "1,,234",
            "1,234,",
            "12,34,5678",
            "--5",
            "-+5",
            "-5-",
            "$5 \u{20AC}",
            "\u{2212}5-",
            "5 apples",
            "(5",
            "5)",
            "-(5)",
            "1.234,56",
            "99999999999999999999999999999",
            "1e-40",
        ] {
            assert!(
                f.parse(cell).is_err(),
                "{cell:?} parsed as {:?}",
                f.parse(cell)
            );
        }
    }

    #[test]
    fn test_parse_with_symbols_accepts_well_formed_numbers() {
        let f = AmountFormat::default();
        for (cell, want) in [
            ("1,234", "1234"),
            ("12,345,678.90", "12345678.90"),
            ("1,23,456.78", "123456.78"),
            ("-1,234.56", "-1234.56"),
            ("+5", "5"),
            ("1,234.56-", "-1234.56"),
            ("(1,234.56)", "-1234.56"),
            ("($5.00)", "-5.00"),
            ("$-5.00", "-5.00"),
            ("-$5.00", "-5.00"),
            ("\u{2212}5", "-5"),
            ("5.00 USD", "5.00"),
            ("USD 5.00", "5.00"),
            ("5EUR", "5"),
            ("\u{20AC} 5", "5"),
            ("100 XDR", "100"),
            ("5.", "5"),
            (".5", "0.5"),
            ("1e3", "1000"),
            ("1E-2", "0.01"),
            (
                "9999999999999999999999999999",
                "9999999999999999999999999999",
            ),
            (
                "0.0000000000000000000000000001",
                "0.0000000000000000000000000001",
            ),
            // Trailing zeros past 28 places do not change the value.
            (
                "1.000000000000000000000000000000",
                "1.0000000000000000000000000000",
            ),
        ] {
            let got = f
                .parse(cell)
                .unwrap_or_else(|e| panic!("{cell:?} rejected: {e:#}"));
            let want = Decimal::from_str(want).unwrap();
            assert_eq!((got, got.scale()), (want, want.scale()), "{cell:?}");
        }
    }

    #[test]
    fn test_parse_with_symbols_locale_grouping() {
        // de_DE: '.' groups, ',' is the decimal separator.
        let de = AmountFormat::Symbols(NumberSymbols::monetary(Locale::de_DE));
        assert_eq!(
            de.parse("1.234,56").unwrap(),
            Decimal::from_str("1234.56").unwrap()
        );
        assert_eq!(
            de.parse("12,34").unwrap(),
            Decimal::from_str("12.34").unwrap()
        );
        assert!(de.parse("1.23,4").is_err());
        assert!(de.parse("1,234.56").is_err());
        // A locale that groups with a space takes any space between groups.
        let fr = AmountFormat::Symbols(NumberSymbols::monetary(Locale::fr_FR));
        for cell in [
            "1 234,56",
            "1\u{A0}234,56",
            "1\u{202F}234,56",
            "1 234,56 \u{20AC}",
        ] {
            assert_eq!(
                fr.parse(cell).unwrap(),
                Decimal::from_str("1234.56").unwrap(),
                "{cell:?}"
            );
        }
        assert!(fr.parse("12 34").is_err());
    }

    #[test]
    fn parse_german_locale_swaps_decimal_and_grouping() {
        // de_DE uses ',' as decimal separator and '.' as grouping. "1.234,56" -> 1234.56.
        let f = AmountFormat::Symbols(NumberSymbols::monetary(Locale::de_DE));
        let v = f.parse("1.234,56").unwrap();
        assert_eq!(v, Decimal::from_str("1234.56").unwrap());
    }

    #[test]
    fn parse_german_locale_sub_cent() {
        // The same bug class would corrupt sub-unit German amounts: "0,01" must not become 0,1.
        let f = AmountFormat::Symbols(NumberSymbols::monetary(Locale::de_DE));
        let v = f.parse("0,01").unwrap();
        assert_eq!(v, Decimal::from_str("0.01").unwrap());
    }

    #[test]
    fn parse_ascii_minus_honored_when_locale_uses_unicode_minus() {
        // If the configured locale's negative_sym is U+2212 but the CSV emits ASCII '-' (the
        // common real-world case), the sign must not be silently dropped. Regression for
        // Copilot's review on PR #974.
        let mut sym = NumberSymbols::monetary(Locale::POSIX);
        sym.negative_sym = '\u{2212}';
        let f = AmountFormat::Symbols(sym);
        let v = f.parse("-0.01").unwrap();
        assert_eq!(v, Decimal::from_str("-0.01").unwrap());
    }

    proptest::proptest! {
        #![proptest_config(rustledger_proptest::config!(256))]

        #[test]
        fn parse_default_round_trips_through_display(
            mantissa in i64::MIN..=i64::MAX,
            scale in 0u32..=9
        ) {
            let original = Decimal::new(mantissa, scale);
            let s = original.to_string();
            let parsed = AmountFormat::default().parse(&s).unwrap();
            proptest::prop_assert_eq!(parsed, original);
        }
    }
}
