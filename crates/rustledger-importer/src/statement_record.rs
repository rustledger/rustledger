//! Statement records: a bank statement as JSON.
//!
//! **Draft and unstable.** This is a minimal draft of the `statement` kind
//! of the canonical import record format (#3398), made for the experimental
//! `rledger verify` (#3399). Field names, the version string and the
//! accepted shapes may all change without notice before #3398 settles them.
//!
//! A statement record describes one closed period of one account:
//!
//! ```json
//! {
//!   "version": "rustledger-record/0.1-draft",
//!   "kind": "statement",
//!   "account": { "source": "simplefin", "account": "ACT-…" },
//!   "period": { "start": "2026-11-01", "end": "2026-11-30" },
//!   "opening_balance": { "amount": "-120.00", "currency": "USD" },
//!   "closing_balance": { "amount": "-131.50", "currency": "USD" },
//!   "lines": [
//!     { "date": "2026-11-03", "amount": "-11.50", "currency": "USD",
//!       "description": "BEAN THERE COFFEE", "id": "L1" }
//!   ]
//! }
//! ```
//!
//! - Both period ends are inclusive.
//! - Amounts are exact decimal strings (a JSON number is refused), and a
//!   positive amount is money into the account.
//! - Every amount carries its currency, and a statement has one currency.
//! - `lines` may be empty or left out: a balance-only statement.
//! - Unknown fields are refused, so a misspelt field is not silently
//!   ignored.

use std::path::Path;

use rust_decimal::Decimal;
use rustledger_core::NaiveDate;
use serde::{Deserialize, Deserializer};

/// The only version string this draft accepts.
pub const STATEMENT_RECORD_VERSION: &str = "rustledger-record/0.1-draft";

/// Where an account's records come from (#3398's account source key).
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AccountSourceKey {
    /// The source, e.g. `simplefin`, or `manual` for a hand-written record.
    pub source: String,
    /// The connection id, when the source has one.
    #[serde(default)]
    pub connection: Option<String>,
    /// The source's id for the account.
    pub account: String,
}

/// A statement's period, both ends inclusive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Period {
    /// First day of the period.
    #[serde(deserialize_with = "date_string")]
    pub start: NaiveDate,
    /// Last day of the period.
    #[serde(deserialize_with = "date_string")]
    pub end: NaiveDate,
}

/// An amount with its currency.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordAmount {
    /// The exact amount.
    #[serde(deserialize_with = "decimal_string")]
    pub amount: Decimal,
    /// Its currency; never defaulted.
    pub currency: String,
}

/// One line of a statement.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordLine {
    /// The line's posting date.
    #[serde(deserialize_with = "date_string")]
    pub date: NaiveDate,
    /// The exact amount; positive is money into the account.
    #[serde(deserialize_with = "decimal_string")]
    pub amount: Decimal,
    /// The amount's currency.
    pub currency: String,
    /// The bank's description of the line.
    #[serde(default)]
    pub description: String,
    /// The bank's id for the line, when it gives one.
    #[serde(default)]
    pub id: Option<String>,
}

/// A statement record (see the module docs). **Draft format.**
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatementRecord {
    /// The format version; must be [`STATEMENT_RECORD_VERSION`].
    pub version: String,
    /// The record kind; must be `statement`.
    pub kind: String,
    /// The account the statement is for.
    pub account: AccountSourceKey,
    /// The statement's period.
    pub period: Period,
    /// The balance at the start of the period.
    pub opening_balance: RecordAmount,
    /// The balance at the end of the period.
    pub closing_balance: RecordAmount,
    /// The statement's lines; empty for a balance-only statement.
    #[serde(default)]
    pub lines: Vec<RecordLine>,
}

impl StatementRecord {
    /// The statement's one currency (its closing balance's).
    #[must_use]
    pub fn currency(&self) -> &str {
        &self.closing_balance.currency
    }
}

/// Why a statement file could not be read as a statement record.
#[derive(Debug, thiserror::Error)]
pub enum StatementRecordError {
    /// The file could not be read.
    #[error("cannot read {path}: {source}")]
    Io {
        /// The file.
        path: String,
        /// The I/O error.
        source: std::io::Error,
    },
    /// The file is a statement format this prototype does not read.
    #[error(
        "unsupported statement file type: {kind} ({path}); only statement-record JSON files are supported for now"
    )]
    UnsupportedType {
        /// The file.
        path: String,
        /// The file type, e.g. `PDF`.
        kind: String,
    },
    /// The file is not valid statement-record JSON.
    #[error("{path}: not a valid statement record: {message}")]
    Invalid {
        /// The file.
        path: String,
        /// What is wrong with it.
        message: String,
    },
}

/// The type of a statement file, from its extension.
///
/// `Ok(())` for a JSON file; otherwise the unsupported type's name.
fn check_file_type(path: &Path) -> Result<(), String> {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase);
    match ext.as_deref() {
        Some("json") => Ok(()),
        Some("pdf") => Err("PDF".into()),
        Some("ofx" | "qfx") => Err("OFX".into()),
        Some("csv") => Err("CSV".into()),
        Some(other) => Err(format!(".{other}")),
        None => Err("no extension".into()),
    }
}

/// Read and check the statement record at `path`.
///
/// # Errors
///
/// [`StatementRecordError::UnsupportedType`] for a file that is not JSON (a
/// PDF, OFX or CSV statement), [`StatementRecordError::Io`] when it cannot
/// be read, and [`StatementRecordError::Invalid`] when it is not a valid
/// record ([`parse_statement_record`]).
pub fn read_statement_record(path: &Path) -> Result<StatementRecord, StatementRecordError> {
    let shown = path.display().to_string();
    check_file_type(path).map_err(|kind| StatementRecordError::UnsupportedType {
        path: shown.clone(),
        kind,
    })?;
    let text = std::fs::read_to_string(path).map_err(|source| StatementRecordError::Io {
        path: shown.clone(),
        source,
    })?;
    parse_statement_record(&text).map_err(|message| StatementRecordError::Invalid {
        path: shown,
        message,
    })
}

/// Parse and check a statement record.
///
/// Beyond the JSON shape, the record must have the draft version, be of
/// kind `statement`, have `start <= end`, and use one currency throughout.
///
/// # Errors
///
/// A message saying what is wrong.
pub fn parse_statement_record(text: &str) -> Result<StatementRecord, String> {
    let record: StatementRecord = serde_json::from_str(text).map_err(|e| e.to_string())?;
    if record.version != STATEMENT_RECORD_VERSION {
        return Err(format!(
            "unsupported version {:?}; this draft reads {STATEMENT_RECORD_VERSION:?}",
            record.version
        ));
    }
    if record.kind != "statement" {
        return Err(format!(
            "kind is {:?}, not \"statement\" (feed snapshots are not statements)",
            record.kind
        ));
    }
    if record.period.start > record.period.end {
        return Err(format!(
            "period start {} is after its end {}",
            record.period.start, record.period.end
        ));
    }
    let currency = record.currency();
    if currency.is_empty() {
        return Err("the closing balance has an empty currency".into());
    }
    if record.opening_balance.currency != currency {
        return Err(format!(
            "the opening balance is in {}, the closing balance in {currency}",
            record.opening_balance.currency
        ));
    }
    if let Some((i, line)) = record
        .lines
        .iter()
        .enumerate()
        .find(|(_, l)| l.currency != currency)
    {
        return Err(format!(
            "line {} is in {}, the statement in {currency}",
            i + 1,
            line.currency
        ));
    }
    Ok(record)
}

fn date_string<'de, D: Deserializer<'de>>(d: D) -> Result<NaiveDate, D::Error> {
    let s = String::deserialize(d)?;
    s.parse::<NaiveDate>()
        .map_err(|e| serde::de::Error::custom(format!("invalid date {s:?}: {e}")))
}

fn decimal_string<'de, D: Deserializer<'de>>(d: D) -> Result<Decimal, D::Error> {
    // A string only: a JSON number would go through a float and lose the
    // exact value.
    let s = String::deserialize(d)?;
    s.parse::<Decimal>()
        .map_err(|e| serde::de::Error::custom(format!("invalid amount {s:?}: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    const VALID: &str = r#"{
        "version": "rustledger-record/0.1-draft",
        "kind": "statement",
        "account": {"source": "manual", "account": "card"},
        "period": {"start": "2026-11-01", "end": "2026-11-30"},
        "opening_balance": {"amount": "-120.00", "currency": "USD"},
        "closing_balance": {"amount": "-131.50", "currency": "USD"},
        "lines": [{"date": "2026-11-03", "amount": "-11.50", "currency": "USD", "description": "x"}]
    }"#;

    #[test]
    fn test_parse_statement_record_valid() {
        let r = parse_statement_record(VALID).unwrap();
        assert_eq!(r.lines.len(), 1);
        assert_eq!(r.lines[0].amount, Decimal::new(-1150, 2));
        assert_eq!(r.currency(), "USD");
    }

    #[test]
    fn test_parse_statement_record_balance_only_without_lines() {
        let text = VALID.replace(
            r#",
        "lines": [{"date": "2026-11-03", "amount": "-11.50", "currency": "USD", "description": "x"}]"#,
            "",
        );
        assert!(parse_statement_record(&text).unwrap().lines.is_empty());
    }

    #[test]
    fn test_parse_statement_record_rejects_bad_input() {
        for (from, to, expect) in [
            ("0.1-draft", "9", "unsupported version"),
            (
                r#""kind": "statement""#,
                r#""kind": "feed""#,
                "not \"statement\"",
            ),
            (
                r#""amount": "-11.50""#,
                r#""amount": -11.5"#,
                "invalid type",
            ),
            (
                r#""currency": "USD", "description""#,
                r#""currency": "EUR", "description""#,
                "line 1 is in EUR",
            ),
            (
                r#""end": "2026-11-30""#,
                r#""end": "2026-10-30""#,
                "after its end",
            ),
            (r#""kind""#, r#""knd""#, "unknown field"),
        ] {
            let err = parse_statement_record(&VALID.replace(from, to)).unwrap_err();
            assert!(err.contains(expect), "{from} -> {to}: {err}");
        }
    }

    #[test]
    fn test_read_statement_record_unsupported_type() {
        let err = read_statement_record(Path::new("statements/card.pdf")).unwrap_err();
        assert!(
            err.to_string()
                .starts_with("unsupported statement file type: PDF"),
            "{err}"
        );
        let err = read_statement_record(Path::new("x.QFX")).unwrap_err();
        assert!(err.to_string().contains("OFX"), "{err}");
    }
}
