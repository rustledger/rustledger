//! Statement records: a bank statement as JSON.
//!
//! **Draft and unstable.** This is a minimal draft of the `statement` kind
//! of the canonical import record format (#3398), made for the experimental
//! `rledger verify` (#3399). Field names, the version string and the
//! accepted shapes may all change without notice before #3398 settles them.
//!
//! A statement record describes one closed period of one account, in one
//! or more commodities (currencies and securities):
//!
//! ```json
//! {
//!   "version": "rustledger-record/0.1-draft",
//!   "kind": "statement",
//!   "account": { "source": "simplefin", "account": "ACT-…" },
//!   "period": { "start": "2026-11-01", "end": "2026-11-30" },
//!   "opening_balance": [
//!     { "amount": "5000.00", "currency": "USD" },
//!     { "amount": "10", "currency": "AAPL" }
//!   ],
//!   "closing_balance": [
//!     { "amount": "4000.00", "currency": "USD" },
//!     { "amount": "15", "currency": "AAPL" }
//!   ],
//!   "lines": [
//!     { "date": "2026-11-03", "amount": "-1000.00", "currency": "USD",
//!       "description": "BUY AAPL", "id": "L1" },
//!     { "date": "2026-11-03", "amount": "5", "currency": "AAPL",
//!       "description": "BUY AAPL", "id": "L2" }
//!   ]
//! }
//! ```
//!
//! - Both period ends are inclusive.
//! - Amounts are exact decimal strings (a JSON number is refused), and a
//!   positive amount is money (or units) into the account. A security's
//!   amount is its units; lots and cost basis are not part of a statement
//!   record.
//! - Every amount carries its commodity (the `currency` field, for
//!   securities too). `opening_balance` and `closing_balance` hold one
//!   balance per commodity, as an array, or as one object for a
//!   single-commodity statement. Every commodity has exactly one opening and
//!   one closing balance, and every line's commodity is one of them.
//! - `lines` may be empty or left out: a balance-only statement.
//! - A line's `date` is its posting date. A line may also give
//!   `"transacted": "YYYY-MM-DD"`, the purchase date, when the bank prints
//!   one (optional; same format version). `verify` compares both dates of a
//!   line with both dates of an entry (its date and its `rledger-transacted:`)
//!   under the shared matching rule (decision 27).
//! - `account` names the source's id for the account, checked against the
//!   ledger's `simplefin-id:` or `rledger-statement-id:` when both sides have one. A
//!   hand-written statement may leave it out, or leave its `account` empty.
//! - Unknown fields are refused, so a misspelt field is not silently
//!   ignored.

use std::path::Path;

use rust_decimal::Decimal;
use rustledger_core::NaiveDate;
use serde::{Deserialize, Deserializer, Serialize};

/// The only version string this draft accepts. Multi-commodity balances
/// (arrays) were added to this draft without changing it: the single-object
/// form still reads the same.
pub const STATEMENT_RECORD_VERSION: &str = "rustledger-record/0.1-draft";

/// Where an account's records come from (#3398's account source key).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AccountSourceKey {
    /// The source, e.g. `simplefin`, or `manual` for a hand-written record.
    #[serde(default)]
    pub source: String,
    /// The connection id, when the source has one.
    #[serde(default)]
    pub connection: Option<String>,
    /// The source's id for the account; empty when the record names none
    /// (see [`StatementRecord::account_id`]).
    #[serde(default)]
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
    /// The purchase date (when the customer acted), when the bank gives
    /// one. Optional; `verify` compares it as well as `date` (decision 27).
    #[serde(default, deserialize_with = "optional_date_string")]
    pub transacted: Option<NaiveDate>,
}

/// A statement record (see the module docs). **Draft format.**
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatementRecord {
    /// The format version; must be [`STATEMENT_RECORD_VERSION`].
    pub version: String,
    /// The record kind; must be `statement`.
    pub kind: String,
    /// The account the statement is for (all empty when the record leaves
    /// it out).
    #[serde(default)]
    pub account: AccountSourceKey,
    /// The statement's period.
    pub period: Period,
    /// The balance at the start of the period, one per commodity.
    #[serde(deserialize_with = "one_or_many")]
    pub opening_balance: Vec<RecordAmount>,
    /// The balance at the end of the period, one per commodity.
    #[serde(deserialize_with = "one_or_many")]
    pub closing_balance: Vec<RecordAmount>,
    /// The statement's lines; empty for a balance-only statement.
    #[serde(default)]
    pub lines: Vec<RecordLine>,
}

impl StatementRecord {
    /// The statement's first commodity (its first closing balance's): its
    /// one currency for a single-commodity statement. See
    /// [`Self::commodities`] for all of them.
    #[must_use]
    pub fn currency(&self) -> &str {
        self.closing_balance
            .first()
            .map_or("", |b| b.currency.as_str())
    }

    /// The statement's commodities, in the order of its closing balances.
    #[must_use]
    pub fn commodities(&self) -> Vec<&str> {
        self.closing_balance
            .iter()
            .map(|b| b.currency.as_str())
            .collect()
    }

    /// The source's id for the account, if the record names one.
    #[must_use]
    pub fn account_id(&self) -> Option<&str> {
        Some(self.account.account.as_str()).filter(|id| !id.is_empty())
    }

    /// The record as verification evidence for
    /// [`rustledger_ops::settlement`]: the one conversion every consumer
    /// (`rledger verify`, `rledger settle`) uses.
    #[must_use]
    pub fn to_evidence(&self) -> rustledger_ops::settlement::StatementEvidence {
        use rustledger_ops::settlement::{
            CommodityBalance, StatementEvidence, StatementLine, StatementSource,
        };
        StatementEvidence {
            start: self.period.start,
            end: self.period.end,
            balances: self
                .closing_balance
                .iter()
                .map(|closing| CommodityBalance {
                    commodity: closing.currency.clone(),
                    opening: self
                        .opening_balance
                        .iter()
                        .find(|o| o.currency == closing.currency)
                        .map_or(Decimal::ZERO, |o| o.amount),
                    closing: closing.amount,
                })
                .collect(),
            lines: self
                .lines
                .iter()
                .map(|l| StatementLine {
                    date: l.date,
                    amount: l.amount,
                    commodity: l.currency.clone(),
                    description: l.description.clone(),
                    id: l.id.clone(),
                    transacted: l.transacted,
                })
                .collect(),
            source: self.account_id().map(|id| StatementSource {
                source: self.account.source.clone(),
                account_id: id.to_string(),
            }),
        }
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
/// kind `statement`, have `start <= end`, give every commodity exactly one
/// opening and one closing balance, and use only those commodities in its
/// lines.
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
    if record.closing_balance.is_empty() {
        return Err("the statement has no closing balance".into());
    }
    let mut closing = std::collections::BTreeSet::new();
    for b in &record.closing_balance {
        if b.currency.is_empty() {
            return Err("a closing balance has an empty currency".into());
        }
        if !closing.insert(b.currency.as_str()) {
            return Err(format!("two closing balances in {}", b.currency));
        }
    }
    let mut opening = std::collections::BTreeSet::new();
    for b in &record.opening_balance {
        if !opening.insert(b.currency.as_str()) {
            return Err(format!("two opening balances in {}", b.currency));
        }
    }
    if opening != closing {
        let list = |set: &std::collections::BTreeSet<&str>| {
            set.iter().copied().collect::<Vec<_>>().join(", ")
        };
        return Err(format!(
            "the opening balances are in {}, the closing balances in {}",
            list(&opening),
            list(&closing)
        ));
    }
    if let Some((i, line)) = record
        .lines
        .iter()
        .enumerate()
        .find(|(_, l)| !closing.contains(l.currency.as_str()))
    {
        return Err(format!(
            "line {} is in {}, which has no balance on the statement",
            i + 1,
            line.currency
        ));
    }
    Ok(record)
}

/// One balance object, or an array of them.
fn one_or_many<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<RecordAmount>, D::Error> {
    // Parsed as a value first so a bad amount inside is still reported
    // precisely (an untagged enum would hide it).
    let value = serde_json::Value::deserialize(d)?;
    if value.is_array() {
        serde_json::from_value(value).map_err(serde::de::Error::custom)
    } else {
        serde_json::from_value(value)
            .map(|one| vec![one])
            .map_err(serde::de::Error::custom)
    }
}

fn date_string<'de, D: Deserializer<'de>>(d: D) -> Result<NaiveDate, D::Error> {
    let s = String::deserialize(d)?;
    s.parse::<NaiveDate>()
        .map_err(|e| serde::de::Error::custom(format!("invalid date {s:?}: {e}")))
}

fn optional_date_string<'de, D: Deserializer<'de>>(d: D) -> Result<Option<NaiveDate>, D::Error> {
    date_string(d).map(Some)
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
    fn test_parse_statement_record_line_transacted_date() {
        // Decision 27: a line may carry its purchase date. It used to be
        // refused as an unknown field.
        let text = VALID.replace(
            r#""description": "x"}"#,
            r#""description": "x", "transacted": "2026-11-01"}"#,
        );
        let r = parse_statement_record(&text).unwrap();
        assert_eq!(r.lines[0].transacted, "2026-11-01".parse().ok());
        assert_eq!(
            r.to_evidence().lines[0].transacted,
            "2026-11-01".parse().ok()
        );
        assert_eq!(
            parse_statement_record(VALID).unwrap().lines[0].transacted,
            None
        );
        let bad = VALID.replace(
            r#""description": "x"}"#,
            r#""description": "x", "transacted": "11/01/2026"}"#,
        );
        assert!(
            parse_statement_record(&bad)
                .unwrap_err()
                .contains("invalid date")
        );
    }

    const MULTI: &str = r#"{
        "version": "rustledger-record/0.1-draft",
        "kind": "statement",
        "period": {"start": "2026-11-01", "end": "2026-11-30"},
        "opening_balance": [{"amount": "5000.00", "currency": "USD"}, {"amount": "10", "currency": "AAPL"}],
        "closing_balance": [{"amount": "4000.00", "currency": "USD"}, {"amount": "15", "currency": "AAPL"}],
        "lines": [
            {"date": "2026-11-03", "amount": "-1000.00", "currency": "USD", "description": "BUY AAPL"},
            {"date": "2026-11-03", "amount": "5", "currency": "AAPL", "description": "BUY AAPL"}
        ]
    }"#;

    #[test]
    fn test_parse_statement_record_multi_commodity() {
        let r = parse_statement_record(MULTI).unwrap();
        assert_eq!(r.commodities(), vec!["USD", "AAPL"]);
        assert_eq!(r.account_id(), None);
        let e = r.to_evidence();
        assert_eq!(e.balances.len(), 2);
        assert_eq!(e.balances[1].commodity, "AAPL");
        assert_eq!(e.balances[1].opening, Decimal::from(10));
        assert_eq!(e.lines[1].commodity, "AAPL");
        assert_eq!(e.source, None);
    }

    #[test]
    fn test_parse_statement_record_balances_must_pair_up() {
        let text = MULTI.replace(
            r#"{"amount": "10", "currency": "AAPL"}"#,
            r#"{"amount": "10", "currency": "VTI"}"#,
        );
        let err = parse_statement_record(&text).unwrap_err();
        assert!(err.contains("opening balances are in"), "{err}");
        let text = MULTI.replace(
            r#""amount": "5", "currency": "AAPL""#,
            r#""amount": "5", "currency": "VTI""#,
        );
        let err = parse_statement_record(&text).unwrap_err();
        assert!(err.contains("line 2 is in VTI"), "{err}");
    }

    #[test]
    fn test_statement_record_account_id() {
        let r = parse_statement_record(VALID).unwrap();
        assert_eq!(r.account_id(), Some("card"));
        let e = r.to_evidence();
        let source = e.source.unwrap();
        assert_eq!(
            (source.source.as_str(), source.account_id.as_str()),
            ("manual", "card")
        );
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
