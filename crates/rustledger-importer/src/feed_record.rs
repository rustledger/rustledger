//! Feed snapshots: a window of provisional activity from a sync source, as
//! JSON (#3398's `feed` kind).
//!
//! **Draft and unstable**, like [`crate::statement_record`]: field names, the
//! version string and the accepted shapes may change before #3398 settles
//! them. A statement record is final; a feed snapshot is provisional. Its
//! transactions may be pending, its ids may change, and its balances were
//! true at one moment, so [`crate::feed_convert`] turns it into provisional
//! entries and *soft* balance checks, never a `balance` assertion.
//!
//! ```json
//! {
//!   "version": "rustledger-record/0.1-draft",
//!   "kind": "feed",
//!   "producer": { "name": "rledger simplefin", "version": "0.25.0" },
//!   "window": { "first_posted": "2026-11-12", "last_posted": "2026-12-09" },
//!   "as_of": "2026-12-09T18:27:22Z",
//!   "errors": [ { "code": "con.auth", "message": "Authentication required",
//!                 "connection": "CON-2" } ],
//!   "messages": [],
//!   "accounts": [ {
//!     "key": { "source": "simplefin", "connection": "CON-1", "account": "ACT-…" },
//!     "name": "Everyday Checking",
//!     "currency": "USD",
//!     "balances": [ { "kind": "booked", "amount": "1957.90", "at": "2026-12-09T06:00:00Z" } ],
//!     "transactions": [ {
//!       "id": "TRN-…", "id_origin": "aggregator", "status": "booked",
//!       "posted": "2026-11-14", "transacted": "2026-11-12",
//!       "amount": "-42.10", "description": "CORNER GROCER #12", "payee": "Corner Grocer"
//!     } ]
//!   } ]
//! }
//! ```
//!
//! - **Moments.** A moment is a date (`2026-11-14`: the source gave a day,
//!   not a time) or an RFC 3339 instant (`2026-11-30T04:00:00Z`). An instant
//!   becomes a date only in conversion, in a declared time zone, never UTC
//!   by default.
//! - **Window.** The first and last *posted* dates actually returned, both
//!   inclusive; never the request's parameters (a source can filter on
//!   another date).
//! - **Amounts** are exact decimal strings; positive is money into the
//!   account.
//! - **Currency** is explicit or absent, never defaulted: `null` when the
//!   source gave none or something that is not a commodity (kept in
//!   `source_currency`), and conversion then needs the ledger to name one.
//! - **Ids** are scoped to their account, and `id_origin` says who assigned
//!   them.
//! - **Errors** with a partial result are expressible: the accounts that
//!   came back are listed, and `errors` names what failed. Each error has
//!   a `message`, and optionally the source's `code`, the `connection` and
//!   `account` it concerns, and the `source` it could not read: a row
//!   (`{"kind": "row", "row": 4, "line": 6}`) or a transaction
//!   (`{"kind": "transaction", "index": 2, "id": "TRN-102"}`), `line` and
//!   `id` when known. `source` is left out when there is none.
//! - Unknown fields are refused, so a misspelt field is not silently
//!   ignored.

use rust_decimal::Decimal;
use rustledger_core::NaiveDate;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::SourceRef;

pub use crate::statement_record::{AccountSourceKey, STATEMENT_RECORD_VERSION as RECORD_VERSION};

/// The `kind` of a feed snapshot.
pub const FEED_KIND: &str = "feed";

/// A moment: a date with no time, or an exact instant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Moment {
    /// A day, with no time: its date is the same in every time zone.
    Date(NaiveDate),
    /// An exact instant, whose date depends on the time zone.
    Instant(jiff::Timestamp),
}

impl Moment {
    /// The moment's date in `tz`: a [`Moment::Date`] as is, an instant
    /// converted.
    #[must_use]
    pub fn date_in(&self, tz: &jiff::tz::TimeZone) -> NaiveDate {
        match self {
            Self::Date(d) => *d,
            Self::Instant(ts) => tz.to_datetime(*ts).date(),
        }
    }
}

impl std::fmt::Display for Moment {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Date(d) => write!(f, "{d}"),
            Self::Instant(ts) => write!(f, "{ts}"),
        }
    }
}

impl std::str::FromStr for Moment {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, String> {
        if s.len() == 10 {
            return s
                .parse::<NaiveDate>()
                .map(Self::Date)
                .map_err(|e| format!("invalid date {s:?}: {e}"));
        }
        s.parse::<jiff::Timestamp>()
            .map(Self::Instant)
            .map_err(|e| format!("invalid instant {s:?}: {e}"))
    }
}

impl Serialize for Moment {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Moment {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        String::deserialize(d)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

/// Who produced a record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Producer {
    /// The producer's name, e.g. `rledger simplefin`.
    pub name: String,
    /// Its version.
    #[serde(default)]
    pub version: Option<String>,
}

/// The posted dates a snapshot covers, both inclusive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeedWindowRange {
    /// The earliest posting moment returned.
    pub first_posted: Moment,
    /// The latest posting moment returned.
    pub last_posted: Moment,
}

/// An error the source reported alongside its (partial) result.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordError {
    /// The source's error code, e.g. `con.auth`.
    #[serde(default)]
    pub code: Option<String>,
    /// The source's message.
    pub message: String,
    /// The connection it concerns.
    #[serde(default)]
    pub connection: Option<String>,
    /// The account it concerns.
    #[serde(default)]
    pub account: Option<String>,
    /// The input row or transaction it concerns, when the producer could
    /// not read one (#3398, decision 64): the record keeps the rest, and
    /// this says which part of the input is missing from it. The same
    /// locator an import's diagnostics carry ([`SourceRef`]).
    ///
    /// In the record, a tagged object in the record's own style
    /// (`{"kind": "row", "row": 4, "line": 6}`, `{"kind": "transaction",
    /// "index": 2, "id": "TRN-102"}`), not the plugin wire format of
    /// [`SourceRef`]; omitted when absent.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        with = "record_source"
    )]
    pub source: Option<SourceRef>,
}

/// [`RecordError::source`] as the record writes it. An adapter, so the
/// record's JSON shape and [`SourceRef`]'s serde (the WASM importer wire
/// format, plugin ABI 4) can each change only on purpose.
mod record_source {
    use super::SourceRef;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
    enum Shape {
        Row {
            row: u32,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            line: Option<u32>,
        },
        Transaction {
            index: u32,
            #[serde(default, skip_serializing_if = "Option::is_none")]
            id: Option<String>,
        },
    }

    // `serde(with)` passes the field by reference.
    #[allow(clippy::ref_option)]
    pub(super) fn serialize<S: Serializer>(
        source: &Option<SourceRef>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let shape = match source {
            None => None,
            Some(SourceRef::Row { row, line }) => Some(Shape::Row {
                row: *row,
                line: *line,
            }),
            Some(SourceRef::Transaction { index, id }) => Some(Shape::Transaction {
                index: *index,
                id: id.clone(),
            }),
            // `SourceRef` is non-exhaustive: a locator this record version
            // has no shape for is an error, not a silent drop.
            Some(other) => {
                return Err(serde::ser::Error::custom(format!(
                    "no record shape for the locator {other:?}"
                )));
            }
        };
        shape.serialize(serializer)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Option<SourceRef>, D::Error> {
        Ok(
            Option::<Shape>::deserialize(deserializer)?.map(|shape| match shape {
                Shape::Row { row, line } => SourceRef::row(row, line),
                Shape::Transaction { index, id } => SourceRef::transaction(index, id),
            }),
        )
    }
}

/// `[code] row 12: message (connection c, account a)`, each part when
/// given: the one rendering of a source's error, which `SimpleFIN`'s own
/// error type shares (`crate::simplefin::SimplefinError`).
impl std::fmt::Display for RecordError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(code) = &self.code {
            write!(f, "[{code}] ")?;
        }
        match &self.source {
            Some(SourceRef::Row { row, .. }) => write!(f, "row {row}: ")?,
            Some(SourceRef::Transaction {
                index,
                id: Some(id),
            }) => {
                write!(f, "transaction {index} (id {}): ", id.escape_debug())?;
            }
            Some(SourceRef::Transaction { index, id: None }) => {
                write!(f, "transaction {index}: ")?;
            }
            // `SourceRef` is non-exhaustive: a locator this version cannot
            // name is left out rather than guessed at.
            Some(_) | None => {}
        }
        f.write_str(&self.message)?;
        match (&self.connection, &self.account) {
            (Some(c), Some(a)) => write!(f, " (connection {c}, account {a})"),
            (Some(c), None) => write!(f, " (connection {c})"),
            (None, Some(a)) => write!(f, " (account {a})"),
            (None, None) => Ok(()),
        }
    }
}

/// Which balance a [`FeedBalance`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum BalanceKind {
    /// The booked (ledger) balance.
    Booked,
    /// The available balance (net of holds, or the credit left).
    Available,
}

/// A balance at one moment, in the account's currency. Soft: true at that
/// moment, and checked with a warning, never asserted.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeedBalance {
    /// Which balance.
    pub kind: BalanceKind,
    /// The amount.
    #[serde(with = "decimal_string")]
    pub amount: Decimal,
    /// When it was true.
    pub at: Moment,
}

/// Who assigned a transaction's id.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum IdOrigin {
    /// The bank.
    Bank,
    /// An aggregator (e.g. `SimpleFIN` Bridge).
    Aggregator,
    /// Made up by the producer.
    Synthesized,
}

/// A transaction's status.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TransactionStatus {
    /// Booked by the bank.
    Booked,
    /// Pending: authorized, not yet posted. It may never post.
    Pending,
    /// Information only; moves no money.
    Information,
}

/// One transaction of a feed account.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeedTransaction {
    /// The source's id, unique within the account only.
    pub id: String,
    /// Who assigned the id.
    pub id_origin: IdOrigin,
    /// Booked, pending or information.
    pub status: TransactionStatus,
    /// When it posted; `None` while pending.
    #[serde(default)]
    pub posted: Option<Moment>,
    /// When the customer acted (the purchase).
    #[serde(default)]
    pub transacted: Option<Moment>,
    /// The exact amount; positive is money into the account.
    #[serde(with = "decimal_string")]
    pub amount: Decimal,
    /// The source's raw description.
    pub description: String,
    /// A cleaned payee, when the source gives one.
    #[serde(default)]
    pub payee: Option<String>,
    /// A memo, when the source gives one.
    #[serde(default)]
    pub memo: Option<String>,
}

/// One account of a feed snapshot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeedAccountRecord {
    /// Source, connection and the source's account id.
    pub key: AccountSourceKey,
    /// The source's name for the account.
    #[serde(default)]
    pub name: Option<String>,
    /// The account's commodity; `None` when the source gave none, or one
    /// that is not a commodity (see `source_currency`). Never defaulted.
    pub currency: Option<String>,
    /// What the source gave as the currency, when it is not a commodity
    /// (`""`, a custom-currency URL).
    #[serde(default)]
    pub source_currency: Option<String>,
    /// Balances at their moments.
    #[serde(default)]
    pub balances: Vec<FeedBalance>,
    /// Transactions, in no particular order.
    #[serde(default)]
    pub transactions: Vec<FeedTransaction>,
}

/// A feed snapshot record (see the module docs). **Draft format.**
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeedSnapshot {
    /// The format version; [`RECORD_VERSION`].
    pub version: String,
    /// The record kind; [`FEED_KIND`].
    pub kind: String,
    /// Who produced it.
    pub producer: Producer,
    /// The posted dates returned, when any were.
    #[serde(default)]
    pub window: Option<FeedWindowRange>,
    /// The latest moment the snapshot speaks for (its newest balance).
    #[serde(default)]
    pub as_of: Option<Moment>,
    /// Errors the source reported; the accounts below are what succeeded.
    #[serde(default)]
    pub errors: Vec<RecordError>,
    /// Messages the source sent for the user.
    #[serde(default)]
    pub messages: Vec<String>,
    /// The accounts returned.
    pub accounts: Vec<FeedAccountRecord>,
}

/// Parse and check a feed snapshot record.
///
/// # Errors
///
/// A message when the JSON is not a feed snapshot, has another version or
/// kind, or an account's currency is empty (absent is `null`).
pub fn parse_feed_snapshot(text: &str) -> Result<FeedSnapshot, String> {
    let record: FeedSnapshot = serde_json::from_str(text).map_err(|e| e.to_string())?;
    if record.version != RECORD_VERSION {
        return Err(format!(
            "unsupported version {:?}; this draft reads {RECORD_VERSION:?}",
            record.version
        ));
    }
    if record.kind != FEED_KIND {
        return Err(format!("kind is {:?}, not \"{FEED_KIND}\"", record.kind));
    }
    if let Some(a) = record
        .accounts
        .iter()
        .find(|a| a.currency.as_deref() == Some(""))
    {
        return Err(format!(
            "account {} has an empty currency; write null when there is none",
            a.key.account
        ));
    }
    Ok(record)
}

mod decimal_string {
    use rust_decimal::Decimal;
    use serde::{Deserialize, Deserializer, Serializer};

    #[allow(
        clippy::trivially_copy_pass_by_ref,
        reason = "serde's `with` passes the field by reference"
    )]
    pub(super) fn serialize<S: Serializer>(d: &Decimal, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(d)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Decimal, D::Error> {
        // A string only: a JSON number would go through a float.
        let s = String::deserialize(d)?;
        s.parse::<Decimal>()
            .map_err(|e| serde::de::Error::custom(format!("invalid amount {s:?}: {e}")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VALID: &str = r#"{
        "version": "rustledger-record/0.1-draft",
        "kind": "feed",
        "producer": {"name": "test"},
        "window": {"first_posted": "2026-11-12", "last_posted": "2026-11-30T04:00:00Z"},
        "errors": [{"code": "con.auth", "message": "Authentication required", "connection": "CON-2"}],
        "accounts": [{
            "key": {"source": "simplefin", "connection": "CON-1", "account": "ACT-1"},
            "currency": null, "source_currency": "",
            "balances": [{"kind": "booked", "amount": "10.00", "at": "2026-12-01"}],
            "transactions": [{"id": "T1", "id_origin": "aggregator", "status": "pending",
                "transacted": "2026-11-30T04:00:00Z", "amount": "-1.50", "description": "x"}]
        }]
    }"#;

    #[test]
    fn test_parse_feed_snapshot_roundtrips() {
        let record = parse_feed_snapshot(VALID).unwrap();
        let txn = &record.accounts[0].transactions[0];
        assert_eq!(txn.status, TransactionStatus::Pending);
        assert_eq!(txn.amount, Decimal::new(-150, 2));
        let text = serde_json::to_string(&record).unwrap();
        assert_eq!(parse_feed_snapshot(&text).unwrap(), record);
    }

    #[test]
    fn test_parse_feed_snapshot_rejects_bad_input() {
        for (from, to, expect) in [
            (
                r#""kind": "feed""#,
                r#""kind": "statement""#,
                "not \"feed\"",
            ),
            ("0.1-draft", "9", "unsupported version"),
            (r#""amount": "-1.50""#, r#""amount": -1.5"#, "invalid type"),
            (r#""currency": null"#, r#""currency": """#, "empty currency"),
            (r#""status""#, r#""stat""#, "unknown field"),
        ] {
            let err = parse_feed_snapshot(&VALID.replace(from, to)).unwrap_err();
            assert!(err.contains(expect), "{from} -> {to}: {err}");
        }
    }

    /// An unreadable row's error names it (decision 64), and a record
    /// without a locator reads and writes as before.
    #[test]
    fn test_record_error_source_roundtrips_and_renders() {
        let record = parse_feed_snapshot(VALID).unwrap();
        assert_eq!(record.errors[0].source, None);
        let text = serde_json::to_string(&record.errors[0]).unwrap();
        assert!(!text.contains("source"), "{text}");

        let error = RecordError {
            code: Some("row.unreadable".to_string()),
            message: "amount is not a number".to_string(),
            connection: None,
            account: Some("ACT-1".to_string()),
            source: Some(SourceRef::row(12, Some(14))),
        };
        let text = serde_json::to_string(&error).unwrap();
        assert_eq!(
            text,
            r#"{"code":"row.unreadable","message":"amount is not a number","connection":null,"account":"ACT-1","source":{"kind":"row","row":12,"line":14}}"#
        );
        assert_eq!(serde_json::from_str::<RecordError>(&text).unwrap(), error);
        // The record's shape, not the plugin wire format of `SourceRef`.
        assert!(
            serde_json::from_str::<RecordError>(
                r#"{"message":"m","source":{"Row":{"row":12,"line":14}}}"#
            )
            .is_err()
        );
        // Unknown fields are refused here too, as in the rest of the record.
        assert!(
            serde_json::from_str::<RecordError>(
                r#"{"message":"m","source":{"kind":"row","row":1,"rows":2}}"#
            )
            .is_err()
        );
        assert_eq!(
            error.to_string(),
            "[row.unreadable] row 12: amount is not a number (account ACT-1)"
        );
        let error = RecordError {
            source: Some(SourceRef::transaction(3, Some("T\n3".to_string()))),
            ..error
        };
        let text = serde_json::to_string(&error).unwrap();
        assert_eq!(
            text,
            r#"{"code":"row.unreadable","message":"amount is not a number","connection":null,"account":"ACT-1","source":{"kind":"transaction","index":3,"id":"T\n3"}}"#
        );
        assert_eq!(serde_json::from_str::<RecordError>(&text).unwrap(), error);
        // Without the optional parts, they are left out.
        let bare = RecordError {
            source: Some(SourceRef::transaction(2, None)),
            ..error.clone()
        };
        let text = serde_json::to_string(&bare).unwrap();
        assert!(
            text.ends_with(r#""source":{"kind":"transaction","index":2}}"#),
            "{text}"
        );
        assert_eq!(serde_json::from_str::<RecordError>(&text).unwrap(), bare);
        assert_eq!(
            error.to_string(),
            "[row.unreadable] transaction 3 (id T\\n3): amount is not a number (account ACT-1)"
        );
    }

    #[test]
    fn test_moment_date_in_keeps_dates_and_converts_instants() {
        let date: Moment = "2026-11-30".parse().unwrap();
        let instant: Moment = "2026-11-30T04:00:00Z".parse().unwrap();
        let new_york = jiff::tz::TimeZone::fixed(jiff::tz::offset(-5));
        let tokyo = jiff::tz::TimeZone::fixed(jiff::tz::offset(9));
        assert_eq!(date.date_in(&new_york).to_string(), "2026-11-30");
        assert_eq!(date.date_in(&tokyo).to_string(), "2026-11-30");
        assert_eq!(instant.date_in(&new_york).to_string(), "2026-11-29");
        assert_eq!(instant.date_in(&tokyo).to_string(), "2026-11-30");
    }
}
