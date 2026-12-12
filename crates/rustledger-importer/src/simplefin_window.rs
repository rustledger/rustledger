//! The window a saved `SimpleFIN` feed covers. **Experimental.**
//!
//! This reads only what `rledger verify --feed` needs for its feed-gap
//! check: which accounts a saved `SimpleFIN` response holds, and the earliest
//! and latest posted dates of its transactions. It is not the `SimpleFIN`
//! converter (#3397), which will turn a feed into provisional entries.
//!
//! Both saved shapes are read (see #3397):
//!
//! - the raw Bridge `GET /accounts` response: an object with an `accounts`
//!   array, `posted` as epoch seconds;
//! - the `simplefin` CLI layout: a per-account object (`id`, `transactions`,
//!   ISO-8601 `posted`), or `accounts.json`, an array of such objects. A
//!   directory is read file by file (its `*.json` files).
//!
//! The window starts at the earliest **posted** date the feed actually
//! returned, never at the request's `start-date`: Bridge filters on
//! `transacted_at`, at day precision and not consistently (bridge-issues
//! #19), so a requested start says nothing reliable about what came back.
//! None of the shapes read here records the request window: the raw
//! Bridge response and the `simplefin` CLI files carry no `start-date`, so
//! each account's window is inferred from its own earliest posted date
//! ([`FeedWindow::accounts`]).
//! Nothing here is taken as "today" either: a future-dated transaction or
//! balance date moves no boundary but the posted range itself.
//!
//! A pending transaction (`pending: true`, or `posted: 0`) has not posted,
//! so it does not count. A posted timestamp's date is taken in UTC, which
//! keeps Bridge's `12:00:00Z` "date with no time" convention on its date.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use rustledger_core::NaiveDate;
use serde_json::Value;

/// What a saved `SimpleFIN` feed covers.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FeedWindow {
    /// Every account id in the feed, with or without transactions.
    pub account_ids: BTreeSet<String>,
    /// The earliest posted date of a transaction.
    pub earliest_posted: Option<NaiveDate>,
    /// The latest posted date of a transaction.
    pub latest_posted: Option<NaiveDate>,
    /// Number of posted transactions read.
    pub transactions: usize,
    /// Each account's own posted range, by account id. An account's window
    /// is its own: one account's transactions say nothing about how far
    /// back the feed reached for another.
    pub accounts: BTreeMap<String, AccountWindow>,
}

/// The posted range of one account's transactions in a feed.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AccountWindow {
    /// The earliest posted date of its transactions (`None` with none).
    pub earliest_posted: Option<NaiveDate>,
    /// The latest posted date of its transactions.
    pub latest_posted: Option<NaiveDate>,
    /// Number of its posted transactions read.
    pub transactions: usize,
}

/// Why a feed could not be read.
#[derive(Debug, thiserror::Error)]
pub enum FeedWindowError {
    /// A file or directory could not be read.
    #[error("cannot read {path}: {source}")]
    Io {
        /// The path.
        path: String,
        /// The I/O error.
        source: std::io::Error,
    },
    /// A file is not a `SimpleFIN` response in a shape this reads.
    #[error("{path}: not a SimpleFIN feed: {message}")]
    Invalid {
        /// The file.
        path: String,
        /// What is wrong with it.
        message: String,
    },
}

/// Read the window of the `SimpleFIN` feed at `path`: one file, or a
/// directory of `*.json` files.
///
/// # Errors
///
/// When a file cannot be read or is not a `SimpleFIN` response, or a
/// directory has no `*.json` file.
pub fn read_feed_window(path: &Path) -> Result<FeedWindow, FeedWindowError> {
    let io = |source| FeedWindowError::Io {
        path: path.display().to_string(),
        source,
    };
    let mut window = FeedWindow::default();
    if path.is_dir() {
        let mut files: Vec<_> = std::fs::read_dir(path)
            .map_err(io)?
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "json"))
            .collect();
        files.sort();
        if files.is_empty() {
            return Err(FeedWindowError::Invalid {
                path: path.display().to_string(),
                message: "the directory has no .json file".into(),
            });
        }
        for file in files {
            read_file(&file, &mut window)?;
        }
    } else {
        read_file(path, &mut window)?;
    }
    Ok(window)
}

fn read_file(path: &Path, window: &mut FeedWindow) -> Result<(), FeedWindowError> {
    let shown = path.display().to_string();
    let text = std::fs::read_to_string(path).map_err(|source| FeedWindowError::Io {
        path: shown.clone(),
        source,
    })?;
    let value: Value = serde_json::from_str(&text).map_err(|e| FeedWindowError::Invalid {
        path: shown.clone(),
        message: e.to_string(),
    })?;
    add_value(&value, window).map_err(|message| FeedWindowError::Invalid {
        path: shown,
        message,
    })
}

/// Add one parsed `SimpleFIN` document to `window`.
///
/// # Errors
///
/// A message when `value` is in no shape this reads.
pub fn add_value(value: &Value, window: &mut FeedWindow) -> Result<(), String> {
    let accounts: Vec<&Value> = match value {
        Value::Object(o) if o.get("accounts").is_some_and(Value::is_array) => {
            o["accounts"].as_array().into_iter().flatten().collect()
        }
        Value::Object(o) if o.contains_key("id") && o.contains_key("transactions") => {
            vec![value]
        }
        Value::Array(items) => items.iter().collect(),
        _ => {
            return Err(
                "expected an `accounts` response, an account object, or an array of accounts"
                    .into(),
            );
        }
    };
    for account in accounts {
        let id = account
            .get("id")
            .and_then(Value::as_str)
            .ok_or("an account has no string `id`")?;
        window.account_ids.insert(id.to_string());
        window.accounts.entry(id.to_string()).or_default();
        let transactions = account
            .get("transactions")
            .and_then(Value::as_array)
            .ok_or_else(|| format!("account {id} has no `transactions` array"))?;
        for txn in transactions {
            if txn.get("pending").and_then(Value::as_bool) == Some(true) {
                continue;
            }
            let Some(date) =
                posted_date(txn.get("posted")).map_err(|e| format!("account {id}: {e}"))?
            else {
                continue;
            };
            window.transactions += 1;
            let own = window.accounts.entry(id.to_string()).or_default();
            own.transactions += 1;
            own.earliest_posted = Some(own.earliest_posted.map_or(date, |d| d.min(date)));
            own.latest_posted = Some(own.latest_posted.map_or(date, |d| d.max(date)));
            window.earliest_posted = Some(window.earliest_posted.map_or(date, |d| d.min(date)));
            window.latest_posted = Some(window.latest_posted.map_or(date, |d| d.max(date)));
        }
    }
    Ok(())
}

/// The UTC date of a `posted` value: epoch seconds or an ISO-8601
/// timestamp. `None` for a transaction that has not posted (`0`, `null`,
/// absent).
fn posted_date(posted: Option<&Value>) -> Result<Option<NaiveDate>, String> {
    let ts = match posted {
        None | Some(Value::Null) => return Ok(None),
        Some(Value::Number(n)) => {
            let secs = n.as_i64().ok_or_else(|| format!("bad `posted` {n}"))?;
            if secs == 0 {
                return Ok(None);
            }
            jiff::Timestamp::from_second(secs).map_err(|e| format!("bad `posted` {n}: {e}"))?
        }
        Some(Value::String(s)) => s
            .parse::<jiff::Timestamp>()
            .map_err(|e| format!("bad `posted` {s:?}: {e}"))?,
        Some(other) => return Err(format!("bad `posted` {other}")),
    };
    Ok(Some(jiff::tz::TimeZone::UTC.to_datetime(ts).date()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn date(s: &str) -> NaiveDate {
        s.parse().unwrap()
    }

    #[test]
    fn test_add_value_raw_response_epoch_and_pending() {
        let mut w = FeedWindow::default();
        add_value(
            &json!({"errors": [], "accounts": [
                {"id": "ACT-a", "transactions": [
                    {"id": "TRN-1", "posted": 1_794_744_000},
                    {"id": "TRN-2", "posted": 0, "pending": true},
                ]},
                {"id": "ACT-b", "transactions": []}
            ]}),
            &mut w,
        )
        .unwrap();
        assert_eq!(w.account_ids.len(), 2);
        assert_eq!(w.transactions, 1);
        // 1794744000 is 2026-11-15T12:00:00Z.
        assert_eq!(w.earliest_posted, Some(date("2026-11-15")));
    }

    #[test]
    fn test_add_value_cli_layout_iso_strings() {
        let mut w = FeedWindow::default();
        add_value(
            &json!({"id": "ACT-a", "transactions": [
                {"posted": "2026-12-09T12:00:00+00:00"},
                {"posted": "2026-11-12T12:00:00+00:00"},
            ]}),
            &mut w,
        )
        .unwrap();
        add_value(&json!([{"id": "ACT-c", "transactions": []}]), &mut w).unwrap();
        assert_eq!(w.earliest_posted, Some(date("2026-11-12")));
        assert_eq!(w.latest_posted, Some(date("2026-12-09")));
        assert!(w.account_ids.contains("ACT-c"));
    }

    #[test]
    fn test_add_value_window_is_posted_not_requested_or_transacted() {
        // A v2 response whose request asked from 2026-11-01, holding a
        // purchase transacted 2026-10-31 and posted 2026-11-03 (bridge-issues
        // #19). The window starts at the posted date; the request's
        // `start-date` (a fixture annotation here) and `transacted_at` play
        // no part.
        let mut w = FeedWindow::default();
        add_value(
            &json!({"errlist": [], "accounts": [{
                "id": "ACT-0001", "currency": "USD", "balance": "-14.00",
                "balance-date": 1_796_752_800, "conn_id": "CON-EXAMPLE-1",
                "transactions": [{"id": "TRN-w1", "posted": 1_793_707_200,
                    "amount": "-14.00", "transacted_at": 1_793_448_000}],
                "holdings": []}],
                "x-request": {"start-date": 1_793_491_200}}),
            &mut w,
        )
        .unwrap();
        assert_eq!(w.earliest_posted, Some(date("2026-11-03")));
    }

    #[test]
    fn test_add_value_keeps_each_account_window() {
        let mut w = FeedWindow::default();
        add_value(
            &json!({"accounts": [
                {"id": "ACT-a", "transactions": [{"posted": "2026-11-12T12:00:00+00:00"}]},
                {"id": "ACT-b", "transactions": [{"posted": "2026-11-27T12:00:00+00:00"},
                                                 {"posted": "2026-12-03T12:00:00+00:00"}]},
                {"id": "ACT-c", "transactions": []}
            ]}),
            &mut w,
        )
        .unwrap();
        assert_eq!(w.earliest_posted, Some(date("2026-11-12")));
        assert_eq!(
            w.accounts["ACT-b"].earliest_posted,
            Some(date("2026-11-27"))
        );
        assert_eq!(w.accounts["ACT-b"].transactions, 2);
        assert_eq!(w.accounts["ACT-c"], AccountWindow::default());
    }

    #[test]
    fn test_add_value_rejects_other_json() {
        let mut w = FeedWindow::default();
        assert!(add_value(&json!({"version": "x"}), &mut w).is_err());
        assert!(
            add_value(
                &json!({"id": "A", "transactions": [{"posted": true}]}),
                &mut w
            )
            .is_err()
        );
    }
}
