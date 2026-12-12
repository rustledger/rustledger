//! The window a saved `SimpleFIN` feed covers. **Experimental.**
//!
//! This reads only what `rledger verify --feed` needs for its feed-gap
//! check: which accounts a saved `SimpleFIN` response holds, and the earliest
//! and latest posted dates of its transactions, overall and per account. The
//! input is read by the `SimpleFIN` converter's own parser
//! ([`crate::simplefin::read_path`]), so both read the same shapes the same
//! way: the raw Bridge response, a CLI per-account file or `accounts.json`,
//! or a CLI layout directory.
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

use crate::simplefin::{SimplefinDocument, SimplefinReadError, read_path};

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
#[error(transparent)]
pub struct FeedWindowError(#[from] SimplefinReadError);

/// Read the window of the `SimpleFIN` feed at `path`: one file, or a CLI
/// layout directory.
///
/// # Errors
///
/// When the input cannot be read or is not `SimpleFIN`
/// ([`crate::simplefin::read_path`]).
pub fn read_feed_window(path: &Path) -> Result<FeedWindow, FeedWindowError> {
    Ok(window_of(&read_path(path)?))
}

/// The window of a parsed `SimpleFIN` document, overall and per account.
#[must_use]
pub fn window_of(doc: &SimplefinDocument) -> FeedWindow {
    let mut window = FeedWindow::default();
    for account in &doc.accounts {
        window.account_ids.insert(account.id.clone());
        window.accounts.entry(account.id.clone()).or_default();
        for txn in account.transactions.iter().filter(|t| !t.pending) {
            let Some(posted) = txn.posted else { continue };
            let date = jiff::tz::TimeZone::UTC.to_datetime(posted).date();
            window.transactions += 1;
            let own = window.accounts.entry(account.id.clone()).or_default();
            own.transactions += 1;
            own.earliest_posted = Some(own.earliest_posted.map_or(date, |d| d.min(date)));
            own.latest_posted = Some(own.latest_posted.map_or(date, |d| d.max(date)));
            window.earliest_posted = Some(window.earliest_posted.map_or(date, |d| d.min(date)));
            window.latest_posted = Some(window.latest_posted.map_or(date, |d| d.max(date)));
        }
    }
    window
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simplefin::parse_str;

    fn date(s: &str) -> NaiveDate {
        s.parse().unwrap()
    }

    fn window(text: &str) -> FeedWindow {
        window_of(&parse_str(text, "t.json").unwrap())
    }

    #[test]
    fn test_window_of_raw_response_epoch_and_pending() {
        let w = window(
            r#"{"errors": [], "accounts": [
                {"id": "ACT-a", "balance": "0", "balance-date": 1794744000, "transactions": [
                    {"id": "TRN-1", "posted": 1794744000, "amount": "1"},
                    {"id": "TRN-2", "posted": 0, "pending": true, "amount": "1"}
                ]},
                {"id": "ACT-b", "balance": "0", "balance-date": 1794744000, "transactions": []}
            ]}"#,
        );
        assert_eq!(w.account_ids.len(), 2);
        assert_eq!(w.transactions, 1);
        // 1794744000 is 2026-11-15T12:00:00Z.
        assert_eq!(w.earliest_posted, Some(date("2026-11-15")));
        // Each account has its own window, an empty one included.
        assert_eq!(w.accounts["ACT-a"].transactions, 1);
        assert_eq!(w.accounts["ACT-b"], AccountWindow::default());
    }

    #[test]
    fn test_window_of_cli_layout_iso_strings() {
        let w = window(
            r#"{"id": "ACT-a", "balance": "0", "balance-date": 1794744000, "transactions": [
                {"id": "1", "posted": "2026-12-09T12:00:00+00:00", "amount": "1"},
                {"id": "2", "posted": "2026-11-12T12:00:00+00:00", "amount": "1"}
            ]}"#,
        );
        assert_eq!(w.earliest_posted, Some(date("2026-11-12")));
        assert_eq!(w.latest_posted, Some(date("2026-12-09")));
        assert_eq!(
            w.accounts["ACT-a"].earliest_posted,
            Some(date("2026-11-12"))
        );
    }

    #[test]
    fn test_window_of_is_per_account() {
        // The preview finding behind the per-account window: a card with a
        // transaction on the 9th and a checking account whose first is on
        // the 27th. Each account keeps its own earliest posted date.
        let w = window(
            r#"[{"id": "ACT-chk", "balance": "0", "balance-date": 1796839374, "transactions": [
                    {"id": "a1", "posted": "2026-11-27T12:00:00+00:00", "amount": "-25.00"}]},
                {"id": "ACT-card", "balance": "0", "balance-date": 1796839374, "transactions": [
                    {"id": "b1", "posted": "2026-11-09T12:00:00+00:00", "amount": "-40.00"},
                    {"id": "b2", "posted": "2026-11-18T12:00:00+00:00", "amount": "-60.00"}]}]"#,
        );
        assert_eq!(w.earliest_posted, Some(date("2026-11-09")));
        assert_eq!(
            w.accounts["ACT-chk"].earliest_posted,
            Some(date("2026-11-27"))
        );
        assert_eq!(
            w.accounts["ACT-card"].earliest_posted,
            Some(date("2026-11-09"))
        );
        assert_eq!(
            w.accounts["ACT-card"].latest_posted,
            Some(date("2026-11-18"))
        );
        assert_eq!(w.accounts["ACT-card"].transactions, 2);
    }

    #[test]
    fn test_window_of_is_posted_not_requested_or_transacted() {
        // A v2 response whose request asked from 2026-11-01, holding a
        // purchase transacted 2026-10-31 and posted 2026-11-03 (bridge-issues
        // #19). The window starts at the posted date; the request's
        // `start-date` (a fixture annotation here) and `transacted_at` play
        // no part.
        let w = window(
            r#"{"errlist": [], "accounts": [{
                "id": "ACT-0001", "currency": "USD", "balance": "-14.00",
                "balance-date": 1796752800, "conn_id": "CON-EXAMPLE-1",
                "transactions": [{"id": "TRN-w1", "posted": 1793707200,
                    "amount": "-14.00", "transacted_at": 1793448000}],
                "holdings": []}],
                "x-request": {"start-date": 1793491200}}"#,
        );
        assert_eq!(w.earliest_posted, Some(date("2026-11-03")));
    }

    #[test]
    fn test_read_feed_window_rejects_other_json() {
        assert!(parse_str(r#"{"version": "x"}"#, "t.json").is_err());
        assert!(
            parse_str(
                r#"{"id": "A", "balance": "0", "balance-date": 1, "transactions": [{"id": "1", "posted": true, "amount": "1"}]}"#,
                "t.json"
            )
            .is_err()
        );
    }
}
