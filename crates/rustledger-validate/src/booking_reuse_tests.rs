//! The late phase reading booking's record (`crate::BookingReuse`) reports
//! exactly what it reports recomputing everything, and its drift guards can
//! trip.

use rustledger_booking::{BookingEngine, BookingRecord};
use rustledger_core::{Directive, NaiveDate, naive_date};
use rustledger_parser::Spanned;

use crate::{TrackedAccounts, ValidationOptions, ValidationSession};

fn today() -> NaiveDate {
    naive_date(2030, 1, 1).expect("valid date")
}

/// `text` sorted and booked the way the loader books it, keeping what booked,
/// with the record the loader would hand the validator.
fn booked(text: &str) -> (Vec<Spanned<Directive>>, BookingRecord) {
    let mut directives = rustledger_parser::parse(text).directives;
    directives.sort_by_key(|d| rustledger_core::booking_sort_key(&d.value));
    let mut engine = BookingEngine::new();
    engine.register_account_methods(directives.iter().map(|d| &d.value));
    let mut record = BookingRecord::with_len(directives.len());
    let mut refused = Vec::new();
    for (i, d) in directives.iter_mut().enumerate() {
        if let Directive::Transaction(txn) = &mut d.value {
            match engine.book_interpolate_apply_recorded(txn) {
                Ok(applied) if applied.residual_zero => record.note_residual_zero(i),
                Ok(_) => {}
                Err(_) => refused.push(i),
            }
        }
    }
    let mut i = 0;
    directives.retain(|_| {
        let keep = !refused.contains(&i);
        i += 1;
        keep
    });
    record.remove_where(|i| refused.contains(&i));
    (directives, record)
}

/// Both phases and `finalize`, with booking's record when given one.
fn validate(directives: &[Spanned<Directive>], record: Option<BookingRecord>) -> Vec<String> {
    let session = ValidationSession::new(ValidationOptions::default());
    let (mut session, mut errors) = session.run_early_spanned(directives, today());
    if let Some(record) = record {
        session.reuse_booking(record);
    }
    let (session, late) = session.run_late_spanned(directives, today());
    errors.extend(late);
    errors.extend(session.finalize());
    errors
        .iter()
        .map(|e| {
            format!(
                "{} {e} {:?} {:?} {:?}",
                e.code.code(),
                e.span,
                e.context,
                e.note
            )
        })
        .collect()
}

/// Balance assertions on a parent and a leaf, a pad, a close, an unbalanced
/// transaction, an unopened account, and accounts nothing reads.
const MIXED: &str = r#"
2024-01-01 open Assets:Bank
2024-01-01 open Assets:Bank:Checking
2024-01-01 open Assets:Cash
2024-01-01 open Assets:Old
2024-01-01 open Expenses:Food
2024-01-01 open Equity:Opening
2024-01-01 open Assets:Broker
2024-01-01 open Income:Gains

2024-01-02 * "groceries"
  Expenses:Food   10.00 USD
  Assets:Bank:Checking

2024-01-03 * "cash"
  Assets:Cash   5 USD
  Assets:Bank:Checking  -5 USD

2024-01-04 * "unbalanced"
  Expenses:Food   7 USD
  Assets:Cash  -6 USD

2024-01-05 * "unopened"
  Expenses:Unknown   1 USD
  Assets:Cash  -1 USD

2024-01-06 * "buy"
  Assets:Broker   10 HOOL {100 USD}
  Assets:Cash  -1000 USD

2024-01-07 * "sell"
  Assets:Broker   -4 HOOL {100 USD} @ 110 USD
  Assets:Cash   440 USD
  Income:Gains

2024-01-08 pad Assets:Old Equity:Opening
2024-01-09 balance Assets:Old 50 USD
2024-01-10 balance Assets:Bank -15.00 USD
2024-01-10 balance Assets:Bank:Checking -16.00 USD
2024-01-11 close Assets:Old
"#;

#[test]
fn test_reuse_booking_reports_what_recomputing_reports() {
    let (directives, record) = booked(MIXED);
    // The ledger exercises both verdicts, or this compares little.
    let zero = (0..record.len())
        .filter(|&i| record.residual_zero(i))
        .count();
    assert!(zero >= 3, "{zero} transactions recorded zero");
    let recomputed = validate(&directives, None);
    for needle in ["E1001", "E2001", "E3001", "E1004"] {
        assert!(
            recomputed.iter().any(|e| e.contains(needle)),
            "no {needle} in {recomputed:#?}"
        );
    }
    assert_eq!(validate(&directives, Some(record)), recomputed);
}

#[test]
fn test_reuse_booking_ignores_a_record_of_another_length() {
    let (directives, _) = booked(MIXED);
    // Every transaction claimed balanced: trusted, this would hide the E3001.
    let mut lying = BookingRecord::with_len(directives.len() + 1);
    for i in 0..lying.len() {
        lying.note_residual_zero(i);
    }
    assert_eq!(
        validate(&directives, Some(lying)),
        validate(&directives, None)
    );
}

#[test]
fn test_tracked_accounts_tracks_subtrees_and_named_accounts() {
    let mut tracked = TrackedAccounts::default();
    assert!(!tracked.tracks(&"Assets:Bank".into()));
    tracked.subtree_roots.insert("Assets:Bank".into());
    tracked.named.insert("Liabilities:Card".into());
    for (account, expected) in [
        ("Assets:Bank", true),
        ("Assets:Bank:Checking", true),
        ("Assets:Bank:Checking:Sub", true),
        ("Assets:BankAlias", false),
        ("Assets", false),
        ("Liabilities:Card", true),
        ("Liabilities:Card:Sub", false),
        ("Expenses:Food", false),
    ] {
        // Twice: the second answer comes from the cache.
        for _ in 0..2 {
            assert_eq!(tracked.tracks(&account.into()), expected, "{account}");
        }
    }
}

/// The residual guard is not decoration: a record claiming an unbalanced
/// transaction balanced trips it.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "drift guard of rustledger_booking::Rollback::residual_zero")]
fn test_reuse_booking_residual_drift_guard_trips() {
    let (directives, _) = booked(MIXED);
    let mut lying = BookingRecord::with_len(directives.len());
    for i in 0..lying.len() {
        lying.note_residual_zero(i);
    }
    validate(&directives, Some(lying));
}

/// The inventory guard is not decoration: an untracked reduction booking
/// never applied (the stream is not what booking produced) trips it.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "drift guard of crate::BookingReuse")]
fn test_reuse_booking_inventory_drift_guard_trips() {
    let (mut directives, record) = booked(MIXED);
    // Drop the buy: the sale then reduces lots the account never held.
    directives.retain(
        |d| !matches!(&d.value, Directive::Transaction(t) if t.narration.as_str() == "buy"),
    );
    let _ = record;
    let record = BookingRecord::with_len(directives.len());
    validate(&directives, Some(record));
}
