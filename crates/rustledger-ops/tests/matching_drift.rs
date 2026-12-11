//! Drift guard for decision 25: `rledger verify` (statement lines against
//! entries, `settlement::match_lines`) and `rledger extract` (feed rows
//! against the ledger, `dedup::find_import_duplicates` with a date
//! tolerance) must agree on which (date, amount) pairs can be the same
//! transaction. Both call `matching::date_amount_match`; this pins that
//! neither grows its own copy of the rule.

use proptest::prelude::*;
use rust_decimal::Decimal;
use rustledger_core::{Amount, NaiveDate, Posting, Transaction};
use rustledger_ops::dedup::{FuzzyDedupConfig, find_import_duplicates};
use rustledger_ops::matching::date_amount_match;
use rustledger_ops::settlement::match_lines;

const CARD: &str = "Liabilities:Card";

fn date(day: i64) -> NaiveDate {
    let start: NaiveDate = "2026-11-01".parse().unwrap();
    start.checked_add(jiff::Span::new().days(day)).unwrap()
}

fn txn(day: i64, cents: i64) -> Transaction {
    Transaction::new(date(day), "SAME TEXT")
        .with_synthesized_posting(Posting::new(
            CARD,
            Amount::new(Decimal::new(cents, 2), "USD"),
        ))
        .with_synthesized_posting(Posting::auto("Expenses:Unknown"))
}

/// Whether `extract`'s dedup takes the feed row (`new_day`) for the ledger
/// entry (`old_day`).
fn extract_pairs(
    new_day: i64,
    new_cents: i64,
    old_day: i64,
    old_cents: i64,
    tolerance: u32,
) -> bool {
    let (new, old) = (txn(new_day, new_cents), txn(old_day, old_cents));
    !find_import_duplicates(
        &[&new],
        &[&old],
        Some(CARD),
        &FuzzyDedupConfig {
            date_tolerance_days: tolerance,
            ..FuzzyDedupConfig::default()
        },
    )
    .is_empty()
}

/// Whether `verify` pairs the statement line (`line_day`) with the entry.
fn verify_pairs(
    line_day: i64,
    line_cents: i64,
    entry_day: i64,
    entry_cents: i64,
    tolerance: u32,
) -> bool {
    let m = match_lines(
        &[(date(line_day), Decimal::new(line_cents, 2))],
        &[(date(entry_day), Decimal::new(entry_cents, 2))],
        tolerance,
    );
    !m.matched.is_empty()
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    #[test]
    fn verify_and_extract_agree_on_which_pairs_match(
        a_day in 0i64..20,
        b_day in 0i64..20,
        a_cents in prop::sample::select(vec![-6000i64, -4000, 1500]),
        b_cents in prop::sample::select(vec![-6000i64, -4000, 1500]),
        tolerance in 1u32..6,
    ) {
        let canonical = date_amount_match(
            Decimal::new(a_cents, 2),
            &[date(a_day)],
            Decimal::new(b_cents, 2),
            &[date(b_day)],
            tolerance,
        )
        .is_some();
        prop_assert_eq!(verify_pairs(a_day, a_cents, b_day, b_cents, tolerance), canonical);
        prop_assert_eq!(extract_pairs(a_day, a_cents, b_day, b_cents, tolerance), canonical);
    }
}

#[test]
fn test_repro_shape_both_commands_pair_two_days_apart() {
    // The finding behind decision 25: a hand entry on the 20th, the feed's
    // posting on the 18th, -60.00 on the card.
    assert!(verify_pairs(19, -6000, 17, -6000, 3));
    assert!(extract_pairs(17, -6000, 19, -6000, 3));
    assert!(!verify_pairs(19, -6000, 15, -6000, 3));
    assert!(!extract_pairs(15, -6000, 19, -6000, 3));
}
