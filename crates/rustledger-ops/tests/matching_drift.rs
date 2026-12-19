//! Drift guard for decisions 25 and 27: `rledger verify` (statement lines
//! against entries, `settlement::match_lines_dated`) and `rledger extract`
//! (feed rows against the ledger, `dedup::find_import_duplicates` with a
//! date tolerance) must agree on which pairs can be the same transaction,
//! comparing each side's own date and its `rledger-transacted:` purchase date. Both
//! call `matching::date_amount_match`; this pins that neither grows its own
//! copy of the rule.

use proptest::prelude::*;
use rust_decimal::Decimal;
use rustledger_core::{Amount, MetaValue, NaiveDate, Posting, Transaction};
use rustledger_ops::dedup::{FuzzyDedupConfig, find_import_duplicates};
use rustledger_ops::matching::date_amount_match;
use rustledger_ops::settlement::match_lines_dated;

const CARD: &str = "Liabilities:Card";

fn date(day: i64) -> NaiveDate {
    let start: NaiveDate = "2026-11-01".parse().unwrap();
    start.checked_add(jiff::Span::new().days(day)).unwrap()
}

/// One side: its date, its `rledger-transacted:` date if any, its cents.
type Side = (i64, Option<i64>, i64);

fn dates((day, transacted, _): Side) -> Vec<NaiveDate> {
    std::iter::once(date(day))
        .chain(transacted.map(date))
        .collect()
}

fn txn((day, transacted, cents): Side) -> Transaction {
    let mut t = Transaction::new(date(day), "SAME TEXT")
        .with_synthesized_posting(Posting::new(
            CARD,
            Amount::new(Decimal::new(cents, 2), "USD"),
        ))
        .with_synthesized_posting(Posting::auto("Expenses:Unknown"));
    if let Some(d) = transacted {
        t.meta.insert(
            rustledger_ops::settlement::TRANSACTED_KEY,
            MetaValue::Date(date(d)),
        );
    }
    t
}

/// Whether `extract`'s dedup takes the feed row for the ledger entry.
fn extract_pairs(new: Side, old: Side, tolerance: u32) -> bool {
    let (new, old) = (txn(new), txn(old));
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

/// Whether `verify` pairs the statement line with the entry.
fn verify_pairs(line: Side, entry: Side, tolerance: u32) -> bool {
    let m = match_lines_dated(
        &[(dates(line), Decimal::new(line.2, 2))],
        &[(dates(entry), Decimal::new(entry.2, 2))],
        tolerance,
    );
    !m.matched.is_empty()
}

fn side() -> impl Strategy<Value = Side> {
    (
        0i64..20,
        proptest::option::of(0i64..20),
        prop::sample::select(vec![-6000i64, -4000, 1500]),
    )
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    #[test]
    fn verify_and_extract_agree_on_which_pairs_match(
        a in side(),
        b in side(),
        tolerance in 1u32..6,
    ) {
        let canonical = date_amount_match(
            Decimal::new(a.2, 2),
            &dates(a),
            Decimal::new(b.2, 2),
            &dates(b),
            tolerance,
        )
        .is_some();
        prop_assert_eq!(verify_pairs(a, b, tolerance), canonical);
        prop_assert_eq!(extract_pairs(a, b, tolerance), canonical);
    }
}

#[test]
fn test_repro_shape_both_commands_pair_two_days_apart() {
    // The finding behind decision 25: a hand entry on the 20th, the feed's
    // posting on the 18th, -60.00 on the card.
    assert!(verify_pairs((19, None, -6000), (17, None, -6000), 3));
    assert!(extract_pairs((17, None, -6000), (19, None, -6000), 3));
    assert!(!verify_pairs((19, None, -6000), (15, None, -6000), 3));
    assert!(!extract_pairs((15, None, -6000), (19, None, -6000), 3));
}

#[test]
fn test_transacted_dates_count_on_both_sides() {
    // Decision 27: a receipt entered on the 1st, posted on the 5th with a
    // purchase date of the 1st. Four days apart by posting date alone.
    let receipt = (0, None, -2500);
    let line = (4, Some(0), -2500);
    assert!(verify_pairs(line, receipt, 3));
    assert!(extract_pairs(line, receipt, 3));
    // Without the purchase date, neither pairs them.
    assert!(!verify_pairs((4, None, -2500), receipt, 3));
    assert!(!extract_pairs((4, None, -2500), receipt, 3));
}
