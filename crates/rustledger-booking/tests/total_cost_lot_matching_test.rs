//! The experimental `use_total_cost_lot_matching` option (beancount#1055,
//! rustledger#3008).
//!
//! A statement reports a lot's basis to the cent. Dividing that rounded total
//! over fractional units gives a per-unit value no lot was booked at, so a
//! sale written `{{100.04 USD}}` finds no lot under exact matching, or finds
//! two when two lots round to it. With the option, a total-only reduction
//! matches the lots whose per-unit cost times the units sold comes to the
//! total within one unit in the total's last place (the purchase and the sale
//! were each rounded, by up to half a unit apiece), keeps the one closest to
//! `total / |units|`, and leaves a tie to the booking method. A sale that
//! takes one lot keeps that lot's per-unit cost (its identity) and weighs the
//! total as written.
//!
//! The first four tests are upstream's own, from beancount#1055's
//! `booking_full_test.py` (the proposer's `tjm/total_cost` branch), expressed
//! on this engine with the same ledgers and the same expectations; the
//! tolerance and two-lot tests after them are the proposer's, from #3008.
//! The rest are synthetic cases in the same HOOL style for what upstream
//! describes but does not test. Upstream's tests that load a whole ledger
//! (the option itself, weights, the product's rounding) are in
//! rustledger-loader's `total_cost_lot_matching_option_test.rs`.

use rust_decimal_macros::dec;
use rustledger_booking::{BookingEngine, BookingError, cost_number_weight};
use rustledger_core::{
    Amount, BookingMethod, Cost, CostNumber, CostSpec, Decimal, NaiveDate, Posting, Transaction,
    naive_date,
};

const LOTS: &str = "Assets:Account1";
const CASH: &str = "Assets:Other";

fn day(year: i32, month: u32, day: u32) -> NaiveDate {
    naive_date(year, month, day).expect("a valid date")
}

/// A lot's per-unit cost, `total / units` divided as beancount (and booking)
/// divide it: 28 significant digits.
fn share(total: Decimal, units: Decimal) -> Decimal {
    rustledger_core::py_div(total, units).expect("representable")
}

fn spec(number: Option<CostNumber>) -> CostSpec {
    CostSpec {
        number,
        currency: Some("USD".into()),
        date: None,
        label: None,
        merge: false,
    }
}

/// `{{total USD}}`.
fn total(total: Decimal) -> CostSpec {
    spec(Some(CostNumber::Total { value: total }))
}

/// `{per_unit USD}`.
fn per_unit(value: Decimal) -> CostSpec {
    spec(Some(CostNumber::PerUnit { value }))
}

/// A transaction moving `units` HOOL at `cost` against `cash` USD.
fn txn(date: NaiveDate, units: Decimal, cost: CostSpec, cash: Decimal) -> Transaction {
    let mut lots = Posting::new(LOTS, Amount::new(units, "HOOL"));
    lots.cost = Some(Box::new(cost));
    Transaction::new(date, "t")
        .with_synthesized_posting(lots)
        .with_synthesized_posting(Posting::new(CASH, Amount::new(cash, "USD")))
}

/// `units` HOOL bought for `{{total USD}}`.
fn buy(date: NaiveDate, units: Decimal, cost: Decimal) -> Transaction {
    txn(date, units, total(cost), -cost)
}

fn engine(method: BookingMethod, on: bool) -> BookingEngine {
    BookingEngine::with_method(method).with_total_cost_lot_matching(on)
}

/// Book, interpolate and apply each transaction in turn, handing back the
/// booked transactions, or the first failure.
fn run(engine: &mut BookingEngine, txns: &[Transaction]) -> Result<Vec<Transaction>, BookingError> {
    txns.iter()
        .map(|t| {
            let mut t = t.clone();
            engine.book_interpolate_apply(&mut t)?;
            Ok(t)
        })
        .collect()
}

/// The booked cost number of the `index`th posting on the lot account.
fn booked_number(txn: &Transaction, index: usize) -> CostNumber {
    txn.postings
        .iter()
        .filter(|p| p.account.as_str() == LOTS)
        .nth(index)
        .and_then(|p| p.cost.as_deref())
        .and_then(|c| c.number)
        .expect("a booked lot posting")
}

/// The booked cost (without the number) of the first lot posting.
fn booked_lot(txn: &Transaction) -> (Option<NaiveDate>, Option<String>) {
    let cost = txn
        .postings
        .iter()
        .find(|p| p.account.as_str() == LOTS)
        .and_then(|p| p.cost.as_deref())
        .expect("a booked lot posting");
    (cost.date, cost.label.clone())
}

/// The account's lots as `(units, per-unit cost, date)`, in slot order.
fn lots(engine: &BookingEngine) -> Vec<(Decimal, Decimal, Option<NaiveDate>)> {
    engine
        .inventory(&LOTS.into())
        .map(|inv| {
            inv.positions()
                .filter(|p| !p.is_empty())
                .map(|p| {
                    let cost = p.cost.as_ref().expect("held at cost");
                    (p.units.number, cost.number, cost.date)
                })
                .collect()
        })
        .unwrap_or_default()
}

fn inventory_error(err: &BookingError) -> &rustledger_core::BookingError {
    match err {
        BookingError::Inventory(e) => &e.error,
        other => panic!("expected an inventory error, got {other:?}"),
    }
}

/// What a booked lot posting weighs, by the canonical weight.
fn weight(txn: &Transaction, index: usize) -> Decimal {
    let posting = txn
        .postings
        .iter()
        .filter(|p| p.account.as_str() == LOTS)
        .nth(index)
        .expect("a lot posting");
    let units = posting.amount().expect("booked units").number;
    cost_number_weight(units, &booked_number(txn, index)).expect("in range")
}

// ===== Upstream's tests (beancount#1055, `booking_full_test.py`) =====

/// `test_reduce__total_cost__rounds_dividend_reinvestment_lot`: a dividend
/// reinvestment bought 1.234 HOOL for 123.45 USD, a per-unit cost of
/// `100.0405186385737439222042139`; the sale of one share states its basis to
/// the cent, 100.04 USD, which no lot is booked at.
#[test]
fn test_total_cost_lot_matching_rounded_total_over_fractional_units_finds_its_lot() {
    let sale = txn(
        day(2015, 10, 2),
        dec!(-1),
        CostSpec {
            date: Some(day(2015, 10, 1)),
            ..total(dec!(100.04))
        },
        dec!(100.04),
    );
    let ledger = [buy(day(2015, 10, 1), dec!(1.234), dec!(123.45)), sale];

    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("the sale finds its lot");

    // The augmentation keeps its total, as rledger always has (#1026).
    assert_eq!(booked_number(&booked[0], 0).total(), Some(dec!(123.45)));
    let lot_cost = share(dec!(123.45), dec!(1.234));
    assert_eq!(lot_cost, dec!(100.0405186385737439222042139));
    // The sale: the lot's per-unit cost and date, the total as written.
    let sold = booked_number(&booked[1], 0);
    assert_eq!(sold.per_unit(), Some(lot_cost));
    assert_eq!(sold.total(), Some(dec!(100.04)));
    assert_eq!(booked_lot(&booked[1]).0, Some(day(2015, 10, 1)));
    assert_eq!(weight(&booked[1], 0), dec!(-100.04));
    // `I("0.234 HOOL {100.0405186385737439222042139 USD, 2015-10-01}")`.
    assert_eq!(
        lots(&on),
        vec![(dec!(0.234), lot_cost, Some(day(2015, 10, 1)))]
    );

    // Without the option the sale finds no lot, as before.
    let err = run(&mut engine(BookingMethod::Strict, false), &ledger).expect_err("exact matching");
    assert!(
        matches!(
            inventory_error(&err),
            rustledger_core::BookingError::NoMatchingLot { .. }
        ),
        "{err:?}"
    );
}

/// `test_reduce__total_cost__disambiguates_rounded_lots`: two lots bought the
/// same day both round to 329.50 USD a share. The closest to 329.50 is the
/// first (329.4966…, against the second's 329.495), so STRICT has one match.
#[test]
fn test_total_cost_lot_matching_prefers_the_closest_implied_unit_cost() {
    let ledger = [
        buy(day(2015, 6, 25), dec!(3), dec!(988.49)),
        buy(day(2015, 6, 25), dec!(4), dec!(1317.98)),
        txn(
            day(2015, 10, 2),
            dec!(-1),
            total(dec!(329.50)),
            dec!(329.50),
        ),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("the closest lot is the match");

    let first = share(dec!(988.49), dec!(3));
    assert_eq!(first, dec!(329.4966666666666666666666667));
    let sold = booked_number(&booked[2], 0);
    assert_eq!(sold.per_unit(), Some(first));
    assert_eq!(sold.total(), Some(dec!(329.50)));
    assert_eq!(weight(&booked[2], 0), dec!(-329.50));
    // `I("2 HOOL {329.4966… USD, 2015-06-25}, 4 HOOL {329.495 USD, 2015-06-25}")`.
    assert_eq!(
        lots(&on),
        vec![
            (dec!(2), first, Some(day(2015, 6, 25))),
            (dec!(4), dec!(329.495), Some(day(2015, 6, 25))),
        ]
    );

    // Exact matching finds neither: 329.50 is no lot's per-unit cost.
    let err = run(&mut engine(BookingMethod::Strict, false), &ledger).expect_err("exact matching");
    assert!(matches!(
        inventory_error(&err),
        rustledger_core::BookingError::NoMatchingLot { .. }
    ));
}

/// The two lots of upstream's tie: 99.996 and 100.004 USD a share, each 0.004
/// from the 100.00 the sale implies.
fn equidistant_ledger() -> [Transaction; 3] {
    [
        buy(day(2015, 6, 25), dec!(250), dec!(24999.00)),
        buy(day(2015, 9, 24), dec!(250), dec!(25001.00)),
        txn(
            day(2015, 10, 2),
            dec!(-1),
            total(dec!(100.00)),
            dec!(100.00),
        ),
    ]
}

/// `test_reduce__total_cost__equidistant_lots__strict_is_ambiguous`: both
/// lots are equally close, so both stay, and STRICT refuses to choose.
#[test]
fn test_total_cost_lot_matching_equidistant_lots_strict_is_ambiguous() {
    let mut on = engine(BookingMethod::Strict, true);
    let err = run(&mut on, &equidistant_ledger()).expect_err("a tie under STRICT");
    assert!(
        matches!(
            inventory_error(&err),
            rustledger_core::BookingError::AmbiguousMatch { num_matches: 2, .. }
        ),
        "{err:?}"
    );
    // The failed sale changed nothing.
    assert_eq!(
        lots(&on),
        vec![
            (dec!(250), dec!(99.996), Some(day(2015, 6, 25))),
            (dec!(250), dec!(100.004), Some(day(2015, 9, 24))),
        ]
    );
}

/// `test_reduce__total_cost__equidistant_lots__fifo_selects_oldest`: the same
/// tie under FIFO takes the oldest lot.
#[test]
fn test_total_cost_lot_matching_equidistant_lots_fifo_selects_oldest() {
    let mut on = engine(BookingMethod::Fifo, true);
    let booked = run(&mut on, &equidistant_ledger()).expect("FIFO breaks the tie");
    let sold = booked_number(&booked[2], 0);
    assert_eq!(sold.per_unit(), Some(dec!(99.996)));
    assert_eq!(sold.total(), Some(dec!(100.00)));
    assert_eq!(booked_lot(&booked[2]).0, Some(day(2015, 6, 25)));
    assert_eq!(weight(&booked[2], 0), dec!(-100.00));
    assert_eq!(
        lots(&on),
        vec![
            (dec!(249), dec!(99.996), Some(day(2015, 6, 25))),
            (dec!(250), dec!(100.004), Some(day(2015, 9, 24))),
        ]
    );
}

// ===== The proposer's tests from #3008 =====

/// `test_total_cost_matching_tolerance_is_bounded_and_opt_in`: two shares
/// bought for `{{200.00 USD, 2015-09-29}}`, one sold. The purchase and the
/// sale were each rounded to the cent, so together they may be a whole cent
/// apart: 100.01 matches the 100.00 lot, 100.02 does not, and 100.010, a
/// total stated to the tenth of a cent, allows only that much. Off, the sale
/// matches exactly, and 100.01 is no lot's cost.
#[test]
fn test_total_cost_lot_matching_tolerance_is_bounded_and_opt_in() {
    for (on, stated, accepted) in [
        (true, dec!(100.01), true),
        (true, dec!(100.02), false),
        (true, dec!(100.010), false),
        (false, dec!(100.01), false),
    ] {
        let ledger = [
            txn(
                day(2015, 9, 29),
                dec!(2),
                CostSpec {
                    date: Some(day(2015, 9, 29)),
                    ..total(dec!(200.00))
                },
                dec!(-200.00),
            ),
            txn(
                day(2015, 10, 14),
                dec!(-1),
                CostSpec {
                    date: Some(day(2015, 9, 29)),
                    ..total(stated)
                },
                stated,
            ),
        ];
        let mut engine = engine(BookingMethod::Strict, on);
        match run(&mut engine, &ledger) {
            Ok(booked) => {
                assert!(accepted, "{on} {stated}: accepted");
                let sold = booked_number(&booked[1], 0);
                assert_eq!(sold.per_unit(), Some(dec!(100.00)), "{on} {stated}");
                assert_eq!(sold.total(), Some(stated), "{on} {stated}");
                assert_eq!(weight(&booked[1], 0), -stated, "{on} {stated}");
                assert_eq!(
                    lots(&engine),
                    vec![(dec!(1), dec!(100.00), Some(day(2015, 9, 29)))]
                );
            }
            Err(err) => {
                assert!(!accepted, "{on} {stated}: {err:?}");
                // A reduction error, as upstream's `ReductionError`.
                assert!(
                    matches!(
                        inventory_error(&err),
                        rustledger_core::BookingError::NoMatchingLot { .. }
                    ),
                    "{on} {stated}: {err:?}"
                );
            }
        }
    }
}

/// The window's edge, on both sides of the product: exactly one unit in the
/// total's last place away matches, and 1e-28 further does not. Three shares
/// at 0.34 come to 1.02, a cent from 1.01 and from 1.03. Three at
/// `0.3366666666666666666666666667` come to `1.0100000000000000000000000001`,
/// a hair over a cent from 1.00 and a hair under it from 1.02; three at
/// `0.3333333333333333333333333333` to `0.9999999999999999999999999999`, a
/// hair over a cent from 1.01 and a hair under it from 0.99.
#[test]
fn test_total_cost_lot_matching_tolerance_edge_is_inclusive_and_exact() {
    for (lot_cost, stated, matches) in [
        (dec!(0.34), dec!(1.01), true),
        (dec!(0.34), dec!(1.03), true),
        (dec!(0.34), dec!(1.00), false),
        (dec!(0.34), dec!(1.04), false),
        (dec!(0.3366666666666666666666666667), dec!(1.00), false),
        (dec!(0.3366666666666666666666666667), dec!(1.02), true),
        (dec!(0.3333333333333333333333333333), dec!(1.01), false),
        (dec!(0.3333333333333333333333333333), dec!(0.99), true),
    ] {
        let ledger = [
            txn(
                day(2015, 6, 25),
                dec!(3),
                per_unit(lot_cost),
                -(lot_cost * dec!(3)),
            ),
            txn(day(2015, 10, 2), dec!(-3), total(stated), stated),
        ];
        let result = run(&mut engine(BookingMethod::Strict, true), &ledger);
        assert_eq!(
            result.is_ok(),
            matches,
            "{lot_cost} -> {stated}: {result:?}"
        );
    }
}

/// The proposer's two-lot example from #3008: two lots bought the same day,
/// and a sale of 0.1485 shares stated as 1.88 USD. The first lot's per-unit
/// cost, `2.10 / 0.1650 = 12.72727272727272727272727273`, comes to
/// `1.890000000000000000000000000405` for those shares: a hair more than a
/// cent from 1.88, so exactly it does not match. Rounded to 28 significant
/// digits first it would be exactly a cent off, and match. Only the second
/// lot, bought as those very shares for 1.88, matches; the sale takes it,
/// weighs 1.88, and leaves the first lot whole.
#[test]
fn test_total_cost_lot_matching_exact_product_excludes_the_lot_a_cent_and_a_hair_away() {
    let ledger = [
        buy(day(2013, 2, 1), dec!(0.1650), dec!(2.10)),
        buy(day(2013, 2, 1), dec!(0.1485), dec!(1.88)),
        txn(
            day(2015, 7, 27),
            dec!(-0.1485),
            CostSpec {
                date: Some(day(2013, 2, 1)),
                ..total(dec!(1.88))
            },
            dec!(1.88),
        ),
    ];
    let first = share(dec!(2.10), dec!(0.1650));
    let second = share(dec!(1.88), dec!(0.1485));
    assert_eq!(first, dec!(12.72727272727272727272727273));
    assert_eq!(second, dec!(12.65993265993265993265993266));
    let big = |d: Decimal| rustledger_core::to_bigdecimal(d);
    let exact = big(first) * big(dec!(0.1485));
    assert_eq!(
        exact,
        "1.890000000000000000000000000405"
            .parse::<bigdecimal::BigDecimal>()
            .expect("a number")
    );
    // Exactly, a hair more than a cent from 1.88. Rounded to 28 significant
    // digits first (beancount's context), exactly a cent, which would match.
    assert!((&exact - big(dec!(1.88))) > big(dec!(0.01)));
    assert_eq!(exact.with_prec(28) - big(dec!(1.88)), big(dec!(0.01)));

    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("only the second lot matches");
    let sold = booked_number(&booked[2], 0);
    assert_eq!(sold.per_unit(), Some(second));
    assert_eq!(sold.total(), Some(dec!(1.88)));
    assert_eq!(weight(&booked[2], 0), dec!(-1.88));
    // The cash leg, 1.88, balances the 1.88 the sale weighs: no gain, since
    // the second lot's basis for those shares is the 1.88 it was bought for.
    assert_eq!(
        lots(&on),
        vec![(dec!(0.1650), first, Some(day(2013, 2, 1)))]
    );
    // FIFO too: one lot matches, so there is no tie for the method to break.
    let mut fifo = engine(BookingMethod::Fifo, true);
    let booked = run(&mut fifo, &ledger).expect("only the second lot matches");
    assert_eq!(booked_number(&booked[2], 0).per_unit(), Some(second));
}

// ===== Synthetic cases in the same style =====

/// The other ordered methods break the same tie their own way: LIFO takes the
/// newest lot, HIFO the dearest. Both are the 100.004 lot here.
#[test]
fn test_total_cost_lot_matching_equidistant_lots_lifo_and_hifo_take_the_newer_dearer_lot() {
    for method in [BookingMethod::Lifo, BookingMethod::Hifo] {
        let mut on = engine(method, true);
        let booked = run(&mut on, &equidistant_ledger()).expect("the method breaks the tie");
        let sold = booked_number(&booked[2], 0);
        assert_eq!(sold.per_unit(), Some(dec!(100.004)), "{method:?}");
        assert_eq!(sold.total(), Some(dec!(100.00)), "{method:?}");
        assert_eq!(
            booked_lot(&booked[2]).0,
            Some(day(2015, 9, 24)),
            "{method:?}"
        );
    }
}

/// A tie the sale empties entirely is no choice at all: STRICT's total-match
/// exception takes both lots, as it would any two matches it drains. A sale
/// split over lots keeps no stated total (beancount#1055 clears it there);
/// each part weighs its own lot.
#[test]
fn test_total_cost_lot_matching_tie_drained_whole_splits_without_a_stated_total() {
    let ledger = [
        buy(day(2015, 6, 25), dec!(1), dec!(99.99)),
        buy(day(2015, 9, 24), dec!(1), dec!(100.01)),
        txn(day(2015, 10, 2), dec!(-2), total(dec!(200.0)), dec!(200.0)),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("the whole tie is sold");
    assert_eq!(booked_number(&booked[2], 0).total(), None);
    assert_eq!(booked_number(&booked[2], 1).total(), None);
    assert_eq!(weight(&booked[2], 0) + weight(&booked[2], 1), dec!(-200.00));
    assert!(lots(&on).is_empty());
}

/// Nothing comes to within a cent of the stated total: the sale finds no lot,
/// as it would without the option.
#[test]
fn test_total_cost_lot_matching_no_lot_within_a_unit_of_the_total() {
    let ledger = [
        buy(day(2015, 10, 1), dec!(1.234), dec!(123.45)),
        // The lot's share comes to 100.0405…; 100.06 is nearly two cents off.
        txn(
            day(2015, 10, 2),
            dec!(-1),
            total(dec!(100.06)),
            dec!(100.06),
        ),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let err = run(&mut on, &ledger).expect_err("no lot within a cent of 100.06");
    assert!(matches!(
        inventory_error(&err),
        rustledger_core::BookingError::NoMatchingLot { .. }
    ));
    assert_eq!(lots(&on).len(), 1);
}

/// The precision is the total's own, never assumed: the 100.0405186… share
/// is within a unit of 100 or 101 at the dollar, 100.0 at the dime, 100.04 or
/// 100.05 at the cent, 100.040 or 100.041 at three places and 100.0405 or
/// 100.0406 at four, and of nothing a unit further.
#[test]
fn test_total_cost_lot_matching_reads_the_precision_from_the_total() {
    for (stated, matches) in [
        (dec!(100), true),
        (dec!(101), true),
        (dec!(102), false),
        (dec!(100.0), true),
        (dec!(100.2), false),
        (dec!(100.04), true),
        (dec!(100.05), true),
        (dec!(100.06), false),
        (dec!(100.041), true),
        (dec!(100.040), true),
        (dec!(100.039), false),
        (dec!(100.0405), true),
        (dec!(100.0406), true),
        (dec!(100.0404), false),
        (dec!(100.0407), false),
    ] {
        let ledger = [
            buy(day(2015, 10, 1), dec!(1.234), dec!(123.45)),
            txn(day(2015, 10, 2), dec!(-1), total(stated), stated),
        ];
        let result = run(&mut engine(BookingMethod::Strict, true), &ledger);
        assert_eq!(result.is_ok(), matches, "{stated}: {result:?}");
    }
}

/// A rounded total over more units than one: the sale of 0.6 of the lot.
#[test]
fn test_total_cost_lot_matching_partial_fractional_sale() {
    // 1.763 HOOL for 300.00 USD is 170.1644923… a share, and 0.6 of them
    // come to 102.0986954…, stated to the cent as 102.10.
    let ledger = [
        buy(day(2015, 10, 1), dec!(1.763), dec!(300.00)),
        txn(
            day(2015, 10, 2),
            dec!(-0.6),
            total(dec!(102.10)),
            dec!(102.10),
        ),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("the share rounds to 102.10");
    let lot_cost = share(dec!(300.00), dec!(1.763));
    assert_eq!(booked_number(&booked[1], 0).per_unit(), Some(lot_cost));
    assert_eq!(weight(&booked[1], 0), dec!(-102.10));
    assert_eq!(
        lots(&on),
        vec![(dec!(1.163), lot_cost, Some(day(2015, 10, 1)))]
    );
}

/// A per-unit sale beside a total-cost sale in one transaction: the per-unit
/// one still names its lot exactly, the option governs only the total-only
/// one, and each weighs what it states.
#[test]
fn test_total_cost_lot_matching_mixed_per_unit_and_total_postings() {
    let mut sale = txn(
        day(2015, 10, 2),
        dec!(-1),
        per_unit(dec!(329.495)),
        dec!(658.995),
    );
    let mut by_total = Posting::new(LOTS, Amount::new(dec!(-1), "HOOL"));
    by_total.cost = Some(Box::new(total(dec!(329.50))));
    sale.postings
        .insert(1, rustledger_core::Spanned::synthesized(by_total));
    let ledger = [
        buy(day(2015, 6, 25), dec!(3), dec!(988.49)),
        buy(day(2015, 6, 25), dec!(4), dec!(1317.98)),
        sale,
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("both sales find their lots");

    let first = share(dec!(988.49), dec!(3));
    assert_eq!(
        booked_number(&booked[2], 0),
        CostNumber::PerUnit {
            value: dec!(329.495)
        }
    );
    assert_eq!(booked_number(&booked[2], 1).per_unit(), Some(first));
    assert_eq!(booked_number(&booked[2], 1).total(), Some(dec!(329.50)));
    assert_eq!(
        weight(&booked[2], 0) + weight(&booked[2], 1),
        dec!(-658.995)
    );
    assert_eq!(
        lots(&on),
        vec![
            (dec!(2), first, Some(day(2015, 6, 25))),
            (dec!(3), dec!(329.495), Some(day(2015, 6, 25))),
        ]
    );
}

/// Two shares of a lot sold in one transaction, each stated to the cent:
/// weighed at the lot's per-unit cost they leave 0.0067 USD unbalanced, more
/// than the 0.005 the cash leg tolerates; weighed at their stated totals they
/// balance exactly. The weight is the total as written.
#[test]
fn test_total_cost_lot_matching_weighs_the_stated_total() {
    let mut sale = txn(
        day(2015, 10, 2),
        dec!(-1),
        total(dec!(333.33)),
        dec!(666.66),
    );
    let mut again = Posting::new(LOTS, Amount::new(dec!(-1), "HOOL"));
    again.cost = Some(Box::new(total(dec!(333.33))));
    sale.postings
        .insert(1, rustledger_core::Spanned::synthesized(again));
    let ledger = [buy(day(2015, 6, 25), dec!(3), dec!(1000.00)), sale];

    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("both shares find the lot");
    let lot_cost = share(dec!(1000.00), dec!(3));
    for index in 0..2 {
        assert_eq!(booked_number(&booked[1], index).per_unit(), Some(lot_cost));
        assert_eq!(weight(&booked[1], index), dec!(-333.33));
    }
    let residual = dec!(666.66) + weight(&booked[1], 0) + weight(&booked[1], 1);
    assert_eq!(residual, Decimal::ZERO);
    // What the lot's per-unit cost would have weighed instead.
    let at_lot_cost = dec!(666.66) - lot_cost * dec!(2);
    assert!(at_lot_cost.abs() > dec!(0.005), "{at_lot_cost}");
    assert_eq!(lots(&on), vec![(dec!(1), lot_cost, Some(day(2015, 6, 25)))]);
}

/// Total cost stays out of lot identity. Two lots at the same per-unit cost,
/// bought for different totals, are the same lot to every spec: the sale
/// takes the older under STRICT's rule for indistinguishable lots, and is
/// booked at the lot's own cost, date and label, which `apply` re-selects it
/// by. The inventory's lots carry no total in their identity (`Cost`).
#[test]
fn test_total_cost_lot_matching_keeps_total_out_of_lot_identity() {
    let ledger = [
        buy(day(2015, 6, 25), dec!(1), dec!(100.00)),
        buy(day(2015, 6, 25), dec!(2), dec!(200.00)),
        txn(
            day(2015, 10, 2),
            dec!(-1),
            total(dec!(100.00)),
            dec!(100.00),
        ),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("indistinguishable lots");
    let sold = booked_number(&booked[2], 0);
    assert_eq!(sold.per_unit(), Some(dec!(100)));
    assert_eq!(booked_lot(&booked[2]), (Some(day(2015, 6, 25)), None));
    let identity = Cost::new(dec!(100), "USD").with_date(day(2015, 6, 25));
    let held: Vec<(Decimal, Cost)> = on
        .inventory(&LOTS.into())
        .expect("the account")
        .positions()
        .filter(|p| !p.is_empty())
        .map(|p| (p.units.number, p.cost.clone().expect("at cost")))
        .collect();
    assert_eq!(held, vec![(dec!(2), identity)]);
}

/// The spec's other fields still filter: a label names its lot even when
/// another lot is closer to the stated total.
#[test]
fn test_total_cost_lot_matching_respects_the_label() {
    let labeled = |date, units, cost, label: &str| {
        txn(
            date,
            units,
            CostSpec {
                label: Some(label.to_string()),
                ..total(cost)
            },
            -cost,
        )
    };
    let ledger = [
        labeled(day(2015, 6, 25), dec!(3), dec!(988.49), "a"),
        labeled(day(2015, 6, 25), dec!(4), dec!(1317.98), "b"),
        txn(
            day(2015, 10, 2),
            dec!(-1),
            CostSpec {
                label: Some("b".to_string()),
                ..total(dec!(329.50))
            },
            dec!(329.50),
        ),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("the labeled lot");
    assert_eq!(booked_number(&booked[2], 0).per_unit(), Some(dec!(329.495)));
    assert_eq!(booked_lot(&booked[2]).1.as_deref(), Some("b"));
}

/// `{# T}` is a total-only spec too (beancount#1055's `number_per == 0`).
#[test]
fn test_total_cost_lot_matching_governs_a_zero_per_unit_compound_spec() {
    let ledger = [
        buy(day(2015, 10, 1), dec!(1.234), dec!(123.45)),
        txn(
            day(2015, 10, 2),
            dec!(-1),
            spec(Some(CostNumber::Compound {
                per_unit: Decimal::ZERO,
                total: dec!(100.04),
            })),
            dec!(100.04),
        ),
    ];
    let mut on = engine(BookingMethod::Strict, true);
    let booked = run(&mut on, &ledger).expect("the share rounds to 100.04");
    assert_eq!(weight(&booked[1], 0), dec!(-100.04));
    assert_eq!(lots(&on)[0].0, dec!(0.234));
}

/// With the option off, booking is what it was: every case above books
/// exactly as an engine that was never told about the option books it.
#[test]
fn test_total_cost_lot_matching_off_books_as_without_the_option() {
    let exact = [
        buy(day(2015, 6, 25), dec!(3), dec!(1000.00)),
        // 1000.00 / 3 over 3: the exact per-unit, the one sale exact matching
        // finds.
        txn(
            day(2015, 10, 2),
            dec!(-3),
            total(dec!(1000.00)),
            dec!(1000.00),
        ),
    ];
    let ledgers: Vec<Vec<Transaction>> = vec![
        exact.to_vec(),
        equidistant_ledger().to_vec(),
        vec![
            buy(day(2015, 10, 1), dec!(1.234), dec!(123.45)),
            txn(
                day(2015, 10, 2),
                dec!(-1),
                total(dec!(100.04)),
                dec!(100.04),
            ),
        ],
    ];
    for method in [BookingMethod::Strict, BookingMethod::Fifo] {
        for ledger in &ledgers {
            let mut off = engine(method, false);
            let mut never = BookingEngine::with_method(method);
            let a = run(&mut off, ledger);
            let b = run(&mut never, ledger);
            assert_eq!(format!("{a:?}"), format!("{b:?}"), "{method:?}");
            assert_eq!(lots(&off), lots(&never), "{method:?}");
        }
    }
    // And the exact sale books as it always has: at the lot's whole total
    // (#2425), with the option on or off.
    let booked = run(&mut engine(BookingMethod::Strict, false), &exact).expect("exact");
    assert_eq!(booked_number(&booked[1], 0).total(), Some(dec!(1000.00)));
    let booked = run(&mut engine(BookingMethod::Strict, true), &exact).expect("exact");
    assert_eq!(booked_number(&booked[1], 0).total(), Some(dec!(1000.00)));
}

/// AVERAGE and NONE select no lot by cost, so the option leaves them alone.
#[test]
fn test_total_cost_lot_matching_leaves_average_and_none_alone() {
    let ledger = [
        buy(day(2015, 10, 1), dec!(1.234), dec!(123.45)),
        txn(
            day(2015, 10, 2),
            dec!(-1),
            total(dec!(100.04)),
            dec!(100.04),
        ),
    ];
    for method in [BookingMethod::Average, BookingMethod::None] {
        let mut on = engine(method, true);
        let mut off = engine(method, false);
        let a = run(&mut on, &ledger);
        let b = run(&mut off, &ledger);
        assert_eq!(format!("{a:?}"), format!("{b:?}"), "{method:?}");
        assert_eq!(lots(&on), lots(&off), "{method:?}");
    }
}
