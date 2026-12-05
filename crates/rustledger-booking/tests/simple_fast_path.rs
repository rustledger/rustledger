//! The simple fast path (`is_simple` in `book.rs`) against the general path.
//!
//! A transaction whose every units number and price is written and which
//! carries no cost spec skips tolerances, marks and interpolation, and is
//! applied without `apply`'s classification. Booking must not be able to tell:
//! the booked transaction, the verdict handed to the validator
//! (`residual_zero`), the gains, the error and every inventory must come out
//! as the general path makes them, on a ledger that mixes such transactions
//! with ones that are not (lots at cost, reductions, elided amounts, numbers
//! without a currency), including numbers at the edge of `Decimal`'s range.
//!
//! Debug builds also assert this on every simple transaction they book; this
//! test is what holds it in release builds, and drives shapes the corpus does
//! not have.

use proptest::prelude::*;
use rust_decimal_macros::dec;
use rustledger_booking::BookingEngine;
use rustledger_core::{
    Amount, BookingMethod, CostNumber, CostSpec, Decimal, IncompleteAmount, Posting,
    PriceAnnotation, Span, Spanned, Transaction,
};

const ACCOUNTS: [&str; 3] = ["Assets:A", "Assets:B", "Assets:Stock"];
const CURRENCIES: [&str; 3] = ["USD", "EUR", "HOOL"];

fn number() -> impl Strategy<Value = Decimal> {
    prop_oneof![
        4 => prop::sample::select(vec![
            dec!(0),
            dec!(0.00),
            dec!(1),
            dec!(-1),
            dec!(2.5),
            dec!(-2.50),
            dec!(0.71),
            dec!(-0.71),
            dec!(3.333),
            dec!(10),
            dec!(-10.000),
        ]),
        2 => (-2000_i64..2000, 0_u32..4).prop_map(|(m, s)| Decimal::new(m, s)),
        // Past the engine's magnitude bound, at its ceiling, and either side.
        1 => prop::sample::select(vec![
            dec!(1000000000000000000000000000),
            dec!(-1000000000000000000000000000),
            dec!(70000000000000000000000000000),
            dec!(-70000000000000000000000000000),
            Decimal::MAX,
            Decimal::MIN,
        ]),
    ]
}

fn account() -> impl Strategy<Value = &'static str> {
    prop::sample::select(ACCOUNTS.to_vec())
}

fn currency() -> impl Strategy<Value = &'static str> {
    prop::sample::select(CURRENCIES.to_vec())
}

/// A posting `is_simple` admits: units written, price written or absent.
fn simple_posting() -> impl Strategy<Value = Posting> {
    (
        account(),
        number(),
        currency(),
        prop::option::of((number(), currency(), any::<bool>())),
    )
        .prop_map(|(account, n, c, price)| {
            let posting = Posting::new(account, Amount::new(n, c));
            match price {
                None => posting,
                Some((p, pc, true)) => {
                    posting.with_price(PriceAnnotation::unit(Amount::new(p, pc)))
                }
                Some((p, pc, false)) => {
                    posting.with_price(PriceAnnotation::total(Amount::new(p, pc)))
                }
            }
        })
}

/// A posting that takes the general path: at cost, elided, a units number
/// with no currency, a currency with no number, or a price with no currency.
fn general_posting() -> impl Strategy<Value = Posting> {
    prop_oneof![
        (number(), prop::sample::select(vec![dec!(10), dec!(12.50)])).prop_map(|(n, cost)| {
            Posting::new("Assets:Stock", Amount::new(n, "HOOL")).with_cost(CostSpec {
                number: Some(CostNumber::PerUnit { value: cost }),
                currency: Some("USD".into()),
                ..CostSpec::default()
            })
        }),
        number().prop_map(|n| {
            Posting::new("Assets:Stock", Amount::new(n, "HOOL")).with_cost(CostSpec::default())
        }),
        account().prop_map(Posting::auto),
        (account(), number())
            .prop_map(|(a, n)| Posting::with_incomplete(a, IncompleteAmount::NumberOnly(n))),
        (account(), currency()).prop_map(|(a, c)| {
            Posting::with_incomplete(a, IncompleteAmount::CurrencyOnly(c.into()))
        }),
        (account(), number(), number()).prop_map(|(a, n, p)| {
            let mut posting = Posting::new(a, Amount::new(n, "EUR"));
            posting.price = Some(Box::new(PriceAnnotation {
                amount: Some(IncompleteAmount::NumberOnly(p)),
                ..PriceAnnotation::unit(Amount::new(p, "USD"))
            }));
            posting
        }),
    ]
}

/// A transaction: mostly simple, sometimes with one general posting mixed in.
fn transaction() -> impl Strategy<Value = Transaction> {
    (
        prop::collection::vec(simple_posting(), 0..4),
        prop::option::weighted(0.3, (general_posting(), 0_usize..4)),
    )
        .prop_map(|(mut postings, general)| {
            if let Some((posting, at)) = general {
                postings.insert(at.min(postings.len()), posting);
            }
            let date = rustledger_core::naive_date(2024, 1, 2).expect("valid date");
            postings
                .into_iter()
                .enumerate()
                .fold(Transaction::new(date, "t"), |t, (i, p)| {
                    t.with_posting(Spanned::new(p, Span::new(i, i + 1)))
                })
        })
}

fn engine(method: BookingMethod, marks: bool, general: bool) -> BookingEngine {
    BookingEngine::with_method(method)
        .with_interpolated_marks(marks)
        .with_general_path_only(general)
}

/// Every account's positions, in account order, `Debug` so a number's scale
/// counts.
fn inventories(engine: &BookingEngine) -> Vec<String> {
    let mut all: Vec<String> = engine
        .inventories()
        .map(|(account, inv)| {
            let units: Vec<String> = CURRENCIES
                .iter()
                .map(|c| format!("{:?}", inv.units(c)))
                .collect();
            format!(
                "{account}: {:?} {units:?}",
                inv.positions().collect::<Vec<_>>()
            )
        })
        .collect();
    all.sort();
    all
}

/// Book `txns` on both engines, one transaction at a time, through the
/// pre-booker when `pre_book`, and compare every observable after each.
fn compare(txns: &[Transaction], method: BookingMethod, marks: bool, pre_book: bool) {
    let mut fast = engine(method, marks, false);
    let mut general = engine(method, marks, true);
    for (n, written) in txns.iter().enumerate() {
        let mut a = written.clone();
        let mut b = written.clone();
        let (ra, rb) = if pre_book {
            let pa = fast.pre_booker().pre_book(&mut a);
            let pb = general.pre_booker().pre_book(&mut b);
            (
                fast.book_interpolate_apply_pre_booked(&mut a, pa),
                general.book_interpolate_apply_pre_booked(&mut b, pb),
            )
        } else {
            (
                fast.book_interpolate_apply_recorded(&mut a),
                general.book_interpolate_apply_recorded(&mut b),
            )
        };
        assert_eq!(
            format!("{ra:?}"),
            format!("{rb:?}"),
            "result of transaction {n}: {written:?}"
        );
        assert_eq!(format!("{a:?}"), format!("{b:?}"), "booked transaction {n}");
        assert_eq!(
            inventories(&fast),
            inventories(&general),
            "inventories after transaction {n}: {written:?}"
        );
    }
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    #[test]
    fn simple_fast_path_books_as_the_general_path(
        txns in prop::collection::vec(transaction(), 1..12),
        method in prop::sample::select(vec![
            BookingMethod::Fifo,
            BookingMethod::Strict,
            BookingMethod::None,
            BookingMethod::Average,
        ]),
        marks in any::<bool>(),
        pre_book in any::<bool>(),
    ) {
        compare(&txns, method, marks, pre_book);
    }
}

/// The hledger shape the fast path was written for: two-posting transfers,
/// most at a total price, across many accounts and currencies.
#[test]
fn test_simple_fast_path_transfer_ledger() {
    let date = rustledger_core::naive_date(2024, 1, 2).expect("valid date");
    let txns: Vec<Transaction> = (0..200_i64)
        .map(|i| {
            let from = format!("Assets:{}", i % 7);
            let to = format!("Assets:{}", (i + 3) % 7);
            let c = CURRENCIES[usize::try_from(i % 3).expect("small")];
            let n = Decimal::new(i + 1, u32::try_from(i % 3).expect("small"));
            let first = Posting::new(from.as_str(), Amount::new(n, c));
            let first = if i % 2 == 0 {
                first.with_price(PriceAnnotation::total(Amount::new(n, "ZZZ")))
            } else {
                first
            };
            let second_currency = if i % 2 == 0 { "ZZZ" } else { c };
            Transaction::new(date, "t")
                .with_posting(Spanned::new(first, Span::new(0, 1)))
                .with_posting(Spanned::new(
                    Posting::new(to.as_str(), Amount::new(-n, second_currency)),
                    Span::new(1, 2),
                ))
        })
        .collect();
    for pre_book in [false, true] {
        compare(&txns, BookingMethod::Strict, false, pre_book);
    }
}

/// An unbalanced simple transaction is booked, with `residual_zero` false so
/// the validator still checks it, exactly as the general path books it.
#[test]
fn test_simple_fast_path_unbalanced_keeps_residual_check() {
    let date = rustledger_core::naive_date(2024, 1, 2).expect("valid date");
    let txn = Transaction::new(date, "t")
        .with_posting(Spanned::new(
            Posting::new("Assets:A", Amount::new(dec!(1.00), "USD")),
            Span::new(0, 1),
        ))
        .with_posting(Spanned::new(
            Posting::new("Assets:B", Amount::new(dec!(-0.99), "USD")),
            Span::new(1, 2),
        ));
    let mut booked = txn.clone();
    let applied = BookingEngine::new()
        .book_interpolate_apply_recorded(&mut booked)
        .expect("books");
    assert!(!applied.residual_zero);
    compare(&[txn], BookingMethod::Strict, false, false);
}
