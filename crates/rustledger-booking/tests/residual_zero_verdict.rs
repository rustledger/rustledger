//! Booking's balance verdict (`AppliedTransaction::residual_zero`, from
//! `Rollback::residual_zero`) is the balance check's fast tier on the booked
//! transaction: `calculate_residual` all zero. The late validator skips that
//! check when booking says so (`rustledger_booking::BookingRecord`), so a
//! `true` here that the check would not give hides an E3001.
//!
//! The same generator also checks the other half of booking's contract: a
//! transaction booking refuses is left exactly as written (#3196).

use proptest::prelude::*;
use rust_decimal_macros::dec;
use rustledger_booking::{AppliedTransaction, BookingEngine, calculate_residual};
use rustledger_core::{
    Amount, CostNumber, CostSpec, Decimal, IncompleteAmount, Posting, PriceAnnotation, PriceKind,
    Span, Spanned, Transaction,
};

/// The postings as one transaction, each at its own span, so a refused
/// transaction restored with a posting moved is told apart from the input
/// even where two postings are equal.
fn txn(postings: Vec<Posting>) -> Transaction {
    let date = rustledger_core::naive_date(2024, 1, 2).expect("valid date");
    postings
        .into_iter()
        .enumerate()
        .fold(Transaction::new(date, "t"), |t, (i, p)| {
            t.with_posting(Spanned::new(p, Span::new(i, i + 1)))
        })
}

fn simple(account: &str, number: Decimal, currency: &str) -> Posting {
    Posting::new(account, Amount::new(number, currency))
}

fn priced(number: Decimal, price: Decimal, kind: PriceKind) -> Posting {
    let mut posting = simple("Assets:Fx", number, "EUR");
    posting.price = Some(Box::new(match kind {
        PriceKind::Unit => PriceAnnotation::unit(Amount::new(price, "USD")),
        PriceKind::Total => PriceAnnotation::total(Amount::new(price, "USD")),
    }));
    posting
}

fn at_cost(number: Decimal, cost: Decimal) -> Posting {
    let mut posting = simple("Assets:Stock", number, "HOOL");
    posting.cost = Some(Box::new(CostSpec {
        number: Some(CostNumber::PerUnit { value: cost }),
        currency: Some("USD".into()),
        ..CostSpec::default()
    }));
    posting
}

/// Book `t` on a fresh engine; `None` when booking refuses it.
fn book(mut t: Transaction) -> Option<(AppliedTransaction, Transaction)> {
    let applied = BookingEngine::new()
        .book_interpolate_apply_recorded(&mut t)
        .ok()?;
    Some((applied, t))
}

fn check_says_zero(t: &Transaction) -> bool {
    calculate_residual(t).is_some_and(|r| r.values().all(Decimal::is_zero))
}

#[test]
fn test_residual_zero_written_out_and_balanced() {
    for postings in [
        vec![
            simple("Assets:A", dec!(10.00), "USD"),
            simple("Assets:B", dec!(-10.00), "USD"),
        ],
        vec![
            priced(dec!(3), dec!(1.25), PriceKind::Unit),
            simple("Assets:B", dec!(-3.75), "USD"),
        ],
        vec![
            priced(dec!(-3), dec!(4.10), PriceKind::Total),
            simple("Assets:B", dec!(4.10), "USD"),
        ],
        vec![
            at_cost(dec!(10), dec!(100)),
            simple("Assets:Cash", dec!(-1000), "USD"),
        ],
    ] {
        let (applied, booked) = book(txn(postings)).expect("books");
        assert!(applied.residual_zero, "{booked:?}");
        assert!(check_says_zero(&booked));
    }
}

#[test]
fn test_residual_zero_false_when_interpolation_writes_or_it_is_off() {
    // An elided posting is solved, so written to.
    let (applied, _) = book(txn(vec![
        simple("Assets:A", dec!(10.00), "USD"),
        Posting::auto("Assets:B"),
    ]))
    .expect("books");
    assert!(!applied.residual_zero);
    // Unbalanced (within tolerance or not), so not zero.
    for off in [dec!(-9.99), dec!(-9.999), dec!(-11)] {
        let (applied, booked) = book(txn(vec![
            simple("Assets:A", dec!(10.00), "USD"),
            simple("Assets:B", off, "USD"),
        ]))
        .expect("books");
        assert!(!applied.residual_zero, "{booked:?}");
    }
    // A sum out of `Decimal`'s range has no fast-tier answer.
    let (applied, _) = book(txn(vec![
        simple("Assets:A", Decimal::MAX, "USD"),
        simple("Assets:B", Decimal::MAX, "USD"),
        simple("Assets:C", -Decimal::MAX, "USD"),
        simple("Assets:D", -Decimal::MAX, "USD"),
    ]))
    .expect("books");
    assert!(!applied.residual_zero);
}

/// Everyday amounts; full-width ones whose products round (a price times 19
/// digits of units) or leave the range; zero, so a `@@ 0` price adds units
/// with no weight; and amounts above half of `Decimal::MAX`, so two of them
/// on one account overflow its inventory in `apply` after interpolation
/// succeeded — pruned a zero fill, appended a split — and the refusal must
/// undo all of it (#3196).
fn number() -> impl Strategy<Value = Decimal> {
    prop_oneof![
        4 => (-10_000i64..10_000, 0u32..4).prop_map(|(m, s)| Decimal::new(m, s)),
        4 => (any::<i64>(), 0u32..28).prop_map(|(m, s)| Decimal::new(m, s)),
        1 => Just(Decimal::ZERO),
        2 => (any::<bool>(), 40_000_000_000_000_000_000_000_000_000i128..=79_228_162_514_264_337_593_543_950_335i128)
            .prop_map(|(neg, m)| {
                let n = Decimal::from_i128_with_scale(m, 0);
                if neg { -n } else { n }
            }),
    ]
}

fn posting() -> impl Strategy<Value = Posting> {
    prop_oneof![
        number().prop_map(|n| simple("Assets:A", n, "USD")),
        number().prop_map(|n| simple("Assets:B", n, "GBP")),
        (number(), number()).prop_map(|(n, p)| priced(n, p.abs(), PriceKind::Unit)),
        (number(), number()).prop_map(|(n, p)| priced(n, p.abs(), PriceKind::Total)),
        (number(), number()).prop_map(|(n, c)| at_cost(n.abs(), c.abs())),
        Just(Posting::auto("Equity:Plug")),
        Just(Posting::with_incomplete(
            "Assets:Usd",
            IncompleteAmount::CurrencyOnly("USD".into()),
        )),
    ]
}

/// `got` is `written` exactly: every posting, in order, at its span.
fn as_written(got: &Transaction, written: &Transaction) -> bool {
    let spans = |t: &Transaction| t.postings.iter().map(|p| p.span).collect::<Vec<_>>();
    got == written && spans(got) == spans(written) && format!("{got:?}") == format!("{written:?}")
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(4096))]

    /// Booking never says zero where the check would not, whatever the
    /// postings: balanced by construction (a negated copy of each weight)
    /// or not. And a transaction it refuses comes back exactly as written,
    /// through both entry points (the pre-booked one carries its undo
    /// record boxed), marks off and on.
    #[test]
    fn residual_zero_implies_the_check_finds_zero(
        postings in prop::collection::vec(posting(), 1..6),
        mirror in any::<bool>(),
        marks in any::<bool>(),
    ) {
        let mut postings = postings;
        if mirror {
            // Each posting and its negation, so most of these balance.
            let negated: Vec<Posting> = postings
                .iter()
                .filter_map(|p| {
                    let mut n = p.clone();
                    let units = n.amount()?.clone();
                    n.units = Some(IncompleteAmount::Complete(Amount::new(
                        -units.number,
                        units.currency,
                    )));
                    Some(n)
                })
                .collect();
            postings.extend(negated);
        }
        let written = txn(postings);

        let mut booked = written.clone();
        match BookingEngine::new()
            .with_interpolated_marks(marks)
            .book_interpolate_apply_recorded(&mut booked)
        {
            Ok(applied) => prop_assert!(
                !applied.residual_zero || check_says_zero(&booked),
                "booking said zero, the check does not: {:?}",
                booked
            ),
            Err(_) => prop_assert!(
                as_written(&booked, &written),
                "refused, but not left as written:\n got {:?}\nwrote {:?}",
                booked,
                written
            ),
        }

        let mut engine = BookingEngine::new().with_interpolated_marks(marks);
        let mut pre_booked = written.clone();
        let pre = engine.pre_booker().pre_book(&mut pre_booked);
        if engine.book_interpolate_apply_pre_booked(&mut pre_booked, pre).is_err() {
            prop_assert!(
                as_written(&pre_booked, &written),
                "pre-booked, refused, but not left as written:\n got {:?}\nwrote {:?}",
                pre_booked,
                written
            );
        }
    }
}
