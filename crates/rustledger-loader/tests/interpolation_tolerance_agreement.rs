//! Booking and the balance check agree on every transaction booking accepts:
//! a number interpolation solves never draws `E3001`.
//!
//! Booking rounds a solved number to the grid of its currency's tolerance
//! (beancount's `quantize_with_tolerance`) and keeps the rounded amount only
//! while the residual it leaves is within the tolerance the balance check
//! will compute on the booked transaction; otherwise it books the exact
//! amount (#2591). The two used to compute that tolerance from different
//! inputs (the transaction as written, against the booked one with the
//! solved posting counted, #3414; or without the currency booking read off
//! an account's balance, #3413), and each disagreement was an `E3001` on a
//! number the author never wrote. Beancount 3.2.3 rejects some of these
//! transactions itself, after rounding its own auto-posting: rustledger
//! deliberately does not (`docs/reference/compatibility.md`, B-20).
//!
//! The property runs the whole pipeline (`load`), under every tolerance knob
//! (`inferred_tolerance_default` none, `*`, per currency or mixed;
//! `tolerance_multiplier` 0.05 to 1.5; `infer_tolerance_from_cost`), numbers
//! of every scale, and each kind of posting booking solves a number for.

use proptest::prelude::*;
use rust_decimal::Decimal;
use rustledger_loader::{LoadOptions, VirtualFileSystem, load_with_fs};
use std::fmt::Write as _;
use std::path::Path;

/// The posting whose number booking solves, beside `written` and `fee`.
#[derive(Debug, Clone, Copy)]
enum Elided {
    /// `Assets:Cash  N USD` / `Equity:Open`: a plain auto-posting.
    Auto,
    /// `Assets:Cash  N` / `Equity:Open`: a number without its currency,
    /// which the account's balance gives (#2465), beside an auto-posting.
    NumberOnly,
    /// `Assets:Eur  @ P USD` / `Assets:Cash  N USD`: no units at all, their
    /// currency from the account's balance (#3413).
    PriceOnly,
    /// `Assets:Eur  N EUR @ P USD` / `Equity:Open`: units with a price,
    /// beside an auto-posting.
    UnitsWithPrice,
    /// `Assets:Eur  N EUR @ USD` / `Assets:Cash  M USD`: a price to solve.
    BarePrice,
    /// `Assets:Stock  N HOOL {P USD}` / `Equity:Open`: a cost, beside an
    /// auto-posting.
    CostWithAuto,
    /// `Assets:Stock  N HOOL {}` / `Assets:Cash  M USD`: a cost to solve.
    EmptyCost,
}

#[derive(Debug, Clone)]
struct Case {
    defaults: Vec<(&'static str, Decimal)>,
    multiplier: Option<Decimal>,
    infer_from_cost: bool,
    elided: Elided,
    written: Decimal,
    other: Decimal,
    fee: Option<Decimal>,
}

/// A non-zero number with up to six places.
fn number() -> impl Strategy<Value = Decimal> {
    (1i64..=10_000_000, 0u32..=6, any::<bool>())
        .prop_map(|(m, scale, negative)| Decimal::new(if negative { -m } else { m }, scale))
}

/// A positive price or cost with up to six places.
fn rate() -> impl Strategy<Value = Decimal> {
    (1i64..=200_000, 0u32..=6).prop_map(|(m, scale)| Decimal::new(m, scale))
}

/// A tolerance written as `inferred_tolerance_default` takes it: 1 or 5 in
/// some place from 10^-6 to 1.
fn default_tolerance() -> impl Strategy<Value = Decimal> {
    (prop_oneof![Just(1i64), Just(5i64)], 0u32..=6).prop_map(|(m, scale)| Decimal::new(m, scale))
}

fn case() -> impl Strategy<Value = Case> {
    let defaults = prop::collection::vec(
        (
            prop_oneof![Just("*"), Just("USD"), Just("EUR"), Just("HOOL")],
            default_tolerance(),
        ),
        0..=3,
    );
    let elided = prop_oneof![
        Just(Elided::Auto),
        Just(Elided::NumberOnly),
        Just(Elided::PriceOnly),
        Just(Elided::UnitsWithPrice),
        Just(Elided::BarePrice),
        Just(Elided::CostWithAuto),
        Just(Elided::EmptyCost),
    ];
    (
        defaults,
        prop::option::of((5i64..=150).prop_map(|m| Decimal::new(m, 2))),
        any::<bool>(),
        elided,
        number(),
        rate(),
        prop::option::of(number()),
    )
        .prop_map(
            |(defaults, multiplier, infer_from_cost, elided, written, other, fee)| Case {
                defaults,
                multiplier,
                infer_from_cost,
                elided,
                written,
                other,
                fee,
            },
        )
}

fn ledger(case: &Case) -> String {
    let mut out = String::new();
    for (currency, tolerance) in &case.defaults {
        writeln!(
            out,
            "option \"inferred_tolerance_default\" \"{currency}:{tolerance}\""
        )
        .unwrap();
    }
    if let Some(multiplier) = case.multiplier {
        writeln!(out, "option \"tolerance_multiplier\" \"{multiplier}\"").unwrap();
    }
    if case.infer_from_cost {
        out.push_str("option \"infer_tolerance_from_cost\" \"TRUE\"\n");
    }
    out.push_str(
        "2024-01-01 open Assets:Cash\n\
         2024-01-01 open Assets:Eur\n\
         2024-01-01 open Assets:Stock\n\
         2024-01-01 open Expenses:Fee\n\
         2024-01-01 open Equity:Open\n\
         2024-01-01 * \"seed\"\n  Assets:Cash  1000 USD\n  Equity:Open  -1000 USD\n\
         2024-01-01 * \"seed\"\n  Assets:Eur  1000 EUR\n  Equity:Open  -1000 EUR\n\
         2024-01-01 * \"seed\"\n  Assets:Stock  10 HOOL {50 USD}\n  Equity:Open  -500 USD\n\
         2024-01-02 * \"t\"\n",
    );
    let (n, p) = (case.written, case.other);
    let n_abs = n.abs();
    let fee = case.fee.unwrap_or_default();
    // Where booking solves a number by dividing (units through a price, a
    // price or a per-unit cost from a total), the cash is chosen so the quotient is
    // exact: `n` units at `p`. A quotient past 28 digits leaves a residual
    // of its own (`3552760 USD` at `@ 17374 USD` leaves `8.36E-23 USD`), which
    // beancount's 28-digit arithmetic does not see and rustledger's exact
    // check does, written units or not: not the agreement this checks. The
    // quotient is still quantized to every grid, which is what does.
    let cash_for_units = -(n * p) - fee;
    let cash_for_cost = n_abs * p + fee;
    let cash_for_price = -(n_abs * p) - fee;
    let postings = match case.elided {
        Elided::Auto => format!("  Assets:Cash  {n} USD\n  Equity:Open\n"),
        Elided::NumberOnly => format!("  Assets:Cash  {n}\n  Equity:Open\n"),
        Elided::PriceOnly => {
            format!("  Assets:Eur  @ {p} USD\n  Assets:Cash  {cash_for_units} USD\n")
        }
        Elided::UnitsWithPrice => format!("  Assets:Eur  {n} EUR @ {p} USD\n  Equity:Open\n"),
        Elided::BarePrice => {
            format!("  Assets:Eur  {n_abs} EUR @ USD\n  Assets:Cash  {cash_for_price} USD\n")
        }
        Elided::CostWithAuto => {
            format!("  Assets:Stock  {n_abs} HOOL {{{p} USD}}\n  Equity:Open\n")
        }
        Elided::EmptyCost => {
            format!("  Assets:Stock  {n_abs} HOOL {{}}\n  Assets:Cash  -{cash_for_cost} USD\n")
        }
    };
    out.push_str(&postings);
    if let Some(fee) = case.fee {
        writeln!(out, "  Expenses:Fee  {fee} USD").unwrap();
    }
    out
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    /// Whenever booking accepts the transaction, the balance check accepts
    /// it too: no `E3001` anywhere in the ledger (the seeds balance exactly).
    #[test]
    fn test_interpolation_tolerance_agreement_no_e3001_on_a_booked_transaction(case in case()) {
        let source = ledger(&case);
        let mut fs = VirtualFileSystem::new();
        fs.add_file("main.beancount", source.clone());
        let ledger = load_with_fs(
            Path::new("main.beancount"),
            &LoadOptions::default(),
            Box::new(fs),
        )
        .expect("the ledger loads");
        let unbalanced: Vec<&str> = ledger
            .errors
            .iter()
            .filter(|e| e.code == "E3001")
            .map(|e| e.message.as_str())
            .collect();
        prop_assert!(
            unbalanced.is_empty(),
            "booking accepted a transaction the balance check rejects: {unbalanced:?}\n{source}"
        );
    }
}
