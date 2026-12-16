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
//! A number booking solves by dividing (units through a price or a cost, a
//! per-unit price or cost from the units) usually has no finite decimal
//! expansion, so no stored `Decimal` balances exactly: `EUR @ 17374 USD`
//! against `-3552760 USD` books `204.4871647289052607344307586 EUR`, which
//! misses by `8.36E-23 USD`, and a currency written in whole numbers has no
//! tolerance to absorb it. The balance check judges such a number by
//! whether it is the correctly rounded exact solution (#3421): the second
//! property pins that it is, within half a unit in its last place, or, for
//! solved units booking rounded to their currency's tolerance grid, within
//! half a step of that grid (#3424).
//!
//! The properties run the whole pipeline (`load`), under every tolerance knob
//! (`inferred_tolerance_default` none, `*`, per currency or mixed;
//! `tolerance_multiplier` 0.05 to 1.5; `infer_tolerance_from_cost`), numbers
//! of every scale, and each kind of posting booking solves a number for, the
//! other side of every division an independent number so that the quotient
//! rarely terminates.

use proptest::prelude::*;
use rust_decimal::Decimal;
use rustledger_core::{CostNumber, Directive, Posting, Transaction, to_bigdecimal};
use rustledger_loader::{Ledger, LoadOptions, VirtualFileSystem, load_with_fs};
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
    /// `Assets:Eur  @ P USD` / `Assets:Cash  M USD`: no units at all, their
    /// currency from the account's balance (#3413).
    PriceOnly,
    /// `Assets:Eur  EUR @ P USD` / `Assets:Cash  M USD`: units to solve
    /// through a per-unit price (#3421).
    UnitsThroughPrice,
    /// `Assets:Eur  N EUR @ P USD` / `Equity:Open`: units with a price,
    /// beside an auto-posting.
    UnitsWithPrice,
    /// `Assets:Eur  N EUR @ USD` / `Assets:Cash  M USD`: a price to solve.
    BarePrice,
    /// `Assets:Eur  N EUR @ USD` / `Assets:Cash  M USD`, `N` a whole number
    /// of 15 to 17 digits: a price to solve that keeps only the places a
    /// `Decimal`'s 28-place scale leaves it, so it is coarser in proportion
    /// to its size than the units beside it, and its own rounding, not the
    /// units', bounds the residual (#3423).
    BarePriceManyUnits,
    /// `Assets:Eur  N EUR @@ USD` / `Assets:Cash  M USD`: a total price to
    /// solve.
    BareTotalPrice,
    /// `Assets:Stock  N HOOL {P USD}` / `Equity:Open`: a cost, beside an
    /// auto-posting.
    CostWithAuto,
    /// `Assets:Stock  N HOOL {}` / `Assets:Cash  M USD`: a cost to solve.
    EmptyCost,
    /// `Assets:Stock  HOOL {P USD}` / `Assets:Cash  M USD`: units to solve
    /// through a per-unit cost.
    UnitsThroughCost,
    /// `Assets:Lot  LOT {P USD}` / `Assets:Cash  M USD`: a sale with its
    /// units elided, booked as the written one (#2657), against a lot the
    /// seed bought at `P`.
    Sale,
}

#[derive(Debug, Clone)]
struct Case {
    defaults: Vec<(&'static str, Decimal)>,
    multiplier: Option<Decimal>,
    infer_from_cost: bool,
    elided: Elided,
    written: Decimal,
    other: Decimal,
    /// The cash beside a posting booking solves by dividing: independent of
    /// `written` and `other`, so the quotient rarely terminates.
    cash: Decimal,
    fee: Option<Decimal>,
    /// The units of [`Elided::BarePriceManyUnits`].
    many_units: i64,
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
    // The variants and the draws before the last are as committed seeds
    // generated them: a draw added at the end leaves every earlier one as it
    // was, so `BarePriceManyUnits` is half of the `BarePrice` draws, picked
    // by the last one, and a seed persisted before it replays its case.
    let elided = prop_oneof![
        Just(Elided::Auto),
        Just(Elided::NumberOnly),
        Just(Elided::PriceOnly),
        Just(Elided::UnitsThroughPrice),
        Just(Elided::UnitsWithPrice),
        Just(Elided::BarePrice),
        Just(Elided::BareTotalPrice),
        Just(Elided::CostWithAuto),
        Just(Elided::EmptyCost),
        Just(Elided::UnitsThroughCost),
        Just(Elided::Sale),
    ];
    (
        defaults,
        prop::option::of((5i64..=150).prop_map(|m| Decimal::new(m, 2))),
        any::<bool>(),
        elided,
        number(),
        rate(),
        number(),
        prop::option::of(number()),
        prop::option::of(100_000_000_000_000i64..=10_000_000_000_000_000),
    )
        .prop_map(
            |(
                defaults,
                multiplier,
                infer_from_cost,
                elided,
                written,
                other,
                cash,
                fee,
                many_units,
            )| Case {
                defaults,
                multiplier,
                infer_from_cost,
                elided: match (elided, many_units) {
                    (Elided::BarePrice, Some(_)) => Elided::BarePriceManyUnits,
                    (elided, _) => elided,
                },
                written,
                other,
                cash,
                fee,
                many_units: many_units.unwrap_or(100_000_000_000_000),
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
         2024-01-01 * \"seed\"\n  Assets:Stock  10 HOOL {50 USD}\n  Equity:Open  -500 USD\n",
    );
    let (n, p) = (case.written, case.other);
    let n_abs = n.abs();
    // The lot `Sale` sells from, bought at `p`.
    writeln!(
        out,
        "2024-01-01 * \"seed\"\n  Assets:Lot  10000000 LOT {{{p} USD}}\n  Equity:Open\n\
         2024-01-02 * \"t\""
    )
    .unwrap();
    // Where booking solves a number by dividing (units through a price or a
    // cost, a price or a per-unit cost from the units), the cash is a number
    // of its own, so the quotient rarely terminates (#3421). Its sign is the
    // one that gives a positive price or cost, and a sale.
    let (spent, received) = (-case.cash.abs(), case.cash.abs());
    let postings = match case.elided {
        Elided::Auto => format!("  Assets:Cash  {n} USD\n  Equity:Open\n"),
        Elided::NumberOnly => format!("  Assets:Cash  {n}\n  Equity:Open\n"),
        Elided::PriceOnly => {
            format!(
                "  Assets:Eur  @ {p} USD\n  Assets:Cash  {} USD\n",
                case.cash
            )
        }
        Elided::UnitsThroughPrice => {
            format!(
                "  Assets:Eur  EUR @ {p} USD\n  Assets:Cash  {} USD\n",
                case.cash
            )
        }
        Elided::UnitsWithPrice => format!("  Assets:Eur  {n} EUR @ {p} USD\n  Equity:Open\n"),
        Elided::BarePrice => {
            format!("  Assets:Eur  {n_abs} EUR @ USD\n  Assets:Cash  {spent} USD\n")
        }
        Elided::BarePriceManyUnits => format!(
            "  Assets:Eur  {} EUR @ USD\n  Assets:Cash  {} USD\n",
            case.many_units,
            many_units_cash(case)
        ),
        Elided::BareTotalPrice => {
            format!("  Assets:Eur  {n_abs} EUR @@ USD\n  Assets:Cash  {spent} USD\n")
        }
        Elided::CostWithAuto => {
            format!("  Assets:Stock  {n_abs} HOOL {{{p} USD}}\n  Equity:Open\n")
        }
        Elided::EmptyCost => {
            format!("  Assets:Stock  {n_abs} HOOL {{}}\n  Assets:Cash  {spent} USD\n")
        }
        Elided::UnitsThroughCost => {
            format!("  Assets:Stock  HOOL {{{p} USD}}\n  Assets:Cash  {spent} USD\n")
        }
        Elided::Sale => {
            format!("  Assets:Lot  LOT {{{p} USD}}\n  Assets:Cash  {received} USD\n")
        }
    };
    out.push_str(&postings);
    if let Some(fee) = case.fee {
        writeln!(out, "  Expenses:Fee  {fee} USD").unwrap();
    }
    out
}

/// The cash beside [`Elided::BarePriceManyUnits`]: a whole number of 1 to 50,
/// spent. Small beside units of 15 or more digits, so the price solved from
/// it is tiny and keeps only the places a 28-place scale leaves it, and
/// whole, so USD has no tolerance of its own to hide its rounding.
fn many_units_cash(case: &Case) -> Decimal {
    -Decimal::from(case.cash.mantissa().abs() % 50 + 1)
}

/// The transaction under test, as booked.
fn booked(ledger: &Ledger) -> &Transaction {
    ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            Directive::Transaction(t) if t.narration.as_str() == "t" => Some(t),
            _ => None,
        })
        .expect("the transaction under test is in the ledger")
}

fn posting<'t>(txn: &'t Transaction, account: &str) -> &'t Posting {
    txn.postings
        .iter()
        .map(|p| &p.value)
        .find(|p| p.account.as_str() == account)
        .unwrap_or_else(|| panic!("no {account} posting in {txn:?}"))
}

/// The number booking solved in `case`, the factor its weight is that
/// number times, and the exact weight it has to reach; `None` where the
/// number is not a quotient (an auto-posting, a total), or not one
/// posting's (a sale split across lots).
fn solved(case: &Case, txn: &Transaction) -> Option<(Decimal, Decimal, Decimal)> {
    let units = |account: &str| {
        posting(txn, account)
            .amount()
            .expect("booking filled the units")
            .number
    };
    let other_side = |cash: Decimal| -(cash + case.fee.unwrap_or_default());
    match case.elided {
        Elided::PriceOnly | Elided::UnitsThroughPrice => {
            Some((units("Assets:Eur"), case.other, other_side(case.cash)))
        }
        Elided::BarePrice => {
            let price = posting(txn, "Assets:Eur")
                .price
                .as_deref()?
                .amount()?
                .number;
            Some((price, case.written.abs(), other_side(-case.cash.abs())))
        }
        Elided::BarePriceManyUnits => {
            let price = posting(txn, "Assets:Eur")
                .price
                .as_deref()?
                .amount()?
                .number;
            Some((
                price,
                Decimal::from(case.many_units),
                other_side(many_units_cash(case)),
            ))
        }
        Elided::EmptyCost => match posting(txn, "Assets:Stock").cost.as_deref()?.number? {
            CostNumber::PerUnitFromTotal(booked) => Some((
                booked.per_unit,
                case.written.abs(),
                other_side(-case.cash.abs()),
            )),
            other => panic!("a solved cost is booked from its total: {other:?}"),
        },
        Elided::UnitsThroughCost => Some((
            units("Assets:Stock"),
            case.other,
            other_side(-case.cash.abs()),
        )),
        Elided::Sale => {
            let lots: Vec<&Posting> = txn
                .postings
                .iter()
                .filter(|p| p.account.as_str() == "Assets:Lot")
                .map(|p| &p.value)
                .collect();
            match lots.as_slice() {
                [sale] => Some((
                    sale.amount()?.number,
                    case.other,
                    other_side(case.cash.abs()),
                )),
                _ => None,
            }
        }
        Elided::Auto
        | Elided::NumberOnly
        | Elided::UnitsWithPrice
        | Elided::BareTotalPrice
        | Elided::CostWithAuto => None,
    }
}

/// The step of the grid booking may round a solved units number of `case`
/// to: the last digit of twice the `inferred_tolerance_default` that applies
/// to its currency (the last one written wins), as beancount's
/// `quantize_with_tolerance` takes it. Booking keeps the rounded number only
/// while the residual it leaves is within the balance check's tolerance
/// (#2591), which the first property pins. The solved units' currency has
/// no written amount in the transaction, so no inferred tolerance of its own:
/// the currency's own default applies where the transaction names the
/// currency (`EUR @ …`, `HOOL {…}`, `LOT {…}`), and only `*` where it does
/// not (`@ 1.2 USD` with no units at all, whose currency comes from the
/// account's balance, #3413); beancount 3.2.3 picks the same grid in both.
/// `None` where the solved number is not units (a price or a cost, which
/// booking does not round) or no default applies.
fn units_grid_step(case: &Case) -> Option<Decimal> {
    let currency = match case.elided {
        Elided::PriceOnly => None,
        Elided::UnitsThroughPrice => Some("EUR"),
        Elided::UnitsThroughCost => Some("HOOL"),
        Elided::Sale => Some("LOT"),
        Elided::Auto
        | Elided::NumberOnly
        | Elided::UnitsWithPrice
        | Elided::BarePrice
        | Elided::BarePriceManyUnits
        | Elided::BareTotalPrice
        | Elided::CostWithAuto
        | Elided::EmptyCost => return None,
    };
    let default = |name: &str| {
        case.defaults
            .iter()
            .rev()
            .find(|(c, _)| *c == name)
            .map(|(_, t)| *t)
    };
    let tolerance = currency.and_then(default).or_else(|| default("*"))?;
    let quantum = (tolerance * Decimal::TWO).normalize();
    let mut mantissa = quantum.mantissa();
    let mut exponent = -i64::from(quantum.scale());
    while mantissa % 10 == 0 {
        mantissa /= 10;
        exponent += 1;
    }
    Some(if exponent >= 0 {
        Decimal::from(10i64.pow(u32::try_from(exponent).ok()?))
    } else {
        Decimal::new(1, u32::try_from(-exponent).ok()?)
    })
}

fn load(case: &Case) -> (String, Ledger) {
    let source = ledger(case);
    let mut fs = VirtualFileSystem::new();
    fs.add_file("main.beancount", source.clone());
    let ledger = load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(fs),
    )
    .expect("the ledger loads");
    (source, ledger)
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    /// Whenever booking accepts the transaction, the balance check accepts
    /// it too: no `E3001` anywhere in the ledger (the seeds balance exactly).
    #[test]
    fn test_interpolation_tolerance_agreement_no_e3001_on_a_booked_transaction(case in case()) {
        let (source, ledger) = load(&case);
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

    /// A number booking solves by dividing is the correctly rounded exact
    /// quotient: within half a unit in its own last place of it, the bound
    /// the balance check allows it (#3421), or, for solved units booking
    /// rounded to their currency's tolerance grid (#2591, as beancount
    /// does), a multiple of the grid's step within half a step of it
    /// (#3424). Checked exactly, as `2 |number × factor − weight| ≤ step ×
    /// factor`, the step `10^-scale` or the grid's.
    #[test]
    fn test_interpolation_tolerance_agreement_a_solved_quotient_is_correctly_rounded(
        case in case()
    ) {
        let (source, ledger) = load(&case);
        // A transaction booking refused is not in the ledger as booked.
        prop_assume!(ledger.errors.iter().all(|e| !e.code.starts_with("E4")));
        let txn = booked(&ledger);
        prop_assume!(txn.postings.iter().all(|p| p.amount().is_some()));
        if let Some((number, factor, weight)) = solved(&case, txn) {
            let scale = if number.is_zero() { Decimal::MAX_SCALE } else { number.scale() };
            let error = (to_bigdecimal(number) * to_bigdecimal(factor) - to_bigdecimal(weight)).abs();
            let within = |step: Decimal| {
                error.clone() + error.clone() <= to_bigdecimal(step) * to_bigdecimal(factor.abs())
            };
            let grid = units_grid_step(&case);
            let on_the_grid = grid.is_some_and(|step| (number % step).is_zero() && within(step));
            prop_assert!(
                within(Decimal::new(1, scale)) || on_the_grid,
                "{number} is not within half a unit in its last place of {weight} / {factor}, \
                 nor on the grid of step {grid:?} within half a step of it\n{source}"
            );
        }
    }
}
