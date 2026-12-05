//! The engine's holdings must equal the sum of the booked postings (#2070).
//!
//! `book` and `apply` are two derivations of the same quantity. `book` decides
//! what each posting does and writes that into the posting; `apply` re-runs
//! `Inventory::reduce` and decides again, against state that has moved on. When
//! the cost spec names a concrete lot the two land on the same answer, which is
//! why the disagreement went unnoticed — the merging paths (`AVERAGE`, `{*}`)
//! re-derive a pool instead, and a lot added earlier in the SAME transaction
//! moves it.
//!
//! The invariant compares units and cost basis, not lot structure: ADR-0007
//! deliberately lets the engine pool while the journal keeps per-lot costs, and
//! pooling preserves both totals. So this asserts only what both representations
//! must agree on, and stays silent about the representation itself.
//!
//! Every existing suite passed while the divergence shipped, so treat a clean
//! run here as meaningful only alongside `the_comparison_can_report_dirty`,
//! which pins that the comparison itself can report a disagreement.

use proptest::prelude::*;
use rustledger_booking::BookingEngine;
use rustledger_core::{
    Amount, BookingMethod, CostNumber, CostSpec, Decimal, NaiveDate, Posting, Transaction,
    naive_date,
};
use std::collections::BTreeMap;

const CURRENCY: &str = "X";
const COST_CURRENCY: &str = "USD";
const ACCOUNT: &str = "Assets:Stock";

fn date(d: u32) -> NaiveDate {
    naive_date(2024, 1, d.clamp(1, 28)).expect("valid date")
}

fn per_unit(cost: u32) -> CostSpec {
    CostSpec {
        number: Some(CostNumber::PerUnit {
            value: Decimal::from(cost),
        }),
        currency: Some(COST_CURRENCY.into()),
        date: None,
        label: None,
        merge: false,
    }
}

const fn empty_spec() -> CostSpec {
    CostSpec {
        number: None,
        currency: None,
        date: None,
        label: None,
        merge: false,
    }
}

fn merge_spec() -> CostSpec {
    CostSpec {
        merge: true,
        ..empty_spec()
    }
}

/// `(units, cost basis)` per commodity, the two quantities both
/// representations must agree on.
type Totals = BTreeMap<String, (Decimal, Decimal)>;

/// What the ENGINE holds.
fn engine_totals(engine: &BookingEngine) -> Totals {
    let mut out = Totals::new();
    for (account, inv) in engine.inventories() {
        if account.as_str() != ACCOUNT {
            continue;
        }
        for p in inv.positions() {
            let e = out
                .entry(p.units.currency.to_string())
                .or_insert((Decimal::ZERO, Decimal::ZERO));
            e.0 += p.units.number;
            e.1 += p.units.number * p.cost.as_ref().map_or(Decimal::ZERO, |c| c.number);
        }
    }
    out
}

/// What the JOURNAL says — the booked postings, summed.
///
/// This is what BQL aggregates and what `print` shows, so it is the ledger's
/// record of what happened. Accumulating it is deliberately dumb: no matching,
/// no re-derivation, just addition.
fn add_booked_postings(totals: &mut Totals, txn: &Transaction) {
    for posting in &txn.postings {
        if posting.account.as_str() != ACCOUNT {
            continue;
        }
        let Some(units) = posting.amount() else {
            continue;
        };
        let cost = posting
            .cost
            .as_ref()
            .and_then(|c| c.number)
            .and_then(|n| n.per_unit())
            .unwrap_or(Decimal::ZERO);
        let e = totals
            .entry(units.currency.to_string())
            .or_insert((Decimal::ZERO, Decimal::ZERO));
        e.0 += units.number;
        e.1 += units.number * cost;
    }
}

/// Basis equality, ignoring the residue a weighted average cannot represent.
///
/// A pooled cost like `7939/79` does not terminate, so the engine stores it
/// rounded on the remainder while the journal keeps the un-rounded sum of what
/// was booked. They then differ in the last digits of `rust_decimal`'s 28 —
/// inherent to per-unit average costing, not a decision the two halves disagree
/// about, and it is what this predicate exists to ignore.
///
/// The tolerance is far below anything the divergence this file hunts produces:
/// #2070's shape is off by 50 whole units of cost currency, which is roughly
/// twenty orders of magnitude above this bar. Widening it further would start
/// masking real disagreement, so it stays pinned to representation error.
fn within_rounding_residue(a: Decimal, b: Decimal) -> bool {
    let scale = a.abs().max(b.abs()).max(Decimal::ONE);
    let tolerance = scale
        * Decimal::from_str_exact("0.00000000000000000001").expect("literal is a valid decimal");
    (a - b).abs() <= tolerance
}

/// One posting in a generated transaction.
#[derive(Debug, Clone)]
enum Leg {
    Buy {
        units: u32,
        cost: u32,
    },
    /// Reduce naming an explicit lot cost.
    SellAt {
        units: u32,
        cost: u32,
    },
    /// Reduce with a bare `{}` — the booking method picks the lot.
    SellAny {
        units: u32,
    },
    /// Reduce through a `{*}` merge.
    SellMerged {
        units: u32,
    },
}

fn leg_strategy() -> impl Strategy<Value = Leg> {
    prop_oneof![
        (1u32..12, 100u32..104).prop_map(|(units, cost)| Leg::Buy { units, cost }),
        (1u32..8, 100u32..104).prop_map(|(units, cost)| Leg::SellAt { units, cost }),
        (1u32..8).prop_map(|units| Leg::SellAny { units }),
        (1u32..8).prop_map(|units| Leg::SellMerged { units }),
    ]
}

fn posting_for(leg: &Leg) -> Posting {
    match leg {
        Leg::Buy { units, cost } => {
            let mut p = Posting::new(ACCOUNT, Amount::new(Decimal::from(*units), CURRENCY));
            p.cost = Some(Box::new(per_unit(*cost)));
            p
        }
        Leg::SellAt { units, cost } => {
            let mut p = Posting::new(ACCOUNT, Amount::new(-Decimal::from(*units), CURRENCY));
            p.cost = Some(Box::new(per_unit(*cost)));
            p
        }
        Leg::SellAny { units } => {
            let mut p = Posting::new(ACCOUNT, Amount::new(-Decimal::from(*units), CURRENCY));
            p.cost = Some(Box::new(empty_spec()));
            p
        }
        Leg::SellMerged { units } => {
            let mut p = Posting::new(ACCOUNT, Amount::new(-Decimal::from(*units), CURRENCY));
            p.cost = Some(Box::new(merge_spec()));
            p
        }
    }
}

/// Book and apply a stream, returning `(journal totals, engine totals)`.
///
/// A transaction that fails to book is SKIPPED, not applied — an unbookable
/// ledger is a different failure and says nothing about this invariant.
fn run(method: BookingMethod, seeds: &[u32], txns: &[Vec<Leg>]) -> (Totals, Totals) {
    run_sized(method, 40, seeds, txns)
}

/// [`run`] with the seed lots' size as a parameter.
///
/// 40-unit seeds make a lot hard to exhaust inside one transaction, which is
/// the shape #2368 needs: a sale that empties a lot, a further sale that opens
/// a short, and a buy in the same transaction. The 40-unit property reached it
/// so rarely that 24,576 fresh cases did not find it once. Small seeds make it
/// common.
fn run_sized(
    method: BookingMethod,
    seed_units: u32,
    seeds: &[u32],
    txns: &[Vec<Leg>],
) -> (Totals, Totals) {
    let mut engine = BookingEngine::with_method(method);
    let mut journal = Totals::new();

    for (i, cost) in seeds.iter().enumerate() {
        let mut buy = Posting::new(ACCOUNT, Amount::new(Decimal::from(seed_units), CURRENCY));
        buy.cost = Some(Box::new(per_unit(*cost)));
        let txn = Transaction::new(date(u32::try_from(i).unwrap_or(0) + 1), "seed")
            .with_synthesized_posting(buy);
        engine
            .apply(&txn)
            .expect("seed buys are fixtures and always apply");
        add_booked_postings(&mut journal, &txn);
    }

    for (i, legs) in txns.iter().enumerate() {
        let mut txn = Transaction::new(date(u32::try_from(i).unwrap_or(0) + 10), "generated");
        for leg in legs {
            txn = txn.with_synthesized_posting(posting_for(leg));
        }
        // An unbookable transaction is a different failure and says nothing
        // about this invariant, so it is skipped. A transaction that BOOKED and
        // then failed to apply is not skipped: `apply`'s precondition is booked
        // input, and `book` just produced it, so that combination is itself a
        // defect and must not be swallowed into a vacuous pass.
        let Ok(booked) = engine.book(&txn) else {
            continue;
        };
        engine
            .apply(&booked.transaction)
            .expect("a transaction that booked must apply");
        add_booked_postings(&mut journal, &booked.transaction);
    }

    (journal, engine_totals(&engine))
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(256))]

    /// Whatever the booked postings add up to is what the account holds.
    #[test]
    fn the_engine_equals_the_sum_of_the_booked_postings(
        method in prop::sample::select(vec![
            BookingMethod::Strict,
            BookingMethod::Fifo,
            BookingMethod::Lifo,
            BookingMethod::Average,
        ]),
        seeds in prop::collection::vec(100u32..104, 1..4),
        txns in prop::collection::vec(
            prop::collection::vec(leg_strategy(), 1..4),
            1..5,
        ),
    ) {
        let (journal, engine) = run(method, &seeds, &txns);
        for (currency, (j_units, j_basis)) in &journal {
            let (e_units, e_basis) = engine
                .get(currency)
                .copied()
                .unwrap_or((Decimal::ZERO, Decimal::ZERO));
            prop_assert_eq!(
                j_units, &e_units,
                "unit counts disagree for {} under {:?}\n  seeds: {:?}\n  txns: {:?}",
                currency, method, seeds, txns,
            );
            prop_assert!(
                within_rounding_residue(*j_basis, e_basis),
                "cost basis disagrees for {} under {:?} by {}\n  journal {} vs engine {}\n                   seeds: {:?}\n  txns: {:?}",
                currency, method, (*j_basis - e_basis).abs(), j_basis, e_basis, seeds, txns,
            );
        }
    }
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(2048))]

    /// The same agreement, with lots small enough to exhaust inside one
    /// transaction (#2368).
    ///
    /// `apply` runs reductions before augmentations. A reduction that empties a
    /// lot and a further sale that opens a short leave live state holding a
    /// position `book` never sees, because `book` adds nothing to its working
    /// copy. A buy in the same transaction then looked like a reduction of that
    /// short to `apply` and failed on its own lot. With 40-unit seeds that shape
    /// almost never came up; with 1 to 5 units it is routine.
    #[test]
    fn the_engine_agrees_when_a_transaction_exhausts_a_lot(
        method in prop::sample::select(vec![
            BookingMethod::Strict,
            BookingMethod::Fifo,
            BookingMethod::Lifo,
            BookingMethod::Average,
        ]),
        seed_units in 1u32..6,
        seeds in prop::collection::vec(100u32..104, 1..3),
        txns in prop::collection::vec(
            prop::collection::vec(leg_strategy(), 1..5),
            1..4,
        ),
    ) {
        let (journal, engine) = run_sized(method, seed_units, &seeds, &txns);
        for (currency, (j_units, j_basis)) in &journal {
            let (e_units, e_basis) = engine
                .get(currency)
                .copied()
                .unwrap_or((Decimal::ZERO, Decimal::ZERO));
            prop_assert_eq!(j_units, &e_units, "unit counts disagree for {}", currency);
            prop_assert!(
                within_rounding_residue(*j_basis, e_basis),
                "cost basis disagrees for {}: journal {} engine {}",
                currency, j_basis, e_basis
            );
        }
    }
}

/// A transaction that sells a lot out and keeps selling, alongside a buy, must
/// apply as it booked (#2368).
///
/// Holding 2 @ 100, the second sale finds the lot empty and opens a short. `book`
/// never sees that short, so it books the buy as an augmentation. `apply` used to
/// run the reductions first and then ask live state again, where the short made
/// the buy look like a reduction of it: `NoMatchingLot` on the buy's own lot.
/// Every shape here failed on every method before the fix, including E5, where
/// the buy is written last.
#[test]
fn a_transaction_that_sells_past_a_lot_applies_as_it_booked() {
    let shapes: [(&str, Vec<Leg>); 3] = [
        (
            "buy, sell at, sell at",
            vec![
                Leg::Buy {
                    units: 9,
                    cost: 101,
                },
                Leg::SellAt {
                    units: 2,
                    cost: 100,
                },
                Leg::SellAt {
                    units: 2,
                    cost: 100,
                },
            ],
        ),
        (
            "buy, sell any, sell at",
            vec![
                Leg::Buy {
                    units: 9,
                    cost: 101,
                },
                Leg::SellAny { units: 2 },
                Leg::SellAt {
                    units: 2,
                    cost: 100,
                },
            ],
        ),
        (
            "sell at, sell at, buy",
            vec![
                Leg::SellAt {
                    units: 2,
                    cost: 100,
                },
                Leg::SellAt {
                    units: 2,
                    cost: 100,
                },
                Leg::Buy {
                    units: 9,
                    cost: 101,
                },
            ],
        ),
    ];
    for method in [
        BookingMethod::Strict,
        BookingMethod::Fifo,
        BookingMethod::Lifo,
        BookingMethod::Average,
    ] {
        for (name, legs) in &shapes {
            // `run_sized` panics if a booked transaction fails to apply.
            let (journal, engine) = run_sized(method, 2, &[100], std::slice::from_ref(legs));
            for (currency, (j_units, j_basis)) in &journal {
                let (e_units, e_basis) = engine
                    .get(currency)
                    .copied()
                    .unwrap_or((Decimal::ZERO, Decimal::ZERO));
                assert_eq!(
                    *j_units, e_units,
                    "{method:?}, {name}: unit counts disagree"
                );
                assert!(
                    within_rounding_residue(*j_basis, e_basis),
                    "{method:?}, {name}: cost basis disagrees: journal {j_basis} engine {e_basis}"
                );
            }
        }
    }
}

/// The two disagreements the small-lot property found once #2368 was fixed
/// apply as they booked (#2378).
///
/// 1. A `{*}` merge leaves its pool undated. STRICT later sells every lot at
///    that cost, and `book` splits the sale per lot; the undated lot's spec
///    carries no date, which as a filter means "any date", so it also matched
///    the dated lot and `apply` refused with `AmbiguousMatch`. The undated
///    lot's posting now comes last, when it is the only lot left at its cost.
/// 2. Under AVERAGE, a short and a buy-back of the same lot netted to a
///    zero-unit lot that stayed in the inventory and still counted as a
///    holding, so the next sale read as reducing it. A zero lot now counts for
///    nothing, and a cost lot netted to zero is removed, as beancount does.
#[test]
fn the_disagreements_found_after_2368_apply_as_booked() {
    let cases: [(&str, BookingMethod, u32, &[u32], Vec<Vec<Leg>>); 2] = [
        (
            "undated {*} pool sold with a dated lot at its cost",
            BookingMethod::Strict,
            5,
            &[100],
            vec![
                vec![
                    Leg::SellMerged { units: 2 },
                    Leg::Buy {
                        units: 1,
                        cost: 100,
                    },
                    Leg::Buy {
                        units: 4,
                        cost: 100,
                    },
                    Leg::SellAny { units: 2 },
                ],
                vec![Leg::SellAny { units: 6 }],
            ],
        ),
        (
            "short and buy-back netted to a zero lot",
            BookingMethod::Average,
            2,
            &[100, 100],
            vec![
                vec![
                    Leg::SellAny { units: 4 },
                    Leg::SellAt {
                        units: 5,
                        cost: 100,
                    },
                    Leg::SellAny { units: 1 },
                    Leg::Buy {
                        units: 5,
                        cost: 100,
                    },
                ],
                vec![Leg::SellAt {
                    units: 1,
                    cost: 100,
                }],
            ],
        ),
    ];
    for (name, method, seed_units, seeds, txns) in &cases {
        // `run_sized` panics if a booked transaction fails to apply.
        let (journal, engine) = run_sized(*method, *seed_units, seeds, txns);
        for (currency, (j_units, j_basis)) in &journal {
            let (e_units, e_basis) = engine
                .get(currency)
                .copied()
                .unwrap_or((Decimal::ZERO, Decimal::ZERO));
            assert_eq!(*j_units, e_units, "{name}: unit counts disagree");
            assert!(
                within_rounding_residue(*j_basis, e_basis),
                "{name}: cost basis disagrees: journal {j_basis} engine {e_basis}"
            );
        }
    }
}

/// Holding a short and a long, a buy at the long's cost books and applies as
/// an augmentation (#2384).
///
/// `book` classifies against the unbooked `{102}`; `apply` asks again of the
/// booked posting, whose acquisition date booking has filled in. Matching the
/// long side on that date made `apply` read the booked augmentation as a
/// reduction of nothing. The property cannot find this: a transaction `book`
/// refuses is skipped, and before the fix `book` refused it.
#[test]
fn a_buy_at_a_long_side_cost_applies_as_it_booked_beside_a_short() {
    let txns = vec![
        // Sell the 2 held and 2 more, and buy 3 at 102, in one transaction:
        // every posting after the first is an augmentation, so this leaves a
        // short of 2 at 100 beside a long of 3 at 102. (Opening the long in a
        // later transaction would be refused: a cost matching no lot on
        // either side still fails, as in beancount.)
        vec![
            Leg::SellAt {
                units: 2,
                cost: 100,
            },
            Leg::SellAt {
                units: 2,
                cost: 100,
            },
            Leg::Buy {
                units: 3,
                cost: 102,
            },
        ],
        // More at 102: matches only the long side.
        vec![Leg::Buy {
            units: 1,
            cost: 102,
        }],
    ];
    // `run_sized` panics if a booked transaction fails to apply.
    let (journal, engine) = run_sized(BookingMethod::Strict, 2, &[100], &txns);
    let (j_units, j_basis) = journal[CURRENCY];
    let (e_units, e_basis) = engine[CURRENCY];
    assert_eq!(j_units, e_units, "unit counts disagree");
    assert!(
        within_rounding_residue(j_basis, e_basis),
        "cost basis: {j_basis} vs {e_basis}"
    );
    assert_eq!(e_units, Decimal::from(2), "-2 short, +3 and +1 long");
}

/// The comparison can report DIRTY.
///
/// A green property run is worth nothing until the comparison is shown to fail
/// on input that disagrees — 145 suites passed while #2070's divergence
/// shipped. This checks the COMPARATOR, deliberately, rather than asserting
/// that the engine still has the bug: a self-check written that way inverts the
/// moment the bug is fixed, and then the harness is unguarded exactly when it
/// starts mattering.
#[test]
fn the_comparison_can_report_dirty() {
    let one = |units: i64, basis: &str| {
        let mut t = Totals::new();
        t.insert(
            "X".to_string(),
            (
                Decimal::from(units),
                Decimal::from_str_exact(basis).expect("literal is a valid decimal"),
            ),
        );
        t
    };

    // #2070's magnitude: 50 whole units of cost currency.
    let journal = one(15, "1700");
    let engine = one(15, "1650");
    let (j_basis, e_basis) = (journal["X"].1, engine["X"].1);
    assert!(
        !within_rounding_residue(j_basis, e_basis),
        "a 50-unit basis gap must be reported, not absorbed as rounding",
    );

    // Unit counts are compared exactly, with no tolerance at all.
    assert_ne!(one(15, "1700")["X"].0, one(14, "1700")["X"].0);

    // ...and the residue a weighted average cannot represent is absorbed.
    assert!(
        within_rounding_residue(
            Decimal::from_str_exact("7838.5063291139240506329113924")
                .expect("literal is a valid decimal"),
            Decimal::from_str_exact("7838.5063291139240506329113920")
                .expect("literal is a valid decimal"),
        ),
        "representation residue must not be reported as disagreement",
    );
}
