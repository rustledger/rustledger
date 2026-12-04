//! The positions an inventory value shows as, on every output surface.
//!
//! A query cell holding an inventory (a running `balance`, a `sum(position)`)
//! is written by the CLI's text, CSV, beancount and JSON writers, by the WASM
//! `query` and by the WIT component's `query`. Each of them turns the
//! inventory into a list of positions, and they used to do it differently:
//! text and CSV netted the lots and dropped the empty ones, while the CLI's
//! JSON, WASM and the component listed the raw lots, a lot sold down to zero
//! included (#3261). [`output_positions`] is the one definition they all call,
//! and [`netted_positions`] the same list unsorted, for a caller whose result
//! cannot depend on the order (the text table's precision histogram).

use rust_decimal::Decimal;
use rustc_hash::FxHashMap;
use rustledger_core::{Amount, Cost, Currency, Inventory, Position};

/// One position of an inventory as it is output: the lots sharing its
/// `(units currency, cost)` key, netted.
///
/// `lot` is the first of those lots, which supplies the units currency and
/// the cost; `number` is the sum of their units. Borrowing the lot rather
/// than cloning it into a `Position` keeps the per-row netting free of
/// allocations and refcount traffic: it runs once per output row over every
/// lot the row's inventory holds.
#[derive(Debug, Clone, Copy)]
pub struct OutputPosition<'a> {
    /// The netted units.
    pub number: Decimal,
    /// The first lot of the key: its units currency and cost are the
    /// position's (its own units number is not; see `number`).
    pub lot: &'a Position,
}

impl OutputPosition<'_> {
    /// The units currency.
    #[must_use]
    pub fn currency(&self) -> &str {
        self.lot.units.currency.as_str()
    }

    /// The cost, for a position held at one.
    #[must_use]
    pub const fn cost(&self) -> Option<&Cost> {
        self.lot.cost.as_ref()
    }

    /// The position as an owned `Position`: `number` units of the lot's
    /// currency, at the lot's cost.
    #[must_use]
    pub fn to_position(&self) -> Position {
        Position {
            units: Amount::new(self.number, self.lot.units.currency.clone()),
            cost: self.lot.cost.clone(),
        }
    }
}

/// The positions `inv` shows as: one per `(units currency, cost)`, the lots
/// sharing that key summed, a position that sums to exactly zero dropped, in
/// display order.
///
/// This is what bean-query prints for an inventory cell (its text and CSV
/// output, beanquery 0.2.0), and every rustledger query surface writes an
/// inventory through it.
///
/// # Netting
///
/// The key is `(&Currency, Option<&Cost>)`, so two lots net only when their
/// cost agrees on number, currency, date and label. `rust_decimal`'s `Hash`
/// agrees with its `Eq` -- `1.00` and `1` compare equal AND hash equal -- so
/// lots written at `{1.00 USD}` and `{1 USD}` net together. The first lot of
/// a key supplies its cost.
///
/// # Zero positions
///
/// A position that nets to exactly zero is dropped. A running `balance`
/// keeps a lot that is bought and then fully sold as `0 HOOL {1 USD}`, where
/// beancount removes the key and shows nothing; dropping it here stands in
/// for that difference.
///
/// Only exactly zero: a sub-precision residual such as `0.0003183 USD` is a
/// real position, and bean-query 3.2.3 shows it (as `0.00 USD`). Rounding it
/// to the display precision is the renderer's business, not a reason to drop
/// it (#2015).
///
/// # Order
///
/// By units currency; then quantity, largest first; then a position held
/// without a cost ahead of one held at cost; then cost currency, cost number
/// (largest first), acquisition date and label. The order is total over
/// distinct keys, so it never depends on hash iteration order, and the sort
/// can be unstable.
///
/// # Cost
///
/// This runs once per output row over every lot the row holds, so on a
/// running `balance` over a lot-heavy account it is most of the query
/// (#2086, #3269). Netting borrows the lots and indexes them through an
/// `FxHashMap` sized up front. The sort is unstable, over small entries, keyed
/// by the quantity rescaled to an exact integer where every quantity of the
/// row fits in `i128`, and by the full comparator otherwise.
#[must_use]
pub fn output_positions(inv: &Inventory) -> Vec<OutputPosition<'_>> {
    let mut netted = netted_positions(inv);
    // The quantity comparison decides almost every pair, and comparing two
    // `Decimal`s unpacks both. Rescaled to the row's largest scale, every
    // quantity is an exact integer, and comparing those is comparing the
    // values. A quantity that does not fit rescaled (a scale-28 residual
    // next to a 20-digit integer) sorts the row through the comparator.
    let scale = netted.iter().map(|p| p.number.scale()).max().unwrap_or(0);
    let keyed: Option<Vec<(i128, OutputPosition<'_>)>> = netted
        .iter()
        .map(|p| Some((rescaled_mantissa(p.number, scale)?, *p)))
        .collect();
    let Some(mut keyed) = keyed else {
        netted.sort_unstable_by(display_order);
        return netted;
    };
    keyed.sort_unstable_by(|(qa, a), (qb, b)| {
        cmp_units_currency(a, b)
            .then_with(|| qb.cmp(qa))
            .then_with(|| cmp_cost(a, b))
    });
    netted.clear();
    netted.extend(keyed.into_iter().map(|(_, p)| p));
    netted
}

/// [`output_positions`] in no particular order: the lots netted by key, the
/// zero positions dropped, not sorted.
///
/// For a caller whose result cannot depend on the order, such as a
/// precision histogram, which counts samples. It must observe the same
/// positions that are printed: walking the raw lots counted a long-lived lot
/// once per row it survives in, which outvoted the fractional lots netting
/// against it (`545.4545455 COOL_FUND_USD` printed as `545`).
#[must_use]
pub fn netted_positions(inv: &Inventory) -> Vec<OutputPosition<'_>> {
    use std::collections::hash_map::Entry;

    let mut netted: Vec<OutputPosition<'_>> = Vec::with_capacity(inv.len());
    let mut index: FxHashMap<(&Currency, Option<&Cost>), usize> =
        FxHashMap::with_capacity_and_hasher(inv.len(), rustc_hash::FxBuildHasher);
    for lot in inv.positions().filter(|p| !p.is_empty()) {
        match index.entry((&lot.units.currency, lot.cost.as_ref())) {
            Entry::Occupied(at) => netted[*at.get()].number += lot.units.number,
            Entry::Vacant(slot) => {
                slot.insert(netted.len());
                netted.push(OutputPosition {
                    number: lot.units.number,
                    lot,
                });
            }
        }
    }
    netted.retain(|p| !p.number.is_zero());
    netted
}

/// `number`'s mantissa at `scale` (at least its own): the integer that is
/// `number * 10^scale`, or `None` past `i128`.
fn rescaled_mantissa(number: Decimal, scale: u32) -> Option<i128> {
    10i128
        .checked_pow(scale - number.scale())?
        .checked_mul(number.mantissa())
}

/// The order [`output_positions`] lists positions in.
///
/// [`output_positions`] sorts by a precomputed quantity key in place of the
/// middle comparison whenever it can, which orders exactly as this does; the
/// test `test_output_positions_quantity_key_orders_as_the_comparator` pins
/// the two together.
fn display_order(a: &OutputPosition<'_>, b: &OutputPosition<'_>) -> std::cmp::Ordering {
    cmp_units_currency(a, b)
        .then_with(|| cmp_decimal(b.number, a.number))
        .then_with(|| cmp_cost(a, b))
}

/// [`display_order`]'s first key: the units currency, ascending.
fn cmp_units_currency(a: &OutputPosition<'_>, b: &OutputPosition<'_>) -> std::cmp::Ordering {
    let (ca, cb) = (&a.lot.units.currency, &b.lot.units.currency);
    // `InternedStr`'s `==` compares pointers first, so one currency's lots,
    // the usual case, skip the string comparison.
    if ca == cb {
        std::cmp::Ordering::Equal
    } else {
        ca.cmp(cb)
    }
}

/// [`display_order`]'s last keys, between positions of one currency and
/// quantity: cost-less first, then cost currency, cost number descending,
/// date and label.
fn cmp_cost(a: &OutputPosition<'_>, b: &OutputPosition<'_>) -> std::cmp::Ordering {
    match (&a.lot.cost, &b.lot.cost) {
        (Some(ca), Some(cb)) => {
            // `!=` first: `InternedStr`'s `==` compares pointers before
            // bytes, so one cost currency's lots skip the string comparison
            // `cmp` would always make.
            if ca.currency != cb.currency {
                return ca.currency.cmp(&cb.currency);
            }
            let number_cmp = cmp_decimal(cb.number, ca.number);
            if number_cmp != std::cmp::Ordering::Equal {
                return number_cmp;
            }
            if ca.date != cb.date {
                return ca.date.cmp(&cb.date);
            }
            // Label is the last discriminator. It is part of `Cost`'s
            // `Eq`/`Hash`, so two lots differing only by label are separate
            // positions; without this they compared equal and their order
            // fell out of hash iteration, which could differ run to run.
            // With it the order is total: anything that still ties shares a
            // key and was already netted.
            ca.label.cmp(&cb.label)
        }
        (Some(_), None) => std::cmp::Ordering::Greater,
        (None, Some(_)) => std::cmp::Ordering::Less,
        (None, None) => std::cmp::Ordering::Equal,
    }
}

/// `a.cmp(&b)`, comparing the mantissas directly when the two share a scale.
///
/// At one scale the order of the values is the order of the mantissas (a
/// zero of either sign has mantissa 0, as `Decimal::cmp` treats `-0` and `0`
/// as equal). `Decimal::cmp` rescales first in general.
fn cmp_decimal(a: Decimal, b: Decimal) -> std::cmp::Ordering {
    if a.scale() == b.scale() {
        a.mantissa().cmp(&b.mantissa())
    } else {
        a.cmp(&b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::NaiveDate;

    fn cost(n: Decimal, ccy: &str, day: i8, label: Option<&str>) -> Option<Cost> {
        Some(Cost {
            number: n,
            currency: ccy.into(),
            date: Some(NaiveDate::constant(2024, 1, day)),
            label: label.map(str::to_string),
        })
    }

    fn pos(n: Decimal, ccy: &str, cost: Option<Cost>) -> Position {
        Position {
            units: Amount::new(n, ccy),
            cost,
        }
    }

    fn owned(positions: &[OutputPosition<'_>]) -> Vec<Position> {
        positions.iter().map(OutputPosition::to_position).collect()
    }

    /// A lot sold down to zero is not shown.
    ///
    /// Built the way a running `balance` is (`Inventory::new_shared`, one
    /// `add` per posting), where the sale merges into its lot and leaves a
    /// `0 HOOL {100 USD}` lot behind.
    #[test]
    fn test_output_positions_drops_a_lot_sold_to_zero() {
        let mut inv = Inventory::new_shared();
        inv.add(pos(dec!(10), "HOOL", cost(dec!(100), "USD", 2, None)))
            .expect("add");
        inv.add(pos(dec!(5), "HOOL", cost(dec!(120), "USD", 3, None)))
            .expect("add");
        inv.add(pos(dec!(-10), "HOOL", cost(dec!(100), "USD", 2, None)))
            .expect("add");
        assert!(
            inv.positions().any(|p| p.units.number.is_zero()),
            "the inventory keeps the emptied lot; this test is about dropping it"
        );

        assert_eq!(
            owned(&output_positions(&inv)),
            vec![pos(dec!(5), "HOOL", cost(dec!(120), "USD", 3, None))]
        );
        assert_eq!(netted_positions(&inv).len(), 1);
    }

    /// Lots at one cost that the inventory holds apart -- a lot and a sale
    /// from it, added as they are in a running `balance` -- net into one
    /// position.
    #[test]
    fn test_output_positions_nets_lots_at_one_cost() {
        let mut inv = Inventory::new_shared();
        inv.add(pos(dec!(10), "HOOL", cost(dec!(100), "USD", 2, None)))
            .expect("add");
        inv.add(pos(dec!(-4), "HOOL", cost(dec!(100), "USD", 2, None)))
            .expect("add");
        assert_eq!(
            owned(&output_positions(&inv)),
            vec![pos(dec!(6), "HOOL", cost(dec!(100), "USD", 2, None))]
        );
    }

    /// Ordering is deterministic for lots that differ only by cost label.
    ///
    /// `Cost`'s `Eq`/`Hash` include `label`, so `{1 USD, "lot-a"}` and
    /// `{1 USD, "lot-b"}` stay separate entries. Before the label tie-break
    /// they compared Equal and their relative order came from hash
    /// iteration. Rebuilding the inventory many times is the point: a single
    /// construction cannot observe the instability.
    #[test]
    fn test_output_positions_label_only_lots_have_deterministic_order() {
        let mut orderings = std::collections::HashSet::new();
        for _ in 0..200 {
            let mut inv = Inventory::new();
            inv.add(pos(dec!(2), "AAA", cost(dec!(1), "USD", 1, Some("lot-b"))))
                .expect("add");
            inv.add(pos(dec!(2), "AAA", cost(dec!(1), "USD", 1, Some("lot-a"))))
                .expect("add");
            let labels: Vec<String> = output_positions(&inv)
                .iter()
                .filter_map(|p| p.cost()?.label.clone())
                .collect();
            orderings.insert(labels.join(","));
        }
        assert_eq!(
            orderings,
            std::collections::HashSet::from(["lot-a,lot-b".to_string()]),
            "order must be stable and label-ascending"
        );
    }

    /// Lots whose costs are numerically equal but written at different
    /// scales -- `{1.00 USD}` and `{1 USD}` -- net into one position.
    ///
    /// Load-bearing for the `(Currency, Option<Cost>)` key, which relies on
    /// `rust_decimal`'s `Hash` agreeing with its `Eq`. If that ever stopped
    /// holding, the lots would silently stop netting and the cell would show
    /// two positions where beancount shows one.
    #[test]
    fn test_output_positions_costs_equal_at_different_scales_net_together() {
        let mut inv = Inventory::new();
        inv.add(pos(dec!(2), "AAA", cost(dec!(1.00), "USD", 1, None)))
            .expect("add");
        inv.add(pos(dec!(3), "AAA", cost(dec!(1), "USD", 1, None)))
            .expect("add");

        let got = output_positions(&inv);
        assert_eq!(
            got.len(),
            1,
            "`{{1.00 USD}}` and `{{1 USD}}` are one lot: {got:?}"
        );
        assert_eq!(got[0].number, dec!(5));
    }

    /// Display order: currency, then quantity descending, then cost-less
    /// ahead of held-at-cost, then cost currency ascending, cost number
    /// descending, and acquisition date ascending.
    ///
    /// Each lot has a DISTINCT cost key on purpose; sharing one would net the
    /// lots together and the tie-break would never be compared.
    #[test]
    fn test_output_positions_display_order() {
        let mut inv = Inventory::new();
        // Deliberately inserted out of display order.
        for p in [
            pos(dec!(5), "ZZZ", None),
            pos(dec!(1), "AAA", cost(dec!(2), "USD", 2, None)),
            pos(dec!(1), "AAA", cost(dec!(2), "USD", 1, None)),
            pos(dec!(1), "AAA", cost(dec!(3), "USD", 1, None)),
            pos(dec!(1), "AAA", cost(dec!(2), "EUR", 1, None)),
            pos(dec!(1), "AAA", None),
            pos(dec!(7), "AAA", None),
        ] {
            inv.add(p).expect("add");
        }

        assert_eq!(
            owned(&output_positions(&inv)),
            vec![
                // Quantity descending within a currency. The two cost-less
                // AAA lots share a key, so they net to 8.
                pos(dec!(8), "AAA", None),
                // Equal quantities: cost currency ascending...
                pos(dec!(1), "AAA", cost(dec!(2), "EUR", 1, None)),
                // ...then cost number DESCENDING...
                pos(dec!(1), "AAA", cost(dec!(3), "USD", 1, None)),
                // ...then acquisition date ascending.
                pos(dec!(1), "AAA", cost(dec!(2), "USD", 1, None)),
                pos(dec!(1), "AAA", cost(dec!(2), "USD", 2, None)),
                pos(dec!(5), "ZZZ", None),
            ]
        );
    }

    /// The quantity key `output_positions` sorts by orders exactly as
    /// `display_order` does: across scales (`5`, `5.0`, `4.99`), signs,
    /// several currencies, ties broken by cost, and a row whose quantities
    /// cannot all be rescaled (which takes the comparator instead).
    #[test]
    fn test_output_positions_quantity_key_orders_as_the_comparator() {
        let quantities = [
            dec!(5),
            dec!(5.0),
            dec!(4.99),
            dec!(-3),
            dec!(-3.000001),
            dec!(0.0000000000000000000000000001),
            dec!(12),
            dec!(-0.5),
        ];
        let big = Decimal::from_i128_with_scale(79_000_000_000_000_000_000_000_000, 0);
        for rows in [
            &quantities[..],
            &[big, dec!(0.0000000000000000000000000001), dec!(1)][..],
        ] {
            let mut inv = Inventory::new();
            for (i, n) in rows.iter().enumerate() {
                let day = i8::try_from(i % 3 + 1).expect("small");
                for ccy in ["AAA", "BBB"] {
                    // Two lots per quantity at different costs, so equal
                    // quantities fall to the cost keys.
                    let at = dec!(10) + Decimal::from(i);
                    inv.add(pos(*n, ccy, cost(at, "USD", day, None)))
                        .expect("add");
                    inv.add(pos(*n, ccy, cost(dec!(20), "USD", day, None)))
                        .expect("add");
                }
            }
            let mut expected = netted_positions(&inv);
            expected.sort_by(display_order);
            assert_eq!(owned(&output_positions(&inv)), owned(&expected));
        }
    }
}
