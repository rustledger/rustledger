//! The positions an inventory value shows as, on every output surface.
//!
//! A query cell holding an inventory (a running `balance`, a `sum(position)`)
//! is written by the CLI's text, CSV, beancount and JSON writers, by the WASM
//! `query` and by the WIT component's `query`. Each of them turns the
//! inventory into a list of positions, and they used to do it differently:
//! text and CSV netted the lots and dropped the empty ones, while the CLI's
//! JSON, WASM and the component listed the raw lots, a lot sold down to zero
//! included (#3261). [`output_positions`] is the one definition they all call.

use rust_decimal::Decimal;
use rustc_hash::FxHashMap;
use rustledger_core::{Amount, Cost, Currency, Inventory, Position};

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
/// The key is the typed `(Currency, Option<Cost>)`, so two lots net only when
/// their cost agrees on number, currency, date and label. `rust_decimal`'s
/// `Hash` agrees with its `Eq`, so lots written at `{1.00 USD}` and
/// `{1 USD}` net together.
///
/// # Zero positions
///
/// A position that nets to exactly zero is dropped. `Inventory::add`
/// coalesces same-key lots, so a lot bought and then fully sold stays in the
/// inventory as `0 HOOL {1 USD}`, where beancount removes the key and shows
/// nothing; dropping it here stands in for that difference.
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
/// distinct keys, so it never depends on hash iteration order.
#[must_use]
pub fn output_positions(inv: &Inventory) -> Vec<Position> {
    use std::collections::hash_map::Entry;

    // Netted by index into `netted`, the key and each lot borrowed: this runs
    // once per OUTPUT ROW over every lot the row's inventory holds (a running
    // `balance`), so nothing is cloned until the result is built. The first
    // lot of a key supplies its cost. `FxHashMap`, sized up front: `SipHash`
    // plus the rehash of a map grown from empty was a fifth of the run
    // (#2086). The hasher cannot reach the output because the sort is total.
    let mut netted: Vec<(Decimal, &Position)> = Vec::with_capacity(inv.len());
    let mut index: FxHashMap<(&Currency, Option<&Cost>), usize> =
        FxHashMap::with_capacity_and_hasher(inv.len(), rustc_hash::FxBuildHasher);
    for lot in inv.positions().filter(|p| !p.is_empty()) {
        match index.entry((&lot.units.currency, lot.cost.as_ref())) {
            Entry::Occupied(at) => netted[*at.get()].0 += lot.units.number,
            Entry::Vacant(slot) => {
                slot.insert(netted.len());
                netted.push((lot.units.number, lot));
            }
        }
    }
    netted.retain(|(number, _)| !number.is_zero());
    // Unstable is safe: the order is total over distinct keys, and the keys
    // are distinct once netted.
    netted.sort_unstable_by(|(na, a), (nb, b)| display_order(*na, a, *nb, b));
    netted
        .into_iter()
        .map(|(number, lot)| Position {
            units: Amount::new(number, lot.units.currency.clone()),
            cost: lot.cost.clone(),
        })
        .collect()
}

/// The order [`output_positions`] lists positions in, for two netted
/// positions: `na` units of `a`'s currency and cost, and `nb` of `b`'s.
fn display_order(na: Decimal, a: &Position, nb: Decimal, b: &Position) -> std::cmp::Ordering {
    a.units
        .currency
        .cmp(&b.units.currency)
        .then_with(|| cmp_decimal(nb, na))
        .then_with(|| match (&a.cost, &b.cost) {
            (Some(ca), Some(cb)) => ca
                .currency
                .cmp(&cb.currency)
                .then_with(|| cmp_decimal(cb.number, ca.number))
                .then_with(|| ca.date.cmp(&cb.date))
                // Label is the last discriminator. It is part of `Cost`'s
                // `Eq`/`Hash`, so two lots differing only by label are
                // separate positions; without this they compared equal and
                // their order fell out of hash iteration, which could differ
                // run to run.
                .then_with(|| ca.label.cmp(&cb.label)),
            (Some(_), None) => std::cmp::Ordering::Greater,
            (None, Some(_)) => std::cmp::Ordering::Less,
            (None, None) => std::cmp::Ordering::Equal,
        })
}

/// `a.cmp(&b)`, comparing the mantissas directly when the two share a scale
/// (the usual case for one commodity's lots), where the order of the values
/// is the order of the mantissas. A zero of either sign has mantissa 0, as
/// `Decimal::cmp` treats `-0` and `0` as equal.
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

    fn cost(n: rust_decimal::Decimal, ccy: &str, day: i8, label: Option<&str>) -> Option<Cost> {
        Some(Cost {
            number: n,
            currency: ccy.into(),
            date: Some(NaiveDate::constant(2024, 1, day)),
            label: label.map(str::to_string),
        })
    }

    fn pos(n: rust_decimal::Decimal, ccy: &str, cost: Option<Cost>) -> Position {
        Position {
            units: Amount::new(n, ccy),
            cost,
        }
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

        let got = output_positions(&inv);
        assert_eq!(
            got,
            vec![pos(dec!(5), "HOOL", cost(dec!(120), "USD", 3, None))]
        );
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
            output_positions(&inv),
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
                .into_iter()
                .filter_map(|p| p.cost?.label)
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
    /// Load-bearing for the typed `(Currency, Option<Cost>)` key, which
    /// relies on `rust_decimal`'s `Hash` agreeing with its `Eq`. If that ever
    /// stopped holding, the lots would silently stop netting and the cell
    /// would show two positions where beancount shows one.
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
        assert_eq!(got[0].units.number, dec!(5));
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
            output_positions(&inv),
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
}
