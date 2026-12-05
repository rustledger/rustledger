//! A running balance with Python beancount's `Inventory` semantics, summed
//! exactly: [`OrderedBalance`].
//!
//! The canonical home of the summarization balance shared by BQL's
//! `OPEN ON` / `CLOSE` (`rustledger-query`'s `summarize`, #3221) and the date
//! window's clamp (`rustledger-ops`'s `clamp`, behind `rledger report --from`
//! and the FFI component's clamp that rustfava runs for Fava's time filter).
//! Both reproduce beancount's `summarize` steps, and both used to re-derive
//! the sum with a per-step fold padded to the widest scale, which ignored
//! beancount's zero-drops.

use std::collections::BTreeMap;

use bigdecimal::{BigDecimal, Zero};
use rustc_hash::FxHashMap;

use crate::{
    Amount, Cost, Currency, Decimal, OverflowError, Position, checked_add_exact, checked_mul_exact,
    decimal_from_big_python_scale, to_bigdecimal,
};

/// A number summed exactly: a `Decimal` while every step is exact, a
/// `BigDecimal` from the first step a `Decimal` would have to round.
#[derive(Clone, Debug)]
enum Exact {
    Fast(Decimal),
    Big(BigDecimal),
}

impl Exact {
    fn add(&mut self, term: &Self) {
        if let (Self::Fast(sum), Self::Fast(term)) = (&*self, term)
            && let Some(next) = checked_add_exact(*sum, *term)
        {
            *self = Self::Fast(next);
            return;
        }
        *self = Self::Big(self.big() + term.big());
    }

    fn mul(&self, factor: Decimal) -> Self {
        match self {
            Self::Fast(number) => checked_mul_exact(*number, factor).map_or_else(
                || Self::Big(to_bigdecimal(*number) * to_bigdecimal(factor)),
                Self::Fast,
            ),
            Self::Big(number) => Self::Big(number * to_bigdecimal(factor)),
        }
    }

    fn big(&self) -> BigDecimal {
        match self {
            Self::Fast(number) => to_bigdecimal(*number),
            Self::Big(number) => number.clone(),
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            Self::Fast(number) => number.is_zero(),
            Self::Big(number) => number.is_zero(),
        }
    }

    /// The `Decimal` at Python's `scale`, padded once and, for a value a
    /// `Decimal` cannot hold, rounded once
    /// ([`decimal_from_big_python_scale`]).
    ///
    /// `scale` is capped at `Decimal::MAX_SCALE`: an at-cost key's scale is
    /// the units' plus the cost's (`11.7230 × 2.184594387102277573999829395`
    /// is 31 places), and `rescale` pads a nonzero value past 28 while the
    /// mantissa has room, giving a `Decimal` whose `Display` panics.
    fn decimal(&self, scale: u32) -> Option<Decimal> {
        let scale = scale.min(Decimal::MAX_SCALE);
        match self {
            Self::Fast(number) => {
                let mut number = *number;
                if number.scale() < scale {
                    number.rescale(scale);
                }
                Some(number)
            }
            Self::Big(number) => decimal_from_big_python_scale(number, scale),
        }
    }
}

/// A position's key in an [`OrderedBalance`]: beancount's
/// `(currency, cost)`.
type BalanceKey = (Currency, Option<Cost>);

/// A running balance with Python beancount's `Inventory` semantics, in exact
/// arithmetic.
///
/// Positions are keyed by `(currency, cost)` in the order they first
/// appear, a key DROPPED when its units reach zero and appended again, with
/// the new term's scale, if it comes back.
///
/// This is the balance beancount's `summarize` functions build (`open`,
/// `close`, `clamp`): per-account balances by plain inventory addition,
/// moved at cost (`convert.get_cost`) into earnings and conversions. Its
/// order is the order beancount lists a summary's postings in (on the #2406
/// conversions ledger, the USD posting before the EUR one, although EUR
/// appeared first: its balance crossed zero on the way). The drop decides
/// the SCALE too: a key's units carry Python's scale for an exact sum, the
/// widest term's, but only since the key last came back. A balance that
/// moves `1.005 USD` in and out, then `-11 USD`, holds `-11 USD`, where a
/// running sum padded to the widest scale seen gives `-11.000`.
///
/// The conversion residual and the earnings are differences of large
/// balances, and the dust that is left is the whole answer. A `Decimal`
/// running balance rounds a balance that needs more digits than the mantissa
/// holds (three-way `split_expenses` shares make `312.966…663`, 30 digits):
/// on #3216's ledger the residual came to exactly zero, or to a value that
/// depended on the order the accounts were met in, where the postings leave
/// `-1.1E-26 USD`.
///
/// Stricter than Python, deliberately (the #1240 exact-residual tier):
/// beancount adds in its 28-digit context, and `transfer_balances` rounds
/// each account's balance before moving it, so beancount 3.2.3 books
/// `+7E-26` conversions and `+1E-25` earnings on that ledger, and on
/// `duxbury2015.beancount` leaves `-3E-28 USD` on three expense accounts it
/// was meant to clear. These are beancount's own steps with the rounding
/// taken out: beancount run in a 200-digit decimal context gives exactly
/// these values, scales and orders. Each result is rounded at most once,
/// when it is read ([`Self::positions`]).
#[derive(Clone, Debug, Default)]
pub struct OrderedBalance {
    /// Each held key's position (its units number unused), its exact units
    /// and their scale, by the sequence number of the key's arrival.
    held: BTreeMap<u64, (Position, Exact, u32)>,
    /// Each held key's sequence number.
    slots: FxHashMap<BalanceKey, u64>,
    next: u64,
}

impl OrderedBalance {
    /// An empty balance.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Whether no key is held: every key that came in has gone back to zero.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.held.is_empty()
    }

    /// Add `position`'s units, as a posting adds to beancount's `Inventory`.
    pub fn add(&mut self, position: &Position) {
        let number = position.units.number;
        self.add_exact(position, &Exact::Fast(number), number.scale());
    }

    fn add_exact(&mut self, position: &Position, number: &Exact, scale: u32) {
        let key = (position.units.currency.clone(), position.cost.clone());
        let held = self.slots.get(&key).copied();
        if let Some(slot) = held {
            if let Some((_, units, held_scale)) = self.held.get_mut(&slot) {
                units.add(number);
                *held_scale = (*held_scale).max(scale);
                if units.is_zero() {
                    self.held.remove(&slot);
                    self.slots.remove(&key);
                }
            }
        } else if !number.is_zero() {
            self.held
                .insert(self.next, (position.clone(), number.clone(), scale));
            self.slots.insert(key, self.next);
            self.next += 1;
        }
    }

    /// Add each of `other`'s positions at cost, in its order: its units times
    /// its per-unit cost, exactly, at the product's scale (beancount's
    /// `convert.get_cost`). A cost-less position adds its units.
    pub fn add_at_cost(&mut self, other: &Self) {
        for (position, units, scale) in other.held.values() {
            match &position.cost {
                None => self.add_exact(position, units, *scale),
                Some(cost) => self.add_exact(
                    &Position::simple(Amount::new(Decimal::ZERO, cost.currency.clone())),
                    &units.mul(cost.number),
                    scale + cost.number.scale(),
                ),
            }
        }
    }

    /// This balance at cost, beancount's `reduce(convert.get_cost)`.
    #[must_use]
    pub fn at_cost(&self) -> Self {
        let mut at_cost = Self::default();
        at_cost.add_at_cost(self);
        at_cost
    }

    /// The balance's positions, in key order, each rounded at most once.
    ///
    /// # Errors
    ///
    /// [`OverflowError`] for a balance no `Decimal` can hold.
    pub fn positions(&self) -> Result<Vec<Position>, OverflowError> {
        self.held
            .values()
            .map(|(key, units, scale)| {
                let number = units.decimal(*scale).ok_or_else(|| OverflowError {
                    currency: key.units.currency.clone(),
                })?;
                let mut position = key.clone();
                position.units.number = number;
                Ok(position)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{naive_date, python_inventory_str};
    use rust_decimal_macros::dec;

    fn amount(n: Decimal, c: &str) -> Position {
        Position::simple(Amount::new(n, c))
    }

    /// Python's `str(Inventory)` of the balance.
    fn render(balance: &OrderedBalance) -> String {
        python_inventory_str(&balance.positions().expect("fits"))
    }

    /// Python drops a key that reaches zero, and never adds one that starts
    /// there: a zero-amount posting leaves no trace in the balance.
    #[test]
    fn test_ordered_balance_never_holds_a_zero_position() {
        let mut balance = OrderedBalance::new();
        balance.add(&amount(dec!(0), "USD"));
        balance.add(&amount(dec!(5.00), "EUR"));
        assert_eq!(render(&balance), "(5.00 EUR)");
        balance.add(&amount(dec!(-5.00), "EUR"));
        assert_eq!(render(&balance), "()");
        assert!(balance.is_empty());
    }

    /// beancount's `Position.sortkey`: the eight ranked currencies first in
    /// their order, then any other by the LENGTH of its code, then units.
    #[test]
    fn test_ordered_balance_renders_as_beancount_sorts_an_inventory() {
        let mut balance = OrderedBalance::new();
        for (n, c) in [
            (dec!(1), "ABCD"),
            (dec!(2), "XYZ"),
            (dec!(3), "EUR"),
            (dec!(4), "CHF"),
            (dec!(5), "USD"),
        ] {
            balance.add(&amount(n, c));
        }
        assert_eq!(render(&balance), "(5 USD, 3 EUR, 4 CHF, 2 XYZ, 1 ABCD)");
    }

    /// A key that returns to zero is dropped, and comes back at the END, with
    /// the scale of the terms after it: `1.005` in and out, then `-11`, holds
    /// `-11`, listed after the `EUR` that arrived while it was gone.
    #[test]
    fn test_ordered_balance_restarts_a_dropped_keys_scale_and_order() {
        let mut balance = OrderedBalance::new();
        balance.add(&amount(dec!(1.005), "USD"));
        balance.add(&amount(dec!(-1.005), "USD"));
        balance.add(&amount(dec!(10), "EUR"));
        balance.add(&amount(dec!(-11), "USD"));
        let numbers: Vec<String> = balance
            .positions()
            .unwrap()
            .iter()
            .map(|p| p.units.to_string())
            .collect();
        assert_eq!(numbers, ["10 EUR", "-11 USD"]);
        // While held, the widest term's scale, as Python adds.
        balance.add(&amount(dec!(0.50), "USD"));
        assert_eq!(
            balance.positions().unwrap()[1].units.number.to_string(),
            "-10.50"
        );
    }

    /// A lot's cost is its units times its per-unit cost at the product's
    /// scale, summed exactly, so a balance past a `Decimal`'s digits is
    /// rounded once, when it is read.
    #[test]
    fn test_ordered_balance_at_cost_is_exact() {
        let date = naive_date(2024, 1, 1).unwrap();
        let lot = |units: Decimal, per_unit: Decimal| {
            Position::with_cost(
                Amount::new(units, "XYZ"),
                Cost::new(per_unit, "USD").with_date(date),
            )
        };
        let mut balance = OrderedBalance::new();
        balance.add(&lot(dec!(3), dec!(1.10)));
        balance.add(&amount(dec!(-3.3), "USD"));
        assert_eq!(render(&balance.at_cost()), "()", "3 x 1.10 - 3.3 is zero");

        // Each term fits a `Decimal`; their sum needs 30 digits.
        let mut balance = OrderedBalance::new();
        balance.add(&amount(dec!(300.10333333333333333333333333), "USD"));
        balance.add(&amount(dec!(12.863333333333333333333333333), "USD"));
        balance.add(&amount(dec!(-312.96666666666666666666666666), "USD"));
        assert_eq!(
            balance.positions().unwrap()[0].units.number.to_string(),
            "0.000000000000000000000000003"
        );
    }

    /// A balance that leaves the range part-way and comes back is exact; one
    /// whose value cannot be held is refused rather than rounded.
    #[test]
    fn test_ordered_balance_positions_refuses_an_overflow() {
        let mut balance = OrderedBalance::new();
        balance.add(&amount(Decimal::MAX, "USD"));
        balance.add(&amount(Decimal::MAX, "USD"));
        assert!(balance.positions().is_err());
        balance.add(&amount(-Decimal::MAX, "USD"));
        balance.add(&amount(dec!(-1), "USD"));
        assert_eq!(
            balance.positions().unwrap()[0].units.number,
            Decimal::MAX - Decimal::ONE
        );
    }

    /// A balance holding anything is not empty, at cost too.
    #[test]
    fn test_ordered_balance_is_empty_only_when_nothing_is_held() {
        let mut balance = OrderedBalance::new();
        assert!(balance.is_empty());
        balance.add(&amount(dec!(1), "USD"));
        assert!(!balance.is_empty());
        assert!(!balance.at_cost().is_empty());
    }

    /// `at_cost` moves each lot as its units times its per-unit cost, in the
    /// cost currency, and a cost-less position as its units.
    #[test]
    fn test_ordered_balance_at_cost_moves_each_lot_at_its_cost() {
        let date = naive_date(2024, 1, 1).unwrap();
        let mut balance = OrderedBalance::new();
        balance.add(&Position::with_cost(
            Amount::new(dec!(3), "XYZ"),
            Cost::new(dec!(1.10), "USD").with_date(date),
        ));
        balance.add(&amount(dec!(2.5), "EUR"));
        assert_eq!(render(&balance.at_cost()), "(3.30 USD, 2.5 EUR)");
    }

    /// A lot whose cost needs more places than a `Decimal` holds is moved
    /// exactly and rounded once when read, and so is a lot whose units
    /// already left the range: both products go through `BigDecimal`.
    #[test]
    fn test_ordered_balance_at_cost_multiplies_past_a_decimal_exactly() {
        let date = naive_date(2024, 1, 1).unwrap();
        let lot = |units: Decimal, per_unit: Decimal| {
            Position::with_cost(
                Amount::new(units, "XYZ"),
                Cost::new(per_unit, "USD").with_date(date),
            )
        };

        // `0.5 x 0.1234…79` needs 29 places.
        let mut balance = OrderedBalance::new();
        balance.add(&lot(dec!(0.5), dec!(0.1234567890123456789012345679)));
        let expected: Decimal = "0.06172839450617283945061728395".parse().unwrap();
        assert_eq!(
            balance.at_cost().positions().unwrap()[0].units.number,
            expected
        );

        // Units of `2 x Decimal::MAX` (held exactly, past the range) at half
        // a unit each cost exactly `Decimal::MAX`.
        let mut balance = OrderedBalance::new();
        balance.add(&lot(Decimal::MAX, dec!(0.5)));
        balance.add(&lot(Decimal::MAX, dec!(0.5)));
        assert!(balance.positions().is_err(), "the units cannot be read");
        let at_cost = balance.at_cost().positions().unwrap();
        assert_eq!(at_cost[0].units.number, Decimal::MAX);
        assert_eq!(at_cost[0].units.currency.as_str(), "USD");
    }

    /// A product's scale is the units' places plus the cost's, which can pass
    /// the 28 a `Decimal` carries. The balance is read at 28 places: padded to
    /// the product's 30 (or 31), its `Decimal` panicked when displayed.
    #[test]
    fn test_ordered_balance_at_cost_caps_a_products_scale_at_28() {
        let date = naive_date(2018, 1, 1).unwrap();
        let lot = |units: Decimal, per_unit: Decimal| {
            Position::with_cost(
                Amount::new(units, "N"),
                Cost::new(per_unit, "GBP").with_date(date),
            )
        };
        // 17 + 13 places: the product `0.01` fits a `Decimal` exactly.
        let mut balance = OrderedBalance::new();
        balance.add(&lot(dec!(0.10000000000000000), dec!(0.1000000000000)));
        let number = balance.at_cost().positions().unwrap()[0].units.number;
        assert_eq!(number.scale(), Decimal::MAX_SCALE);
        assert_eq!(number.to_string(), "0.0100000000000000000000000000");

        // 4 + 27 places, and the residual needs more digits than a `Decimal`.
        let mut balance = OrderedBalance::new();
        balance.add(&lot(dec!(11.7230), dec!(2.184594387102277573999829395)));
        balance.add(&amount(dec!(-25.61), "GBP"));
        let number = balance.at_cost().positions().unwrap()[0].units.number;
        assert_eq!(number.scale(), Decimal::MAX_SCALE);
        assert_eq!(number.to_string(), "-0.0000000000000000000000000024");
    }

    /// A zero term keeps its scale, as Python's addition does: `5 USD` and
    /// then `0.00 USD` hold `5.00 USD`, though `Decimal`'s own sum drops the
    /// zero's two places.
    #[test]
    fn test_ordered_balance_keeps_a_zero_terms_scale() {
        let mut balance = OrderedBalance::new();
        balance.add(&amount(dec!(5), "USD"));
        balance.add(&amount(dec!(0.00), "USD"));
        assert_eq!(render(&balance), "(5.00 USD)");
    }

    /// A lot's cost carries the product's scale, the units' places plus the
    /// cost's, even when it is zero: `3 XYZ {0.00 USD}` moved onto `5 USD`
    /// holds `5.00 USD`, as beancount's `get_cost` sum does.
    #[test]
    fn test_ordered_balance_at_cost_keeps_a_zero_products_scale() {
        let mut balance = OrderedBalance::new();
        balance.add(&amount(dec!(5), "USD"));
        balance.add(&Position::with_cost(
            Amount::new(dec!(3), "XYZ"),
            Cost::new(dec!(0.00), "USD").with_date(naive_date(2024, 1, 1).unwrap()),
        ));
        assert_eq!(render(&balance.at_cost()), "(5.00 USD)");
    }
}
