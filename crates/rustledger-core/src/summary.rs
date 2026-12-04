//! The opening-balance summary of beancount's `summarize`: its date and its
//! postings.
//!
//! The canonical home of the summary shape shared by BQL's `OPEN ON`
//! (`rustledger-query`'s `summarize`) and the date window's clamp
//! (`rustledger-ops`'s `clamp`, behind `rledger report --from` and the FFI
//! component's clamp that rustfava runs for Fava's time filter). Both stand in
//! for beancount's `summarize.clamp_opt` / `summarize.open`, and the clamp's
//! own copy drifted from it twice (#3236): it dated the summary on the
//! window's first day, so a sale on that day was booked before the lot it
//! sells, and it balanced a held lot with the lot itself negated, so the
//! contra account booked lots. The balances themselves are summed by
//! [`OrderedBalance`](crate::OrderedBalance).

use crate::{Amount, CostNumber, CostSpec, NaiveDate, OverflowError, Position, Posting};

/// The date of the summary of everything before `begin`: the day before.
///
/// beancount dates it there so that it sorts before every entry of `begin`
/// itself, whatever their type or line: a sale on the window's first day
/// finds the lot the summary opened.
///
/// # Errors
///
/// `begin` is the first representable day, which has no day before. Nothing
/// precedes it either, so there is nothing to summarize.
pub fn summary_date(begin: NaiveDate) -> Result<NaiveDate, jiff::Error> {
    begin.yesterday()
}

/// A position's cost amount: its units times its per-unit cost, or the units
/// themselves when it is held without cost. beancount's `convert.get_cost`.
///
/// # Errors
///
/// [`OverflowError`] when the product leaves the `Decimal` range.
pub fn cost_amount(position: &Position) -> Result<Amount, OverflowError> {
    let Some(cost) = position.cost.as_ref() else {
        return Ok(position.units.clone());
    };
    let number = position
        .units
        .number
        .checked_mul(cost.number)
        .ok_or_else(|| OverflowError {
            currency: cost.currency.clone(),
        })?;
    Ok(Amount::new(number, cost.currency.clone()))
}

/// The cost spec naming the lot a position holds: its per-unit cost, date
/// and label. `None` for a position held without cost.
#[must_use]
pub fn lot_cost_spec(position: &Position) -> Option<CostSpec> {
    position.cost.as_ref().map(|cost| CostSpec {
        number: Some(CostNumber::PerUnit { value: cost.number }),
        currency: Some(cost.currency.clone()),
        date: cost.date,
        label: cost.label.clone(),
        merge: false,
    })
}

/// The postings of the summary that opens `account` holding `positions`,
/// balanced against `contra` (`account_previous_balances`).
///
/// Per position, in order: the position itself, naming its lot, then its
/// cost amount ([`cost_amount`]) negated on `contra`. A held lot's contra
/// leg is its weight in the cost currency, never the lot negated: the
/// transaction balances by weight either way, but a negated lot is a lot
/// operation on `contra`, which fails to book once `contra` holds the same
/// commodity without a cost (#3236). Zero positions are skipped.
///
/// # Errors
///
/// [`OverflowError`] when a position's cost amount leaves the `Decimal`
/// range.
pub fn opening_summary_postings(
    account: &str,
    positions: &[Position],
    contra: &str,
) -> Result<Vec<Posting>, OverflowError> {
    let mut postings = Vec::with_capacity(positions.len() * 2);
    for position in positions {
        if position.units.number.is_zero() {
            continue;
        }
        let mut held = Posting::new(account, position.units.clone());
        if let Some(spec) = lot_cost_spec(position) {
            held = held.with_cost(spec);
        }
        let cost = cost_amount(position)?;
        postings.push(held);
        postings.push(Posting::new(
            contra,
            Amount::new(-cost.number, cost.currency),
        ));
    }
    Ok(postings)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cost, naive_date};
    use rust_decimal_macros::dec;

    #[test]
    fn test_summary_date_is_the_day_before() {
        assert_eq!(
            summary_date(naive_date(2020, 1, 3).unwrap()).unwrap(),
            naive_date(2020, 1, 2).unwrap()
        );
        assert!(summary_date(NaiveDate::MIN).is_err());
    }

    #[test]
    fn test_opening_summary_postings_contra_is_the_lot_weight() {
        let lot = Position::with_cost(
            Amount::new(dec!(10), "EUR"),
            Cost::new(dec!(1.10), "USD").with_date(naive_date(2020, 1, 2).unwrap()),
        );
        let cash = Position::simple(Amount::new(dec!(-11.00), "USD"));
        let zero = Position::simple(Amount::new(dec!(0), "GBP"));
        let postings =
            opening_summary_postings("Assets:B", &[lot, zero, cash], "Equity:Opening-Balances")
                .unwrap();
        let legs: Vec<(String, String, bool)> = postings
            .iter()
            .map(|p| {
                (
                    p.account.to_string(),
                    p.amount().unwrap().to_string(),
                    p.cost.is_some(),
                )
            })
            .collect();
        let want = [
            ("Assets:B", "10 EUR", true),
            ("Equity:Opening-Balances", "-11.00 USD", false),
            ("Assets:B", "-11.00 USD", false),
            ("Equity:Opening-Balances", "11.00 USD", false),
        ];
        let want: Vec<(String, String, bool)> = want
            .iter()
            .map(|(a, u, c)| ((*a).to_string(), (*u).to_string(), *c))
            .collect();
        assert_eq!(legs, want);
        let spec = postings[0].cost.as_deref().unwrap();
        assert_eq!(spec.date, naive_date(2020, 1, 2));
        assert_eq!(spec.number.and_then(|n| n.per_unit()), Some(dec!(1.10)));
    }
}
