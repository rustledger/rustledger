//! The one rule for "these two can be the same transaction" by date and
//! amount (ingestion decisions 25 and 27).
//!
//! `rledger verify` pairs statement lines with ledger entries by it
//! ([`crate::settlement::match_lines_dated`]), and `rledger extract` uses it
//! to find a feed transaction the ledger already holds under a nearby date
//! ([`crate::dedup::find_import_duplicates`]'s near-date pass), so the two
//! commands cannot disagree about what counts as the same transaction:
//!
//! - the amounts are equal (the caller compares on one account and one
//!   commodity);
//! - some date of one side is at most the tolerance away from some date of
//!   the other. Each side gives its dates: its own date and, for a feed
//!   entry, its `rledger-transacted:` purchase date.
//!
//! The tolerance defaults to [`DEFAULT_DATE_TOLERANCE_DAYS`] in both
//! commands (`--date-tolerance`).

use rust_decimal::Decimal;
use rustledger_core::NaiveDate;

pub use crate::settlement::DEFAULT_DATE_TOLERANCE_DAYS;

/// Days from `a` to `b`, absolute: the one date distance the matching rule
/// and `verify`'s near-miss hints measure by.
#[must_use]
pub fn days_apart(a: NaiveDate, b: NaiveDate) -> u32 {
    // Civil dates span at most ~20 000 years, far inside u32 in days.
    (b - a).get_days().unsigned_abs()
}

/// Whether `a` and `b` can be the same transaction under the canonical rule.
///
/// See the module docs. `Some(days)` is how many days apart their closest
/// dates are; `None` when the amounts differ, either side has no date, or every
/// pair of dates is more than `tolerance_days` apart.
///
/// ```
/// use rust_decimal::Decimal;
/// use rustledger_ops::matching::date_amount_match;
///
/// let d = |s: &str| s.parse().unwrap();
/// let sixty = Decimal::new(-6000, 2);
/// // Entered on the 20th; the feed posted it on the 18th, bought the 17th.
/// assert_eq!(
///     date_amount_match(sixty, &[d("2026-11-20")], sixty, &[d("2026-11-18"), d("2026-11-17")], 3),
///     Some(2)
/// );
/// assert_eq!(date_amount_match(sixty, &[d("2026-11-25")], sixty, &[d("2026-11-18")], 3), None);
/// assert_eq!(date_amount_match(sixty, &[d("2026-11-18")], Decimal::ONE, &[d("2026-11-18")], 3), None);
/// ```
#[must_use]
pub fn date_amount_match(
    a_amount: Decimal,
    a_dates: &[NaiveDate],
    b_amount: Decimal,
    b_dates: &[NaiveDate],
    tolerance_days: u32,
) -> Option<u32> {
    if a_amount != b_amount {
        return None;
    }
    a_dates
        .iter()
        .flat_map(|a| b_dates.iter().map(move |b| days_apart(*a, *b)))
        .min()
        .filter(|days| *days <= tolerance_days)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(s: &str) -> NaiveDate {
        s.parse().unwrap()
    }

    #[test]
    fn test_date_amount_match_takes_the_closest_dates() {
        let x = Decimal::new(-6000, 2);
        // The entry's date is 3 days from the posting but 4 from the
        // purchase: the closest pair decides.
        assert_eq!(
            date_amount_match(
                x,
                &[d("2026-11-21")],
                x,
                &[d("2026-11-18"), d("2026-11-17")],
                3
            ),
            Some(3)
        );
        // A transacted date on the ledger side counts as much as on the
        // feed side.
        assert_eq!(
            date_amount_match(
                x,
                &[d("2026-12-01"), d("2026-11-17")],
                x,
                &[d("2026-11-17")],
                0
            ),
            Some(0)
        );
        assert_eq!(date_amount_match(x, &[], x, &[d("2026-11-17")], 3), None);
    }
}
