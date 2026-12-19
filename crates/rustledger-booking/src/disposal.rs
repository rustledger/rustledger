//! Reductions without a sale price: a sale, a transfer, or neither (#3358).
//!
//! A reduction with a sale `@`price is a disposal at that price, and `book`
//! records its [`CapitalGain`] directly. The price is optional on a sale in
//! beancount, though, and the gain posting is often left to interpolation:
//!
//! ```beancount
//! 2025-07-01 * "Sell 50 without a price annotation"
//!   Assets:Broker   -50 ACME {}
//!   Assets:Cash    1500.00 USD
//!   Income:Gains
//! ```
//!
//! Such a reduction has no proceeds of its own until interpolation has solved
//! the transaction, so `book` keeps its lots as [`UnpricedLot`]s and the
//! booking pipeline hands them, with the interpolated transaction, to
//! [`classify`]:
//!
//! - **Transfer** (not a disposal, records nothing): the same commodity comes
//!   back in at cost on the other side somewhere in the transaction (another
//!   account: a transfer between brokers; the same one: a re-lot), and the
//!   transaction books no gain.
//! - **Sale**: the units are not re-acquired. Its realized gain is what the
//!   transaction's one Income account (classified by the ledger's own
//!   [`AccountTypes`], its weight by the canonical
//!   [`crate::posting_weight`]) records, negated; its proceeds are that gain
//!   plus the cost basis (the mirror for covering a short), shared among the
//!   lots by units, as a per-unit `@` price would share them. With two or
//!   more Income accounts booking an amount (a gain beside a dividend), which
//!   of them is the gain is a guess, so the sale is unclassified (#3461).
//! - **Unclassified**: anything else that cannot be attributed without a
//!   guess. It is returned as an [`UnclassifiedDisposal`] so a report can say
//!   how many sales it left out, and its total can never silently differ from
//!   the gain accounts.
//!
//! Why the gain account and not the cash leg: the two agree on a transaction
//! that balances (cash = basis + gain), but only the gain posting separates a
//! fee booked to an expense from the proceeds, as a priced sale's `@` does.

use crate::book::CapitalGain;
use rust_decimal::Decimal;
use rustledger_core::{Account, AccountTypeKind, AccountTypes, Amount, Currency, Transaction};

/// One lot reduced without a sale price, as `book` matched it.
#[derive(Debug, Clone)]
pub struct UnpricedLot {
    /// The account the lot left.
    pub account: Account,
    /// The lot's commodity.
    pub currency: Currency,
    /// Units of the lot reduced (always positive).
    pub units: Decimal,
    /// The lot's cost value (units × per-unit cost, or the exact basis core
    /// keeps), in the cost currency.
    pub lot_value: Amount,
    /// The lot's acquisition date, when it carries one.
    pub acquired_date: Option<rustledger_core::NaiveDate>,
    /// The lot had negative units: this reduction covers a short.
    pub short_sale: bool,
}

/// A reduction at cost without a sale price that is not a transfer, but whose
/// realized gain could not be attributed to it, so no [`CapitalGain`] was
/// recorded (#3358).
///
/// Why not: the transaction has no Income posting to take the gain from
/// (including a ledger whose Income root is renamed but not passed to
/// [`crate::BookingEngine::with_account_types`]), amounts on more than one
/// Income account (which one is the gain is a guess, #3461), an Income
/// posting in another currency than the cost basis, lots of several
/// commodities or cost currencies sharing one gain, a priced sale beside it,
/// or units re-acquired at cost in a transaction that also books a gain. A
/// report counts these so its total cannot silently differ from the gain
/// accounts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnclassifiedDisposal {
    /// The account the lot left.
    pub account: Account,
    /// The lot's commodity.
    pub currency: Currency,
    /// Units of the lot reduced (always positive).
    pub units: Decimal,
    /// The date of the transaction.
    pub sale_date: rustledger_core::NaiveDate,
}

/// What [`classify`] made of a transaction's [`UnpricedLot`]s.
#[derive(Debug, Default)]
pub struct Classified {
    /// The lots that are sales, one gain per lot.
    pub gains: Vec<CapitalGain>,
    /// The lots that are neither a transfer nor an attributable sale.
    pub unclassified: Vec<UnclassifiedDisposal>,
}

/// Classify the lots `book` reduced without a sale price in `txn`, which must
/// be the booked and interpolated transaction. `priced_gains` says whether
/// the same transaction also has a reduction with a sale price (its gain
/// shares the Income postings, which this does not split).
pub fn classify(
    txn: &Transaction,
    lots: Vec<UnpricedLot>,
    priced_gains: bool,
    account_types: &AccountTypes,
) -> Classified {
    let mut out = Classified::default();
    if lots.is_empty() {
        return out;
    }
    let income = IncomeWeights::of(txn, account_types);
    // A lot is re-acquired when a cost-bearing posting brings its commodity
    // back on the other side: positive units for a long lot, negative for the
    // cover of a short. The reduction's own postings are on the lot's side, so
    // they never count.
    let reacquired = |lot: &UnpricedLot| {
        txn.postings.iter().any(|p| {
            p.cost.is_some()
                && p.amount().is_some_and(|a| {
                    a.currency == lot.currency
                        && !a.number.is_zero()
                        && a.number.is_sign_negative() == lot.short_sale
                })
        })
    };
    let (transfers, sold): (Vec<_>, Vec<_>) = lots.into_iter().partition(|lot| reacquired(lot));
    let unclassified = |lots: Vec<UnpricedLot>| {
        lots.into_iter()
            .map(|lot| UnclassifiedDisposal {
                account: lot.account,
                currency: lot.currency,
                units: lot.units,
                sale_date: txn.date,
            })
            .collect::<Vec<_>>()
    };
    if sold.is_empty() {
        // Every lot came back at cost: a transfer, which realizes nothing.
        // Unless the transaction books a gain anyway, which no transfer can
        // explain: count those rather than let the gain go unreported.
        if !income.is_zero() {
            out.unclassified = unclassified(transfers);
        }
        return out;
    }
    match sale_gains(txn, &sold, priced_gains, &income) {
        Some(gains) => out.gains = gains,
        None => out.unclassified = unclassified(sold),
    }
    out
}

/// The Income postings' weights, by currency: what the transaction books as
/// realized gain (negated, as income is credit-normal).
struct IncomeWeights {
    /// Weight per currency, summed.
    by_currency: Vec<Amount>,
    /// Whether the transaction has an Income posting at all.
    any: bool,
    /// Whether a weight was unknown or left `Decimal`'s range.
    unknown: bool,
    /// Whether more than one Income account books a non-zero amount, so the
    /// gain could be any of them (#3461).
    ambiguous: bool,
}

impl IncomeWeights {
    fn of(txn: &Transaction, account_types: &AccountTypes) -> Self {
        let mut out = Self {
            by_currency: Vec::new(),
            any: false,
            unknown: false,
            ambiguous: false,
        };
        // The first Income account with a non-zero weight: a second one makes
        // the gain ambiguous (a dividend received in the sale's transaction is
        // not part of its gain). Several postings to the same account are one
        // gain, and a zero weight cannot change it.
        let mut gain_account: Option<&Account> = None;
        for posting in &txn.postings {
            if account_types.kind(posting.account.as_str()) != Some(AccountTypeKind::Income) {
                continue;
            }
            out.any = true;
            let Some(weight) = crate::posting_weight(posting) else {
                out.unknown = true;
                continue;
            };
            if !weight.number.is_zero() {
                match gain_account {
                    None => gain_account = Some(&posting.account),
                    Some(account) if *account != posting.account => out.ambiguous = true,
                    Some(_) => {}
                }
            }
            match out
                .by_currency
                .iter_mut()
                .find(|a| a.currency == weight.currency)
            {
                Some(sum) => match sum.number.checked_add(weight.number) {
                    Some(n) => sum.number = n,
                    None => out.unknown = true,
                },
                None => out.by_currency.push(weight),
            }
        }
        out
    }

    /// No Income weight other than zero (a transfer books no gain).
    fn is_zero(&self) -> bool {
        !self.unknown && self.by_currency.iter().all(|a| a.number.is_zero())
    }

    /// The realized gain in `currency`, when every Income weight is in it (or
    /// zero), there is at least one Income posting, and no more than one
    /// Income account books an amount.
    fn gain_in(&self, currency: &Currency) -> Option<Decimal> {
        if !self.any || self.unknown || self.ambiguous {
            return None;
        }
        let mut gain = Decimal::ZERO;
        for sum in &self.by_currency {
            if sum.currency == *currency {
                gain = -sum.number;
            } else if !sum.number.is_zero() {
                return None;
            }
        }
        Some(gain)
    }
}

/// One [`CapitalGain`] per sold lot, or `None` when the gain cannot be
/// attributed (see [`UnclassifiedDisposal`]).
fn sale_gains(
    txn: &Transaction,
    sold: &[UnpricedLot],
    priced_gains: bool,
    income: &IncomeWeights,
) -> Option<Vec<CapitalGain>> {
    let first = sold.first()?;
    let cost_currency = &first.lot_value.currency;
    if priced_gains
        || sold.iter().any(|lot| {
            lot.currency != first.currency
                || lot.lot_value.currency != *cost_currency
                || lot.short_sale != first.short_sale
        })
    {
        return None;
    }
    let gain = income.gain_in(cost_currency)?;
    let mut basis = Decimal::ZERO;
    let mut total_units = Decimal::ZERO;
    for lot in sold {
        basis = basis.checked_add(lot.lot_value.number)?;
        total_units = total_units.checked_add(lot.units)?;
    }
    // What the sale traded at in total: the proceeds of a long sale (basis
    // plus gain), the cost to cover a short (its proceeds, the lot value,
    // less the gain).
    let traded = if first.short_sale {
        basis.checked_sub(gain)?
    } else {
        basis.checked_add(gain)?
    };
    // Shared among the lots by units, as a per-unit `@` price would share it,
    // the last lot taking the remainder so the lots sum to the total exactly.
    let mut gains = Vec::with_capacity(sold.len());
    let mut allotted = Decimal::ZERO;
    for (i, lot) in sold.iter().enumerate() {
        let share = if i + 1 == sold.len() {
            traded.checked_sub(allotted)?
        } else {
            crate::prorate(traded, lot.units, total_units)?
        };
        allotted = allotted.checked_add(share)?;
        let lot_value = lot.lot_value.clone();
        let share = Amount::new(share, cost_currency.clone());
        let (proceeds, cost_basis) = if lot.short_sale {
            (lot_value, share)
        } else {
            (share, lot_value)
        };
        gains.push(CapitalGain {
            account: lot.account.clone(),
            currency: lot.currency.clone(),
            units: lot.units,
            cost_basis,
            proceeds,
            sale_date: txn.date,
            acquired_date: lot.acquired_date,
            short_sale: lot.short_sale,
        });
    }
    Some(gains)
}
