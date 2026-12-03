//! `FROM ... OPEN ON`: summarize the ledger before a date, as beanquery does.
//!
//! beanquery applies `OPEN ON` with beancount's `summarize.open`: every
//! transaction before the date is replaced by one opening-balance transaction
//! per account, dated the day before, so the period's rows start from the
//! balances the ledger held and the running `balance` carries them in (#2401).
//! rledger used to drop the earlier transactions and start every balance at
//! zero.
//!
//! `summarize.open` does three things, all reproduced here:
//!
//! 1. **Conversions.** When the balances before the date do not sum to zero at
//!    cost (a price conversion `@` moves value between currencies), a
//!    conversion entry books the residual to `account_previous_conversions`.
//! 2. **Clear.** Income and expense balances are transferred, at cost, to
//!    `account_previous_earnings`, so the period's income statement starts
//!    from zero.
//! 3. **Summarize.** Each account left with a balance gets one transaction,
//!    flagged `S` and narrated `Opening balance for '<account>'
//!    (Summarization)`: a posting per position, at its cost, balanced by the
//!    position's cost against `account_previous_balances`.
//!
//! The conversion and transfer entries are themselves dated before the open
//! date, so beancount summarizes them away too. Only the summaries survive,
//! and they are all this module emits.
//!
//! The rest of the family, applied after `OPEN ON` in beanquery's order
//! (#2406):
//!
//! - **`CLOSE [ON <date>]`** is beancount's `summarize.close`: truncate at the
//!   date (the window already does), then book a conversions entry, flagged
//!   `C`, that brings the period's total at cost to zero against
//!   `account_current_conversions`. A bare `CLOSE` truncates nothing.
//! - **`CLEAR`** is beancount's `summarize.clear` with no date: transfer every
//!   income-statement balance to `account_current_earnings`, flagged `T`,
//!   dated the last entry's date.
//!
//! Two deliberate differences:
//!
//! - beancount totals each account with plain inventory addition, and
//!   rledger realizes it through the booking engine, as `BALANCES` and
//!   `report balances` do. The two agree for every method beancount has. For
//!   AVERAGE, which beancount lacks, plain addition leaves a reduction booked
//!   at the pooled cost as a dangling lot (#1985), and the engine gives the
//!   holding the account actually has.
//! - The conversion residual (`OPEN ON`, `CLOSE`) and the earnings `OPEN ON`
//!   moves are summed exactly from the postings, where beancount sums in its
//!   28-digit context and rounds every account it transfers (see
//!   `exact_cost_totals`).

use std::collections::BTreeMap;
use std::sync::Arc;

use rustledger_core::{
    Amount, CostNumber, CostSpec, Currency, Decimal, Directive, Inventory, NaiveDate, Position,
    Posting, Transaction, checked_add_exact_python_scale, checked_exact_sum_python_scale,
    python_inventory_str,
};

use rustc_hash::{FxHashMap, FxHashSet};

use super::Executor;
use super::types::EntryRef;
use crate::error::QueryError;

/// The equity accounts `FROM ... OPEN ON` summarizes into: beancount's
/// `account_previous_balances`, `account_previous_earnings` and
/// `account_previous_conversions` options.
///
/// [`Default`] is beancount's defaults. A host with a loaded ledger should
/// pass the ledger's own names through [`SummaryAccounts::from_options`] and
/// [`Executor::set_summary_accounts`], or a ledger that renames them gets
/// summaries booked to accounts it does not have.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SummaryAccounts {
    /// Contra account of every opening balance (`account_previous_balances`).
    pub previous_balances: String,
    /// Where income and expenses before the period go
    /// (`account_previous_earnings`).
    pub previous_earnings: String,
    /// Where a conversion residual before the period goes
    /// (`account_previous_conversions`).
    pub previous_conversions: String,
    /// Where `CLEAR` moves the period's income and expenses
    /// (`account_current_earnings`).
    pub current_earnings: String,
    /// Where `CLOSE` books the period's conversion residual
    /// (`account_current_conversions`).
    pub current_conversions: String,
    /// The currency a conversions entry prices its postings in
    /// (`conversion_currency`, `NOTHING` by default).
    pub conversion_currency: String,
}

impl Default for SummaryAccounts {
    fn default() -> Self {
        Self::from_options(&rustledger_loader::Options::default())
    }
}

impl SummaryAccounts {
    /// The summary accounts a loaded ledger's options name.
    #[must_use]
    pub fn from_options(options: &rustledger_loader::Options) -> Self {
        Self {
            previous_balances: options.previous_balances_account(),
            previous_earnings: options.previous_earnings_account(),
            previous_conversions: options.previous_conversions_account(),
            current_earnings: options.current_earnings_account(),
            current_conversions: options.current_conversions_account(),
            conversion_currency: options.conversion_currency_or_default(),
        }
    }
}

/// A position's cost amount: units times per-unit cost, or the units
/// themselves when the position is held without cost. beancount's
/// `convert.get_cost`.
fn cost_amount(position: &Position) -> Result<Amount, QueryError> {
    let Some(cost) = position.cost.as_ref() else {
        return Ok(position.units.clone());
    };
    let number = position
        .units
        .number
        .checked_mul(cost.number)
        .ok_or_else(|| {
            QueryError::Evaluation(format!(
                "OPEN ON: the cost of {} overflows",
                position.units.currency
            ))
        })?;
    Ok(Amount::new(number, cost.currency.clone()))
}

/// Add `amount` to a cost-less inventory, as a position held without cost.
fn add_amount(inventory: &mut Inventory, amount: Amount) -> Result<(), QueryError> {
    inventory
        .add(Position::simple(amount))
        .map_err(|e| QueryError::Evaluation(format!("OPEN ON: {e}")))
}

/// A visitor over a set of postings, each with its transaction's date. Called
/// once for the totals, and once more only when a total has to escalate.
type EachPosting<'f> = dyn Fn(&mut dyn FnMut(&Posting, NaiveDate) -> Result<(), QueryError>) -> Result<(), QueryError>
    + 'f;

/// A posting's amount at cost, as [`cost_amount`] values its position;
/// `None` for a posting with no amount.
fn posting_cost(posting: &Posting, date: NaiveDate) -> Result<Option<Amount>, QueryError> {
    posting
        .amount()
        .map(|units| {
            cost_amount(&Position::from_posting(
                units,
                posting.cost.as_deref(),
                date,
            ))
        })
        .transpose()
}

/// Each currency's total at cost over the postings `each` visits, summed
/// EXACTLY and rounded once, with
/// [`add_python_scale`](rustledger_core::add_python_scale)'s scale rule.
///
/// The conversion residual and the earnings that `OPEN ON` and `CLOSE` book
/// are differences of large balances, and the dust that is left is the whole
/// answer. Summing per-account balances in a `Decimal` rounds each balance
/// that needs more digits than the mantissa holds (three-way
/// `split_expenses` shares make `312.966…663`, 30 digits), and then rounds
/// the running total again: the issue #3216 ledger came to exactly zero, so
/// `OPEN ON 2016-01-01` returned no rows, where the postings before it leave
/// `-1.1E-26 USD` unbalanced.
///
/// Stricter than Python, deliberately (the #1240 exact-residual tier, and
/// what `rustledger_ops::clamp`'s `pnl_totals` does for `report --from`):
/// beancount's `summarize.open` and `close` add in its 28-digit context, and
/// `transfer_balances` rounds each account's balance before moving it, so
/// bean-query 3.2.3 books `+7E-26` conversions and `+1E-25` earnings on that
/// ledger, and on `duxbury2015.beancount` leaves `-3E-28 USD` on three
/// expense accounts it was meant to clear. Here the exact totals move, and no
/// income or expense account is left with a balance.
///
/// Cheap path first: a left fold that stays exact gives the same value in any
/// order. Only a currency whose fold had to round, or overflowed, is summed
/// again through the canonical [`checked_exact_sum_python_scale`] (#2404).
///
/// # Errors
///
/// A cost out of range, or an exact total no `Decimal` can hold.
fn exact_cost_totals(each: &EachPosting<'_>) -> Result<BTreeMap<Currency, Decimal>, QueryError> {
    // `None`: that currency's fold had to round, or overflowed.
    let mut folded: BTreeMap<Currency, Option<Decimal>> = BTreeMap::new();
    each(&mut |posting, date| {
        if let Some(cost) = posting_cost(posting, date)? {
            let slot = folded.entry(cost.currency).or_insert(Some(Decimal::ZERO));
            *slot = slot.and_then(|sum| checked_add_exact_python_scale(sum, cost.number));
        }
        Ok(())
    })?;
    let mut escalated: BTreeMap<Currency, Vec<Decimal>> = folded
        .iter()
        .filter(|(_, fast)| fast.is_none())
        .map(|(currency, _)| (currency.clone(), Vec::new()))
        .collect();
    if !escalated.is_empty() {
        each(&mut |posting, date| {
            if let Some(cost) = posting_cost(posting, date)?
                && let Some(terms) = escalated.get_mut(&cost.currency)
            {
                terms.push(cost.number);
            }
            Ok(())
        })?;
    }
    folded
        .into_iter()
        .map(|(currency, fast)| {
            let total = match fast {
                Some(total) => Some(total),
                None => escalated
                    .remove(&currency)
                    .and_then(checked_exact_sum_python_scale),
            };
            total
                .map(|total| (currency.clone(), total))
                .ok_or_else(|| QueryError::Evaluation(format!("the total of {currency} overflows")))
        })
        .collect()
}

/// The non-zero `totals`, in the order `order` first names their currencies
/// (the order the summaries list them in, as beancount does), then any other
/// in currency order.
fn ordered_amounts<'c>(
    order: impl IntoIterator<Item = &'c Currency>,
    mut totals: BTreeMap<Currency, Decimal>,
) -> Vec<Amount> {
    let mut amounts = Vec::new();
    for currency in order {
        if let Some(number) = totals.remove(currency) {
            amounts.push(Amount::new(number, currency.clone()));
        }
    }
    amounts.extend(
        totals
            .into_iter()
            .map(|(currency, number)| Amount::new(number, currency)),
    );
    amounts.retain(|amount| !amount.number.is_zero());
    amounts
}

/// A running balance with Python beancount's `Inventory` ordering: positions
/// keyed by `(currency, cost)` in the order they first appear, a key DROPPED
/// when its units reach zero and appended again if it comes back.
///
/// beancount's conversions entry lists its postings, and names its balance,
/// in exactly this order, so bean-query's `C` rows come out in it (on the
/// #2406 conversions ledger, the USD posting before the EUR one, although EUR
/// appeared first: its balance crossed zero on the way).
#[derive(Default)]
struct OrderedBalance {
    positions: Vec<Position>,
}

impl OrderedBalance {
    fn add(&mut self, position: &Position) -> Result<(), QueryError> {
        let slot = self.positions.iter().position(|held| {
            held.units.currency == position.units.currency && held.cost == position.cost
        });
        match slot {
            Some(i) => {
                let held = &mut self.positions[i];
                held.units.number = rustledger_core::checked_add_python_scale(
                    held.units.number,
                    position.units.number,
                )
                .ok_or_else(|| {
                    QueryError::Evaluation(format!(
                        "CLOSE: the balance of {} overflows",
                        position.units.currency
                    ))
                })?;
                if held.units.number.is_zero() {
                    self.positions.remove(i);
                }
            }
            None if position.units.number.is_zero() => {}
            None => self.positions.push(position.clone()),
        }
        Ok(())
    }

    /// Python's `str(Inventory)` of this balance; see [`python_inventory_str`].
    fn render(&self) -> String {
        python_inventory_str(&self.positions)
    }
}

/// The cost spec of a held position: its per-unit cost, date and label, so a
/// summary posting names the same lot the account holds.
fn position_cost_spec(position: &Position) -> Option<CostSpec> {
    position.cost.as_ref().map(|cost| CostSpec {
        number: Some(CostNumber::PerUnit { value: cost.number }),
        currency: Some(cost.currency.clone()),
        date: cost.date,
        label: cost.label.clone(),
        merge: false,
    })
}

impl Executor<'_> {
    /// The opening-balance transactions `FROM ... OPEN ON open` starts from:
    /// one per account holding a balance before `open`, in account order,
    /// dated the day before. See the module docs for what is summarized.
    ///
    /// # Errors
    ///
    /// When a transaction before `open` cannot be realized, or a balance's
    /// cost leaves the `Decimal` range.
    pub(super) fn open_summaries(
        &self,
        open: NaiveDate,
    ) -> Result<Vec<Arc<Transaction>>, QueryError> {
        // Realize everything before the date, through the same engine and
        // default booking method as the rest of the scan.
        let mut engine = rustledger_booking::BookingEngine::for_ledger(
            self.booking_method,
            self.resolved_directives(),
        );
        // The whole ledger up to the date, from its start: the booked
        // stream itself, so as booking decided it (#2390).
        for directive in self.resolved_directives() {
            if let Directive::Transaction(txn) = directive
                && txn.date < open
            {
                engine
                    .replay_transaction_as_booked(txn)
                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
            }
        }
        let mut balances: BTreeMap<String, Inventory> = engine
            .inventories()
            .map(|(account, inventory)| (account.to_string(), inventory.clone()))
            .collect();

        // Every posting before the date, for the exact totals below.
        let before_open: &EachPosting<'_> = &|visit| {
            for directive in self.resolved_directives() {
                if let Directive::Transaction(txn) = directive
                    && txn.date < open
                {
                    for posting in &txn.postings {
                        visit(posting, txn.date)?;
                    }
                }
            }
            Ok(())
        };

        // 1. Conversions: the balances' total at cost, booked negated to the
        //    conversions account when it is not zero. The total is the exact
        //    one (see `exact_cost_totals`); the balances only give the order.
        let mut at_cost = Inventory::new();
        for inventory in balances.values() {
            for position in inventory.positions() {
                add_amount(&mut at_cost, cost_amount(position)?)?;
            }
        }
        let order: Vec<Currency> = at_cost
            .positions()
            .map(|p| p.units.currency.clone())
            .collect();
        let residual = ordered_amounts(&order, exact_cost_totals(before_open)?);
        if !residual.is_empty() {
            let conversions = balances
                .entry(self.summary_accounts.previous_conversions.clone())
                .or_default();
            for amount in residual {
                add_amount(conversions, Amount::new(-amount.number, amount.currency))?;
            }
        }

        // 2. Clear: income and expenses move to earnings, at cost, their
        //    exact total (as for the conversions).
        let income_statement: Vec<String> = balances
            .keys()
            .filter(|account| self.account_types.is_income_statement(account))
            .cloned()
            .collect();
        let mut order = Vec::new();
        for account in income_statement {
            if let Some(inventory) = balances.remove(&account) {
                for position in inventory.positions() {
                    order.push(cost_amount(position)?.currency);
                }
            }
        }
        let pnl = exact_cost_totals(&|visit| {
            before_open(&mut |posting, date| {
                if self.account_types.is_income_statement(&posting.account) {
                    visit(posting, date)
                } else {
                    Ok(())
                }
            })
        })?;
        let earnings = ordered_amounts(&order, pnl);
        if !earnings.is_empty() {
            let target = balances
                .entry(self.summary_accounts.previous_earnings.clone())
                .or_default();
            for amount in earnings {
                add_amount(target, amount)?;
            }
        }

        // 3. Summarize: one transaction per account with a balance.
        let date = open
            .yesterday()
            .map_err(|e| QueryError::Evaluation(format!("OPEN ON {open}: {e}")))?;
        let mut summaries = Vec::new();
        for (account, inventory) in &balances {
            let mut txn = Transaction::new(
                date,
                format!("Opening balance for '{account}' (Summarization)"),
            )
            .with_flag('S');
            for position in inventory.positions() {
                if position.units.number.is_zero() {
                    continue;
                }
                let mut held = Posting::new(account.as_str(), position.units.clone());
                if let Some(spec) = position_cost_spec(position) {
                    held = held.with_cost(spec);
                }
                let cost = cost_amount(position)?;
                txn = txn
                    .with_synthesized_posting(held)
                    .with_synthesized_posting(Posting::new(
                        self.summary_accounts.previous_balances.as_str(),
                        Amount::new(-cost.number, cost.currency),
                    ));
            }
            if !txn.postings.is_empty() {
                summaries.push(Arc::new(txn));
            }
        }
        Ok(summaries)
    }
}

impl<'a> Executor<'a> {
    /// What `FROM ... OPEN ON open` keeps from before the date, in entry
    /// order: the `open` directives still active at it, the last `price` of
    /// each currency pair before it, and the [`Self::open_summaries`]
    /// (beancount's `summarize.summarize`). Also the income-statement
    /// accounts the summary cleared: their `balance` directives on or after
    /// the date are dropped, as beancount's `transfer_balances` drops them.
    ///
    /// # Errors
    ///
    /// As [`Self::open_summaries`].
    pub(super) fn open_head(
        &self,
        open: NaiveDate,
    ) -> Result<(Vec<(Option<usize>, EntryRef<'a>)>, FxHashSet<String>), QueryError> {
        // `get_open_entries`: the earliest `open` of each account, unless a
        // `close` before the date closed it.
        let mut opens: FxHashMap<&str, (usize, &'a Directive)> = FxHashMap::default();
        // `get_last_price_entries`: the last price of each (base, quote).
        let mut prices: FxHashMap<(&str, &str), (usize, &'a Directive)> = FxHashMap::default();
        let mut cleared = FxHashSet::default();
        for (index, directive) in self.resolved_directives().enumerate() {
            if directive.date() >= open {
                continue;
            }
            match directive {
                Directive::Open(o) => {
                    let earlier = opens
                        .get(o.account.as_str())
                        .is_some_and(|(_, d)| d.date() <= o.date);
                    if !earlier {
                        opens.insert(o.account.as_str(), (index, directive));
                    }
                }
                Directive::Close(c) => {
                    opens.remove(c.account.as_str());
                }
                Directive::Price(p) => {
                    prices.insert(
                        (p.currency.as_str(), p.amount.currency.as_str()),
                        (index, directive),
                    );
                }
                Directive::Transaction(txn) => {
                    for posting in &txn.postings {
                        if self.account_types.is_income_statement(&posting.account) {
                            cleared.insert(posting.account.to_string());
                        }
                    }
                }
                _ => {}
            }
        }
        // beancount's `entry_sortkey`: date, then the type order (`open`
        // first), then the line, where a summary's line is 0.
        let mut head: Vec<((NaiveDate, i8, usize), (Option<usize>, EntryRef<'a>))> = opens
            .into_values()
            .chain(prices.into_values())
            .map(|(index, directive)| {
                let order = if matches!(directive, Directive::Open(_)) {
                    -2
                } else {
                    0
                };
                (
                    (directive.date(), order, index + 1),
                    (Some(index), EntryRef::Ledger(directive)),
                )
            })
            .collect();
        head.extend(
            self.open_summaries(open)?
                .into_iter()
                .map(|txn| ((txn.date, 0, 0), (None, EntryRef::Synthesized(txn)))),
        );
        // Stable, so the summaries keep their account order.
        head.sort_by_key(|(key, _)| *key);
        Ok((head.into_iter().map(|(_, entry)| entry).collect(), cleared))
    }
}

impl Executor<'_> {
    /// `CLOSE`'s conversions entry: dated `date`, the period's balance at
    /// cost negated into `account_current_conversions`, each posting priced
    /// at zero in `conversion_currency` as beancount prices it (the one
    /// place its balance rule is bent; see beancount's `conversions`).
    /// `None` when the balance at cost is already zero. The balance is the
    /// exact sum of the period's postings at cost ([`exact_cost_totals`]).
    ///
    /// # Errors
    ///
    /// A balance or cost that leaves the `Decimal` range.
    pub(super) fn close_conversions(
        &self,
        stream: &[(Option<usize>, EntryRef<'_>)],
        date: NaiveDate,
    ) -> Result<Option<Arc<Transaction>>, QueryError> {
        let in_stream: &EachPosting<'_> = &|visit| {
            for txn in stream.iter().filter_map(|(_, entry)| entry.transaction()) {
                for posting in &txn.postings {
                    visit(posting, txn.date)?;
                }
            }
            Ok(())
        };
        let mut balance = OrderedBalance::default();
        in_stream(&mut |posting, date| {
            if let Some(units) = posting.amount() {
                balance.add(&Position::from_posting(
                    units,
                    posting.cost.as_deref(),
                    date,
                ))?;
            }
            Ok(())
        })?;
        let mut at_cost = OrderedBalance::default();
        for position in &balance.positions {
            at_cost.add(&Position::simple(cost_amount(position)?))?;
        }
        // The balance gives the narration and the order; the amounts booked
        // are the exact totals (see `exact_cost_totals`).
        let residual = ordered_amounts(
            at_cost.positions.iter().map(|p| &p.units.currency),
            exact_cost_totals(in_stream)?,
        );
        if residual.is_empty() {
            return Ok(None);
        }
        let mut txn =
            Transaction::new(date, format!("Conversion for {}", balance.render())).with_flag('C');
        for amount in residual {
            txn = txn.with_synthesized_posting(
                Posting::new(
                    self.summary_accounts.current_conversions.as_str(),
                    Amount::new(-amount.number, amount.currency),
                )
                .with_price(rustledger_core::PriceAnnotation::unit(Amount::new(
                    Decimal::ZERO,
                    self.summary_accounts.conversion_currency.as_str(),
                ))),
            );
        }
        Ok(Some(Arc::new(txn)))
    }

    /// `CLEAR`'s transfers: one transaction per income-statement account
    /// holding a balance over `stream`, in account order, dated `date`, moving
    /// the balance at cost to `account_current_earnings`. Balances are
    /// realized through the booking engine, as `open_summaries` realizes them.
    ///
    /// # Errors
    ///
    /// A transaction the engine cannot realize, or a cost out of range.
    pub(super) fn clear_transfers(
        &self,
        stream: &[(Option<usize>, EntryRef<'_>)],
        date: NaiveDate,
    ) -> Result<Vec<Arc<Transaction>>, QueryError> {
        let mut engine = rustledger_booking::BookingEngine::for_ledger(
            self.booking_method,
            self.resolved_directives(),
        );
        for txn in stream.iter().filter_map(|(_, entry)| entry.transaction()) {
            engine
                .replay_transaction(&txn)
                .map_err(|e| QueryError::Evaluation(e.to_string()))?;
        }
        let balances: BTreeMap<String, Inventory> = engine
            .inventories()
            .filter(|(account, _)| self.account_types.is_income_statement(account))
            .map(|(account, inventory)| (account.to_string(), inventory.clone()))
            .collect();
        let mut transfers = Vec::new();
        for (account, inventory) in &balances {
            let mut txn = Transaction::new(
                date,
                format!("Transfer balance for '{account}' (Transfer balance)"),
            )
            .with_flag('T');
            for position in inventory.positions() {
                if position.units.number.is_zero() {
                    continue;
                }
                let mut moved = Posting::new(
                    account.as_str(),
                    Amount::new(-position.units.number, position.units.currency.clone()),
                );
                if let Some(spec) = position_cost_spec(position) {
                    moved = moved.with_cost(spec);
                }
                let cost = cost_amount(position)?;
                txn = txn
                    .with_synthesized_posting(moved)
                    .with_synthesized_posting(Posting::new(
                        self.summary_accounts.current_earnings.as_str(),
                        cost,
                    ));
            }
            if !txn.postings.is_empty() {
                transfers.push(Arc::new(txn));
            }
        }
        Ok(transfers)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;

    fn amount(n: rustledger_core::Decimal, c: &str) -> Position {
        Position::simple(Amount::new(n, c))
    }

    /// Python drops a key that reaches zero, and never adds one that starts
    /// there: a zero-amount posting leaves no trace in the balance or in the
    /// conversions narration.
    #[test]
    fn a_zero_position_never_enters_the_balance() {
        let mut balance = OrderedBalance::default();
        balance.add(&amount(dec!(0), "USD")).unwrap();
        balance.add(&amount(dec!(5.00), "EUR")).unwrap();
        assert_eq!(balance.render(), "(5.00 EUR)");
        balance.add(&amount(dec!(-5.00), "EUR")).unwrap();
        assert_eq!(balance.render(), "()");
    }

    /// beancount's `Position.sortkey`: the eight ranked currencies first in
    /// their order, then any other by the LENGTH of its code, then units.
    #[test]
    fn the_narration_sorts_as_beancount_sorts_an_inventory() {
        let mut balance = OrderedBalance::default();
        for (n, c) in [
            (dec!(1), "ABCD"),
            (dec!(2), "XYZ"),
            (dec!(3), "EUR"),
            (dec!(4), "CHF"),
            (dec!(5), "USD"),
        ] {
            balance.add(&amount(n, c)).unwrap();
        }
        assert_eq!(balance.render(), "(5 USD, 3 EUR, 4 CHF, 2 XYZ, 1 ABCD)");
    }
}
