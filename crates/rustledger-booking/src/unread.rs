//! The accounts whose running inventory booking never reads.
//!
//! [`crate::BookingEngine`] keeps an [`rustledger_core::Inventory`] per
//! account, and adds every posting it applies to its account's
//! ([`rustledger_core::Inventory::add_with_total`]). On a ledger that holds
//! nothing at cost that is most of booking's work, and most of it is never
//! read: the engine reads an account's inventory only to book a posting ON
//! that account that
//!
//! - carries a cost spec: lot matching, the reduction-or-augmentation
//!   question, `{*}` and AVERAGE pools, and the currency of a `{}` written
//!   without one (`resolve_elided_currencies`'s third step);
//! - writes a units number without its currency (`Assets:A  10`), which takes
//!   the account's one held currency (`resolve_elided_currencies`'s units
//!   step);
//! - could overflow a running total (`BookingEngine::overflow_is_possible`
//!   and the `add` it guards), which is ruled out ledger-wide below.
//!
//! The engine is the loader's own (`run_booking`), dropped when booking ends:
//! nothing after booking (regular plugins, validation, pads) can reach it, so
//! those readers are not this module's concern. Each of them keeps its own
//! inventories (the validator's replay already skips the accounts it does not
//! read, `TrackedAccounts` in `rustledger-validate`).
//!
//! So an account none of whose postings is of the first two kinds needs no
//! inventory, provided no `add` on it could ever fail. That holds when the
//! integer mantissas of every units number written on such postings sum below
//! `MAGNITUDE_SAFE_BELOW` (`1e27`), the bound
//! `BookingEngine::overflow_is_possible` already reasons by: every running
//! total of such an account is a sum of those numbers, so it stays below
//! `1e27`, where `add` cannot fail. A posting whose units booking solves
//! (elided, or a currency with no number) has no magnitude to sum yet, so its
//! account keeps its inventory.
//!
//! Debug builds check both halves on every booking: a read of an account this
//! says is never read panics (`BookingEngine::held`), and every skipped
//! posting is still added to a shadow inventory that must accept it.
//!
//! This is a deliberate second statement of when booking reads an inventory,
//! beside the readers themselves; `BookingEngine::held` names this module
//! back. A new read in booking goes through `held`, and if it reads the
//! account of a posting this module treats as skippable, [`UnreadInventories::of`]
//! must keep that account too: the debug assertion in `held` is what fails
//! first, on every debug test and fuzz run that reaches the new read.

use rustc_hash::FxHashSet;
use rustledger_core::{Account, Directive, IncompleteAmount};

/// The accounts whose inventory [`crate::BookingEngine`] may read.
///
/// Every other account's is never read while booking the stream it was
/// computed from, so the engine need not keep it
/// ([`crate::BookingEngine::with_unread_inventories`]).
///
/// The `unread` module docs list the readers and the overflow bound.
#[derive(Debug, Clone, Default)]
pub struct UnreadInventories {
    /// Accounts with a posting at cost, a units number with no currency, or
    /// units booking solves.
    read: FxHashSet<Account>,
}

impl UnreadInventories {
    /// Scan `directives`, the exact stream about to be booked, in any order.
    ///
    /// `None` when skipping is not provably sound for this stream: the
    /// skippable postings' magnitudes could reach a running total `add`
    /// refuses. Then every account keeps its inventory, as without this.
    #[must_use]
    pub fn of<'a>(directives: impl IntoIterator<Item = &'a Directive>) -> Option<Self> {
        let mut read: FxHashSet<Account> = FxHashSet::default();
        // Over every written, cost-less posting, read accounts included: an
        // over-estimate of what the skipped accounts receive, which is the
        // safe direction.
        let mut magnitude: u128 = 0;
        for directive in directives {
            let Directive::Transaction(txn) = directive else {
                continue;
            };
            for posting in &txn.postings {
                match &posting.units {
                    Some(IncompleteAmount::Complete(units)) if posting.cost.is_none() => {
                        magnitude =
                            magnitude.saturating_add(crate::book::magnitude_bound(units.number));
                    }
                    _ => {
                        if !read.contains(&posting.account) {
                            read.insert(posting.account.clone());
                        }
                    }
                }
            }
        }
        (magnitude < crate::book::MAGNITUDE_SAFE_BELOW).then_some(Self { read })
    }

    /// Whether booking never reads `account`'s inventory.
    #[must_use]
    #[inline]
    pub fn skips(&self, account: &Account) -> bool {
        !self.read.contains(account)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;
    use rustledger_core::{Amount, CostSpec, Decimal, Posting, Span, Spanned, Transaction};

    fn txn(postings: Vec<Posting>) -> Directive {
        let date = rustledger_core::naive_date(2024, 1, 2).expect("valid date");
        Directive::Transaction(
            postings
                .into_iter()
                .enumerate()
                .fold(Transaction::new(date, "t"), |t, (i, p)| {
                    t.with_posting(Spanned::new(p, Span::new(i, i + 1)))
                }),
        )
    }

    fn account(name: &str) -> Account {
        name.into()
    }

    #[test]
    fn test_unread_inventories_skips_written_costless_accounts() {
        let ledger = [txn(vec![
            Posting::new("Assets:A", Amount::new(dec!(1.00), "USD")),
            Posting::new("Assets:B", Amount::new(dec!(-1.00), "USD")),
        ])];
        let unread = UnreadInventories::of(&ledger).expect("bounded");
        assert!(unread.skips(&account("Assets:A")));
        assert!(unread.skips(&account("Assets:B")));
    }

    #[test]
    fn test_unread_inventories_keeps_an_account_with_a_cost_spec() {
        // The cost-less posting to the same account is kept too: lot matching
        // and AVERAGE pools read the account's cost-less positions.
        let ledger = [
            txn(vec![
                Posting::new("Assets:Stock", Amount::new(dec!(-1), "HOOL")),
                Posting::new("Assets:Cash", Amount::new(dec!(1), "HOOL")),
            ]),
            txn(vec![
                Posting::new("Assets:Stock", Amount::new(dec!(1), "HOOL"))
                    .with_cost(CostSpec::default()),
                Posting::auto("Assets:Cash"),
            ]),
        ];
        let unread = UnreadInventories::of(&ledger).expect("bounded");
        assert!(!unread.skips(&account("Assets:Stock")));
        // Its units are solved by interpolation: no magnitude to bound.
        assert!(!unread.skips(&account("Assets:Cash")));
    }

    #[test]
    fn test_unread_inventories_keeps_a_units_number_without_currency() {
        let ledger = [txn(vec![
            Posting::with_incomplete("Assets:A", IncompleteAmount::NumberOnly(dec!(5))),
            Posting::new("Assets:B", Amount::new(dec!(-5), "USD")),
        ])];
        let unread = UnreadInventories::of(&ledger).expect("bounded");
        assert!(!unread.skips(&account("Assets:A")));
        assert!(unread.skips(&account("Assets:B")));
    }

    #[test]
    fn test_unread_inventories_keeps_a_currency_without_number() {
        let ledger = [txn(vec![
            Posting::with_incomplete("Assets:A", IncompleteAmount::CurrencyOnly("USD".into())),
            Posting::new("Assets:B", Amount::new(dec!(-5), "USD")),
        ])];
        let unread = UnreadInventories::of(&ledger).expect("bounded");
        assert!(!unread.skips(&account("Assets:A")));
    }

    #[test]
    fn test_unread_inventories_refuses_magnitudes_add_could_overflow_on() {
        // Two numbers whose mantissas sum past the bound: an `add` on either
        // account could then fail, which only a kept inventory can say.
        let big = Decimal::from_i128_with_scale(6 * 10_i128.pow(26), 0);
        let ledger = [txn(vec![
            Posting::new("Assets:A", Amount::new(big, "USD")),
            Posting::new("Assets:B", Amount::new(big, "USD")),
        ])];
        assert!(UnreadInventories::of(&ledger).is_none());
        // Just below it, skipping holds.
        let small = Decimal::from_i128_with_scale(4 * 10_i128.pow(26), 0);
        let ledger = [txn(vec![
            Posting::new("Assets:A", Amount::new(small, "USD")),
            Posting::new("Assets:B", Amount::new(small, "USD")),
        ])];
        assert!(UnreadInventories::of(&ledger).is_some());
    }

    #[test]
    fn test_unread_inventories_refuses_magnitudes_summing_exactly_to_the_bound() {
        // The bound is exclusive: `add` is proven safe only for running
        // totals strictly below `MAGNITUDE_SAFE_BELOW`, so a ledger whose
        // mantissas sum to exactly that refuses to skip.
        let half = Decimal::from_i128_with_scale(5 * 10_i128.pow(26), 0);
        let ledger = [txn(vec![
            Posting::new("Assets:A", Amount::new(half, "USD")),
            Posting::new("Assets:B", Amount::new(-half, "USD")),
        ])];
        assert_eq!(
            2 * crate::book::magnitude_bound(half),
            crate::book::MAGNITUDE_SAFE_BELOW
        );
        assert!(UnreadInventories::of(&ledger).is_none());
        // One unit less in the mantissa sum, and skipping holds.
        let under = Decimal::from_i128_with_scale(5 * 10_i128.pow(26) - 1, 0);
        let ledger = [txn(vec![
            Posting::new("Assets:A", Amount::new(half, "USD")),
            Posting::new("Assets:B", Amount::new(-under, "USD")),
        ])];
        assert!(UnreadInventories::of(&ledger).is_some());
    }

    #[test]
    fn test_unread_inventories_ignores_balance_pad_and_close() {
        // These are read by the validator's own inventories, never by
        // booking's engine, so they keep nothing here.
        let date = rustledger_core::naive_date(2024, 1, 3).expect("valid date");
        let ledger = [
            txn(vec![
                Posting::new("Assets:A", Amount::new(dec!(1), "USD")),
                Posting::new("Equity:B", Amount::new(dec!(-1), "USD")),
            ]),
            Directive::Balance(rustledger_core::Balance::new(
                date,
                "Assets:A",
                Amount::new(dec!(1), "USD"),
            )),
            Directive::Pad(rustledger_core::Pad::new(date, "Assets:A", "Equity:B")),
            Directive::Close(rustledger_core::Close::new(date, "Assets:A")),
        ];
        let unread = UnreadInventories::of(&ledger).expect("bounded");
        assert!(unread.skips(&account("Assets:A")));
        assert!(unread.skips(&account("Equity:B")));
    }
}
