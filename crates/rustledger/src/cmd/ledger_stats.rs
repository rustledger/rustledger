//! Ledger statistics: the one computation `rledger report stats` and
//! `rledger doctor stats` both render (#3443).
//!
//! The two commands used to count separately and disagreed on the same ledger:
//! `report stats` called the number of `commodity` directives "Commodities",
//! `doctor stats` called the distinct currencies seen in postings, balances,
//! prices and declarations "Commodities", and `doctor stats` counted the parsed
//! stream before plugins ran while `report stats` counted the processed one.
//! Both now call [`LedgerStats::compute`] on the processed stream, and the two
//! meanings of "commodities" are two fields: [`LedgerStats::commodities_declared`]
//! and [`LedgerStats::currencies_used`]. `ledger_stats_parity_test` pins that
//! the two commands report the same number for every statistic they share.
//!
//! `rledger report commodities` lists the currencies these counts are taken
//! over, from the same [`LedgerCurrencies`] walk (#3547);
//! `report_commodities_test` pins that the list agrees with the counts.

use rustledger_core::{Directive, NaiveDate, visit_currencies};
use serde_json::Value;
use std::collections::BTreeSet;

/// The currencies a ledger's directive stream declares and uses: the one walk
/// behind both `report stats` ([`LedgerStats::commodities_declared`],
/// [`LedgerStats::currencies_used`]) and `report commodities` (their union,
/// [`LedgerCurrencies::all`]), so the list and the counts cannot drift
/// (#3547). Uses come from [`visit_currencies`], the canonical walk.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct LedgerCurrencies<'a> {
    /// Currencies named by a `commodity` directive.
    pub declared: BTreeSet<&'a str>,
    /// Currencies named by any directive other than a `commodity` declaration,
    /// at every position [`visit_currencies`] walks.
    pub used: BTreeSet<&'a str>,
}

impl<'a> LedgerCurrencies<'a> {
    /// Collect the currencies of `directives`.
    #[must_use]
    pub fn collect(directives: impl IntoIterator<Item = &'a Directive>) -> Self {
        let mut currencies = Self::default();
        for directive in directives {
            currencies.add(directive);
        }
        currencies
    }

    /// Record the currencies one directive declares or uses.
    pub fn add(&mut self, directive: &'a Directive) {
        if let Directive::Commodity(comm) = directive {
            // A declaration is not a use: the currency a `commodity` directive
            // names is what `declared` holds.
            self.declared.insert(comm.currency.as_str());
        } else {
            visit_currencies(directive, &mut |currency| {
                self.used.insert(currency);
            });
        }
    }

    /// Every currency declared or used, sorted: what `report commodities`
    /// lists.
    #[must_use]
    pub fn all(&self) -> BTreeSet<&'a str> {
        self.declared.union(&self.used).copied().collect()
    }
}

/// Counts over a ledger's directive stream.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct LedgerStats {
    /// `transaction` directives.
    pub transactions: usize,
    /// Postings across all transactions.
    pub postings: usize,
    /// `open` directives.
    pub accounts: usize,
    /// Distinct currencies declared by a `commodity` directive.
    pub commodities_declared: usize,
    /// Distinct currencies named by any directive other than a `commodity`
    /// declaration: account currency constraints, posting units, costs and
    /// prices, balance assertions, `price` directives (both sides), and
    /// currency or amount metadata. Every position [`visit_currencies`] walks.
    pub currencies_used: usize,
    /// `balance` directives.
    pub balance_assertions: usize,
    /// `price` directives.
    pub prices: usize,
    /// `pad` directives (counted as written, not as the transactions they
    /// expand to).
    pub pads: usize,
    /// `event` directives.
    pub events: usize,
    /// `note` directives.
    pub notes: usize,
    /// `document` directives.
    pub documents: usize,
    /// `query` directives.
    pub queries: usize,
    /// `custom` directives.
    pub custom: usize,
    /// Every directive, of any kind.
    pub total_directives: usize,
    /// The earliest transaction date, if there is a transaction.
    pub first_date: Option<NaiveDate>,
    /// The latest transaction date, if there is a transaction.
    pub last_date: Option<NaiveDate>,
}

impl LedgerStats {
    /// Count the statistics of `directives`.
    ///
    /// Both commands pass the processed stream (after includes, plugins and
    /// booking), the ledger every other command sees.
    #[must_use]
    pub fn compute<'a>(directives: impl IntoIterator<Item = &'a Directive>) -> Self {
        let mut stats = Self::default();
        let mut currencies = LedgerCurrencies::default();

        for directive in directives {
            stats.total_directives += 1;
            match directive {
                Directive::Transaction(txn) => {
                    stats.transactions += 1;
                    stats.postings += txn.postings.len();
                    stats.first_date = Some(stats.first_date.map_or(txn.date, |d| d.min(txn.date)));
                    stats.last_date = Some(stats.last_date.map_or(txn.date, |d| d.max(txn.date)));
                }
                Directive::Open(_) => stats.accounts += 1,
                Directive::Balance(_) => stats.balance_assertions += 1,
                Directive::Price(_) => stats.prices += 1,
                Directive::Pad(_) => stats.pads += 1,
                Directive::Event(_) => stats.events += 1,
                Directive::Note(_) => stats.notes += 1,
                Directive::Document(_) => stats.documents += 1,
                Directive::Query(_) => stats.queries += 1,
                Directive::Custom(_) => stats.custom += 1,
                Directive::Commodity(_) | Directive::Close(_) => {}
            }
            currencies.add(directive);
        }

        stats.commodities_declared = currencies.declared.len();
        stats.currencies_used = currencies.used.len();
        stats
    }

    /// The statistics as `(key, value)` pairs, in the order `report stats`
    /// writes its JSON and CSV. The keys are the machine-readable names; the
    /// dates are `null` when there is no transaction.
    #[must_use]
    pub fn rows(&self) -> [(&'static str, Value); 16] {
        [
            ("transactions", self.transactions.into()),
            ("postings", self.postings.into()),
            ("accounts", self.accounts.into()),
            ("commodities_declared", self.commodities_declared.into()),
            ("currencies_used", self.currencies_used.into()),
            ("balance_assertions", self.balance_assertions.into()),
            ("prices", self.prices.into()),
            ("pads", self.pads.into()),
            ("events", self.events.into()),
            ("notes", self.notes.into()),
            ("documents", self.documents.into()),
            ("queries", self.queries.into()),
            ("custom", self.custom.into()),
            ("total_directives", self.total_directives.into()),
            ("first_date", self.first_date.map(|d| d.to_string()).into()),
            ("last_date", self.last_date.map(|d| d.to_string()).into()),
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::LedgerStats;
    use rustledger_parser::parse;

    fn stats_of(source: &str) -> LedgerStats {
        let result = parse(source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        LedgerStats::compute(result.directives.iter().map(|d| &d.value))
    }

    #[test]
    fn test_compute_separates_declared_commodities_from_used_currencies() {
        let stats = stats_of(
            r#"2024-01-01 commodity USD
2024-01-01 commodity UNUSED
2024-01-01 commodity USD
2024-01-01 open Assets:Cash USD
2024-01-01 open Assets:Broker
2024-01-02 * "buy"
  Assets:Broker  1 HOOL {10 EUR}
  Assets:Cash   -11 USD @ 1 CAD
2024-01-03 balance Assets:Cash -11 USD
2024-01-04 price HOOL 12 GBP
"#,
        );
        // USD and UNUSED are declared, USD twice.
        assert_eq!(stats.commodities_declared, 2);
        // USD, HOOL, EUR, CAD, GBP; UNUSED is only declared.
        assert_eq!(stats.currencies_used, 5);
    }

    #[test]
    fn test_compute_counts_directives_and_date_range() {
        let stats = stats_of(
            r#"2024-01-01 open Assets:Cash USD
2024-01-01 open Equity:Opening
2024-03-01 * "b"
  Assets:Cash  1 USD
  Equity:Opening
2024-02-01 * "a"
  Assets:Cash  1 USD
  Equity:Opening
2024-04-01 close Assets:Cash
"#,
        );
        assert_eq!(stats.transactions, 2);
        assert_eq!(stats.postings, 4);
        assert_eq!(stats.accounts, 2);
        assert_eq!(stats.total_directives, 5);
        assert_eq!(
            stats.first_date.map(|d| d.to_string()).as_deref(),
            Some("2024-02-01")
        );
        assert_eq!(
            stats.last_date.map(|d| d.to_string()).as_deref(),
            Some("2024-03-01")
        );
    }

    #[test]
    fn test_compute_empty_ledger_has_no_dates() {
        let stats = stats_of("");
        assert_eq!(stats, LedgerStats::default());
    }
}
