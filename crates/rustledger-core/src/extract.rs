//! Extract unique accounts, currencies, and payees from directives.
//!
//! These functions are used by both the WASM editor and LSP for completions.
//! The currency and account walks delegate to [`crate::visit`] for
//! exhaustive position coverage; that module is the single
//! enumeration point — any new directive variant or new currency/
//! account-bearing position is added there and every consumer
//! (extract, hover, completion, …) benefits.

use crate::Directive;
use crate::visit::{
    visit_accounts, visit_currencies, visit_links, visit_meta_currencies, visit_tags,
};
use std::collections::BTreeSet;

/// Common default currencies included in completions.
pub const DEFAULT_CURRENCIES: &[&str] = &["USD", "EUR", "GBP"];

/// Extract unique account names from directives (sorted, deduplicated).
pub fn extract_accounts(directives: &[Directive]) -> Vec<String> {
    extract_accounts_iter(directives.iter())
}

/// Extract unique account names from an iterator of directive references.
///
/// Use this to avoid cloning when working with `Spanned<Directive>`:
/// ```ignore
/// extract_accounts_iter(parse_result.directives.iter().map(|s| &s.value))
/// ```
/// Extract unique account names from an iterator of directive references.
///
/// Delegates to [`visit_accounts`] for exhaustive position coverage
/// (Open / Close / Balance / Pad / Note / Document / Posting,
/// metadata, Custom values, …). See that function for the
/// authoritative position list.
pub fn extract_accounts_iter<'a>(directives: impl Iterator<Item = &'a Directive>) -> Vec<String> {
    let mut accounts = Vec::new();
    for directive in directives {
        visit_accounts(directive, &mut |a| accounts.push(a.to_string()));
    }
    accounts.sort();
    accounts.dedup();
    accounts
}

/// Extract unique currencies from directives (sorted, deduplicated).
///
/// Includes [`DEFAULT_CURRENCIES`] (USD, EUR, GBP) for completions.
pub fn extract_currencies(directives: &[Directive]) -> Vec<String> {
    extract_currencies_iter(directives.iter())
}

/// Extract unique currencies from an iterator of directive references.
///
/// Delegates to [`visit_currencies`] for exhaustive position coverage
/// (Open / Commodity / Balance / Price / Posting units+cost+price,
/// metadata `Currency`/`Amount` values, Custom values, …). See that
/// function for the authoritative position list.
///
/// Always appends [`DEFAULT_CURRENCIES`] so completion can suggest
/// the common codes even in a fresh document with nothing typed yet.
pub fn extract_currencies_iter<'a>(directives: impl Iterator<Item = &'a Directive>) -> Vec<String> {
    let mut currencies = Vec::new();
    for directive in directives {
        visit_currencies(directive, &mut |c| currencies.push(c.to_string()));
    }
    for currency in DEFAULT_CURRENCIES {
        currencies.push((*currency).to_string());
    }
    currencies.sort();
    currencies.dedup();
    currencies
}

/// The currencies a ledger's directive stream declares and uses.
///
/// The one walk behind every surface that lists or counts a ledger's
/// currencies: `rledger report stats` (`commodities_declared`,
/// `currencies_used`), `rledger report commodities` (their union,
/// [`LedgerCurrencies::all`]) and the WASM `getCurrencies()` export the MCP
/// server's `list_commodities` and `ledger_stats` answer from, so the lists
/// and the counts cannot drift (#3547, #3559). Uses come from
/// [`visit_currencies`], the canonical walk.
///
/// Unlike [`extract_currencies_iter`], it adds no [`DEFAULT_CURRENCIES`]:
/// those are completion suggestions, not currencies of the ledger.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct LedgerCurrencies<'a> {
    /// Currencies named by a `commodity` directive.
    pub declared: BTreeSet<&'a str>,
    /// Currencies named anywhere but as the currency a `commodity` directive
    /// declares: every position [`visit_currencies`] walks, a `commodity`
    /// directive's metadata included.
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
            // names is what `declared` holds. A currency in its metadata
            // (`alias: EUR`) is a use, as everywhere else (#3559).
            self.declared.insert(comm.currency.as_str());
            visit_meta_currencies(&comm.meta, &mut |currency| {
                self.used.insert(currency);
            });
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

/// Extract unique payees from transactions (sorted, deduplicated).
pub fn extract_payees(directives: &[Directive]) -> Vec<String> {
    extract_payees_iter(directives.iter())
}

/// Extract unique payees from an iterator of directive references.
pub fn extract_payees_iter<'a>(directives: impl Iterator<Item = &'a Directive>) -> Vec<String> {
    let mut payees = Vec::new();

    for directive in directives {
        if let Directive::Transaction(txn) = directive
            && let Some(ref payee) = txn.payee
        {
            payees.push(payee.to_string());
        }
    }

    payees.sort();
    payees.dedup();
    payees
}

/// Extract unique tags from directives (sorted, deduplicated). Tag
/// text is returned without the `#` sigil.
pub fn extract_tags(directives: &[Directive]) -> Vec<String> {
    extract_tags_iter(directives.iter())
}

/// Extract unique tags from an iterator of directive references.
///
/// Delegates to [`visit_tags`] for exhaustive position coverage
/// (`Transaction.tags`, `Document.tags`, `MetaValue::Tag` in metadata,
/// `Custom.values`). See that function for the authoritative list.
pub fn extract_tags_iter<'a>(directives: impl Iterator<Item = &'a Directive>) -> Vec<String> {
    let mut tags = Vec::new();
    for directive in directives {
        visit_tags(directive, &mut |t| tags.push(t.to_string()));
    }
    tags.sort();
    tags.dedup();
    tags
}

/// Extract unique links from directives (sorted, deduplicated). Link
/// text is returned without the `^` sigil.
pub fn extract_links(directives: &[Directive]) -> Vec<String> {
    extract_links_iter(directives.iter())
}

/// Extract unique links from an iterator of directive references.
///
/// Delegates to [`visit_links`] for exhaustive position coverage
/// (`Transaction.links`, `Document.links`, `MetaValue::Link` in
/// metadata, `Custom.values`). See that function for the list.
pub fn extract_links_iter<'a>(directives: impl Iterator<Item = &'a Directive>) -> Vec<String> {
    let mut links = Vec::new();
    for directive in directives {
        visit_links(directive, &mut |l| links.push(l.to_string()));
    }
    links.sort();
    links.dedup();
    links
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NaiveDate;
    use crate::{Amount, Balance, Commodity, MetaValue, Metadata, Open, Pad, Posting, Transaction};

    fn date(y: i32, m: u32, d: u32) -> NaiveDate {
        crate::naive_date(y, m, d).unwrap()
    }

    fn test_directives() -> Vec<Directive> {
        vec![
            Directive::Open(Open {
                date: date(2024, 1, 1),
                account: "Assets:Cash".into(),
                currencies: vec!["USD".into(), "EUR".into()],
                booking: None,
                meta: Default::default(),
            }),
            Directive::Open(Open {
                date: date(2024, 1, 1),
                account: "Expenses:Food".into(),
                currencies: vec![],
                booking: None,
                meta: Default::default(),
            }),
            Directive::Commodity(Commodity {
                date: date(2024, 1, 1),
                currency: "BTC".into(),
                meta: Default::default(),
            }),
            Directive::Pad(Pad {
                date: date(2024, 1, 2),
                account: "Assets:Cash".into(),
                source_account: "Equity:Opening".into(),
                meta: Default::default(),
            }),
            Directive::Balance(Balance {
                date: date(2024, 1, 3),
                account: "Assets:Cash".into(),
                amount: Amount::new(rust_decimal_macros::dec!(100), "CHF"),
                tolerance: None,
                meta: Default::default(),
            }),
            Directive::Transaction(Transaction {
                date: date(2024, 1, 4),
                flag: '*',
                payee: Some("Corner Store".into()),
                narration: "Groceries".into(),
                extras: crate::TransactionExtras::new(),
                meta: Default::default(),
                postings: vec![
                    crate::Spanned::synthesized(Posting {
                        account: "Expenses:Food".into(),
                        units: Some(crate::IncompleteAmount::from(Amount::new(
                            rust_decimal_macros::dec!(25),
                            "USD",
                        ))),
                        cost: None,
                        price: None,
                        flag: None,
                        meta: Default::default(),
                        comments: crate::PostingComments::new(),
                        booking: Default::default(),
                        solved: crate::SolvedNumbers::NONE,
                    }),
                    crate::Spanned::synthesized(Posting {
                        account: "Assets:Cash".into(),
                        units: None,
                        cost: None,
                        price: None,
                        flag: None,
                        meta: Default::default(),
                        comments: crate::PostingComments::new(),
                        booking: Default::default(),
                        solved: crate::SolvedNumbers::NONE,
                    }),
                ],
            }),
            Directive::Transaction(Transaction {
                date: date(2024, 1, 5),
                flag: '*',
                payee: Some("Coffee Shop".into()),
                narration: "Coffee".into(),
                extras: crate::TransactionExtras::new(),
                meta: Default::default(),
                postings: vec![],
            }),
        ]
    }

    #[test]
    fn test_empty_directives() {
        let empty: Vec<Directive> = vec![];
        assert!(extract_accounts(&empty).is_empty());
        assert_eq!(extract_currencies(&empty).len(), DEFAULT_CURRENCIES.len());
        assert!(extract_payees(&empty).is_empty());
    }

    #[test]
    fn test_extract_accounts_from_directives() {
        let directives = test_directives();
        let accounts = extract_accounts(&directives);
        assert_eq!(
            accounts,
            vec![
                "Assets:Cash".to_string(),
                "Equity:Opening".to_string(),
                "Expenses:Food".to_string(),
            ]
        );
    }

    #[test]
    fn test_extract_currencies_from_directives() {
        let directives = test_directives();
        let currencies = extract_currencies(&directives);
        // BTC from Commodity, CHF from Balance, EUR+USD from Open, defaults GBP
        assert!(currencies.contains(&"BTC".to_string()));
        assert!(currencies.contains(&"CHF".to_string()));
        assert!(currencies.contains(&"EUR".to_string()));
        assert!(currencies.contains(&"GBP".to_string()));
        assert!(currencies.contains(&"USD".to_string()));
    }

    #[test]
    fn test_extract_payees_from_directives() {
        let directives = test_directives();
        let payees = extract_payees(&directives);
        assert_eq!(
            payees,
            vec!["Coffee Shop".to_string(), "Corner Store".to_string()]
        );
    }

    #[test]
    fn test_default_currencies_not_duplicated() {
        // Directives already contain USD and EUR from Open currencies
        let directives = test_directives();
        let currencies = extract_currencies(&directives);
        assert_eq!(
            currencies.iter().filter(|c| *c == "USD").count(),
            1,
            "USD should appear exactly once"
        );
    }

    #[test]
    fn test_iter_variant_matches_slice_variant() {
        let directives = test_directives();
        assert_eq!(
            extract_accounts(&directives),
            extract_accounts_iter(directives.iter())
        );
        assert_eq!(
            extract_currencies(&directives),
            extract_currencies_iter(directives.iter())
        );
        assert_eq!(
            extract_payees(&directives),
            extract_payees_iter(directives.iter())
        );
        assert_eq!(
            extract_tags(&directives),
            extract_tags_iter(directives.iter())
        );
        assert_eq!(
            extract_links(&directives),
            extract_links_iter(directives.iter())
        );
    }

    #[test]
    fn test_extract_tags_and_links_sorted_deduped_across_positions() {
        use crate::{Document, Link, Tag, Transaction};

        let directives = vec![
            Directive::Transaction(Transaction {
                date: date(2024, 1, 1),
                flag: '*',
                payee: None,
                narration: "".into(),
                // Duplicate `coffee` (also on the Document below) must
                // dedup; tags returned without the `#`.
                extras: crate::TransactionExtras::from_parts(
                    vec![Tag::new("coffee"), Tag::new("morning")].into(),
                    vec![Link::new("trip-2024")].into(),
                    Default::default(),
                ),
                meta: Default::default(),
                postings: vec![],
            }),
            Directive::Document(Document {
                date: date(2024, 1, 2),
                account: "Assets:Cash".into(),
                path: "x.pdf".into(),
                tags: vec![Tag::new("coffee")].into(),
                links: vec![Link::new("trip-2024"), Link::new("receipt")].into(),
                meta: Default::default(),
            }),
        ];

        assert_eq!(
            extract_tags(&directives),
            vec!["coffee".to_string(), "morning".to_string()]
        );
        assert_eq!(
            extract_links(&directives),
            vec!["receipt".to_string(), "trip-2024".to_string()]
        );
    }

    /// Regression test: currencies that reach the parser via
    /// positions OTHER than `Open` / `Commodity` / `Balance` /
    /// `Posting.units` must still appear in the extraction list.
    ///
    /// The earlier implementation walked only those four positions
    /// and silently dropped currencies from cost specs, price
    /// annotations, `Price` directives, metadata values, and Custom
    /// directive arguments — which meant completion suggestions in
    /// both the LSP and WASM editor were missing real currencies
    /// the user had typed.
    #[test]
    fn test_extract_currencies_covers_cost_price_meta_custom() {
        use crate::{CostSpec, Custom, Price, PriceAnnotation};
        use rust_decimal_macros::dec;

        // CAD in transaction metadata as MetaValue::Currency.
        // KRW in posting metadata as MetaValue::Amount.
        let mut txn_meta: Metadata = Default::default();
        txn_meta.insert("fx_pair".to_string(), MetaValue::Currency("CAD".into()));
        let mut posting_meta: Metadata = Default::default();
        posting_meta.insert(
            "settled".to_string(),
            MetaValue::Amount(Amount::new(dec!(120000), "KRW")),
        );

        let directives = vec![
            // One transaction exercising four positions at once:
            // cost spec (JPY), `@` annotation (CHF), txn meta (CAD),
            // posting meta (KRW).
            Directive::Transaction(Transaction {
                date: date(2024, 1, 1),
                flag: '*',
                payee: None,
                narration: "".into(),
                extras: crate::TransactionExtras::new(),
                meta: txn_meta.into(),
                postings: vec![crate::Spanned::synthesized(Posting {
                    account: "Assets:Stock".into(),
                    units: Some(crate::IncompleteAmount::from(Amount::new(dec!(10), "AAPL"))),
                    cost: Some(Box::new(CostSpec {
                        number: Some(crate::CostNumber::PerUnit { value: dec!(150) }),
                        currency: Some("JPY".into()),
                        date: None,
                        label: None,
                        merge: false,
                    })),
                    price: Some(Box::new(PriceAnnotation::unit(Amount::new(
                        dec!(1.1),
                        "CHF",
                    )))),
                    flag: None,
                    meta: posting_meta.into(),
                    comments: crate::PostingComments::new(),
                    booking: Default::default(),
                    solved: crate::SolvedNumbers::NONE,
                })],
            }),
            // Price directive carrying both AAPL (base) and SGD (amount).
            Directive::Price(Price {
                date: date(2024, 1, 3),
                currency: "AAPL".into(),
                amount: Amount::new(dec!(200), "SGD"),
                meta: Default::default(),
            }),
            // Custom directive arguments include MXN (Currency)
            // and TWD (inside an Amount).
            Directive::Custom(Custom {
                date: date(2024, 1, 4),
                custom_type: "fx_corridors".to_string(),
                values: vec![
                    MetaValue::Currency("MXN".into()),
                    MetaValue::Amount(Amount::new(dec!(30), "TWD")),
                ],
                meta: Default::default(),
            }),
        ];

        let currencies = extract_currencies(&directives);

        for expected in [
            "JPY", "CHF", "SGD", "AAPL", // cost / @ / Price directive (both halves)
            "CAD", "KRW", // transaction-meta / posting-meta
            "MXN", "TWD", // Custom.values (Currency + Amount)
        ] {
            assert!(
                currencies.contains(&expected.to_string()),
                "expected {expected} in extracted currencies; got {currencies:?}"
            );
        }
    }

    /// Regression test: account names that reach the parser via
    /// positions OTHER than `Open` / `Close` / `Balance` / `Pad` /
    /// `Posting.account` must still appear in the extraction list.
    ///
    /// The pre-fix walk missed `Note.account`, `Document.account`,
    /// `MetaValue::Account` in metadata blocks, and `Custom.values`
    /// account entries — meaning completion suggestions in both the
    /// LSP and WASM editor were missing real accounts the user had
    /// referenced.
    #[test]
    fn test_extract_accounts_covers_note_document_meta_custom() {
        use crate::{Custom, Document, Note};
        let mut txn_meta: Metadata = Default::default();
        txn_meta.insert(
            "partner".to_string(),
            MetaValue::Account("Assets:JointAccount".into()),
        );

        let directives = vec![
            // Note carrying an account the user has never opened elsewhere.
            Directive::Note(Note {
                date: date(2024, 1, 1),
                account: "Assets:OldCheckingArchive".into(),
                comment: "reconcile end of year".to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
            // Document carrying another fresh account.
            Directive::Document(Document {
                date: date(2024, 1, 2),
                account: "Liabilities:CreditCard:CitiBank".into(),
                path: "statement.pdf".to_string(),
                tags: Default::default(),
                links: Default::default(),
                meta: Default::default(),
            }),
            // Transaction whose metadata carries an account reference.
            Directive::Transaction(Transaction {
                date: date(2024, 1, 3),
                flag: '*',
                payee: None,
                narration: "".into(),
                extras: crate::TransactionExtras::new(),
                meta: txn_meta.into(),
                postings: vec![],
            }),
            // Custom directive whose values include an Account.
            Directive::Custom(Custom {
                date: date(2024, 1, 4),
                custom_type: "budget".to_string(),
                values: vec![MetaValue::Account("Expenses:Groceries:Whole".into())],
                meta: Default::default(),
            }),
        ];

        let accounts = extract_accounts(&directives);

        for expected in [
            "Assets:OldCheckingArchive",
            "Liabilities:CreditCard:CitiBank",
            "Assets:JointAccount",
            "Expenses:Groceries:Whole",
        ] {
            assert!(
                accounts.contains(&expected.to_string()),
                "expected {expected} in extracted accounts (covers Note/Document/meta/Custom arms); got {accounts:?}"
            );
        }
    }

    #[test]
    fn test_ledger_currencies_separates_declared_from_used() {
        let mut commodity_meta: Metadata = Default::default();
        commodity_meta.insert("alias", MetaValue::Currency("ALIAS".into()));
        let directives = vec![
            Directive::Commodity(Commodity {
                date: date(2024, 1, 1),
                currency: "USD".into(),
                meta: commodity_meta.into(),
            }),
            Directive::Commodity(Commodity {
                date: date(2024, 1, 1),
                currency: "UNUSED".into(),
                meta: Default::default(),
            }),
            Directive::Open(Open {
                date: date(2024, 1, 1),
                account: "Assets:Cash".into(),
                currencies: vec!["USD".into(), "EUR".into()],
                booking: None,
                meta: Default::default(),
            }),
        ];
        let currencies = LedgerCurrencies::collect(&directives);
        let set = |v: &[&'static str]| v.iter().copied().collect::<BTreeSet<_>>();
        assert_eq!(currencies.declared, set(&["UNUSED", "USD"]));
        // The commodity directive's metadata currency is a use; the
        // completion defaults (GBP) are not currencies of the ledger.
        assert_eq!(currencies.used, set(&["ALIAS", "EUR", "USD"]));
        assert_eq!(currencies.all(), set(&["ALIAS", "EUR", "UNUSED", "USD"]));
    }
}
