//! Feed accounts: how a feed source's accounts map onto ledger accounts,
//! and the account-scoped links feed entries carry (#3397).
//!
//! A feed (`SimpleFIN` today) reports several accounts at once, each under
//! the source's own id. The ledger says which ledger account each one is,
//! with metadata on the account's `open`:
//!
//! ```beancount
//! 2024-01-01 open Liabilities:Card USD
//!   simplefin-id: "ACT-xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx"
//!   simplefin-key: "card"        ; optional: the account's part of its links
//!   simplefin-invert: TRUE       ; optional: the source reports the wrong sign
//!   simplefin-currency: "PTS"    ; optional: the source gives no usable currency
//!   simplefin-ignore: TRUE       ; optional: never import this account
//! ```
//!
//! The keys are `<source>-id`, `<source>-key`, and so on, so a future feed
//! source reads its own mapping with the same code ([`FeedAccountMap`]).
//! A `close` directive opts the account out as `<source>-ignore` does.
//!
//! Feed entries carry one link per transaction, `^<source>-<key>/<id>`
//! ([`feed_id_link`]), scoped to the account because a source's ids are
//! only unique within one account (the `SimpleFIN` spec allows the same id
//! in two accounts). The key is the account's `<source>-key:` or, without
//! one, the source's account id encoded injectively into the link charset
//! ([`rustledger_plugin_types::link_namespace_name`]), so two derived keys
//! never collide; two keys that do collide are reported, never merged.
//!
//! `rledger verify` reads only the `simplefin-id:` keys, for feed coverage
//! (`settlement::simplefin_ids`); this module is the full mapping.

use std::collections::BTreeMap;

use rustledger_core::{Directive, MetaValue, NaiveDate};

/// The `SimpleFIN` source name: its metadata keys are `simplefin-…` and its
/// links `^simplefin-<key>/<id>`.
pub const SIMPLEFIN_SOURCE: &str = "simplefin";

/// The metadata key `<source>-<suffix>`, e.g. `simplefin-id`.
#[must_use]
pub fn meta_key(source: &str, suffix: &str) -> String {
    format!("{source}-{suffix}")
}

/// The link namespace of one feed account, `<source>-<key>/`.
#[must_use]
pub fn feed_link_namespace(source: &str, key: &str) -> String {
    format!("{source}-{key}/")
}

/// The link a feed entry carries: `<source>-<key>/<id>`, the id sanitized
/// by the canonical id-link sanitizer ([`crate::dedup::id_link`]). `None`
/// when the id has no letter or digit, so no link is worth adding.
///
/// ```
/// use rustledger_ops::feed::feed_id_link;
///
/// assert_eq!(
///     feed_id_link("simplefin", "card", "TRN-1").as_deref(),
///     Some("simplefin-card/TRN-1")
/// );
/// assert_eq!(
///     feed_id_link("simplefin", "card", "a b").as_deref(),
///     Some("simplefin-card/a-b")
/// );
/// assert_eq!(feed_id_link("simplefin", "card", " -- "), None);
/// ```
#[must_use]
pub fn feed_id_link(source: &str, key: &str, id: &str) -> Option<String> {
    crate::dedup::id_link(&feed_link_namespace(source, key), id)
}

/// The key an account without a `<source>-key:` gets: its source id,
/// encoded injectively into the link charset
/// ([`rustledger_plugin_types::link_namespace_name`]). `None` for an empty
/// id.
///
/// ```
/// use rustledger_ops::feed::derived_link_key;
///
/// assert_eq!(derived_link_key("ACT-0001").as_deref(), Some("ACT-0001"));
/// assert_eq!(derived_link_key("Demo Savings").as_deref(), Some("Demo_20Savings"));
/// assert_eq!(derived_link_key(""), None);
/// ```
#[must_use]
pub fn derived_link_key(source_account_id: &str) -> Option<String> {
    (!source_account_id.is_empty())
        .then(|| rustledger_plugin_types::link_namespace_name(source_account_id))
}

/// Whether `key` may be written as a `<source>-key:`.
///
/// It must be non-empty, already in
/// the link charset (the canonical sanitizer, [`crate::dedup::id_link`],
/// leaves it unchanged), and without `/`, which ends a link's namespace.
#[must_use]
pub fn is_valid_link_key(key: &str) -> bool {
    !key.contains('/') && crate::dedup::id_link("", key).as_deref() == Some(key)
}

/// One ledger account a feed account maps to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedAccount {
    /// The ledger account.
    pub account: String,
    /// The source's id for the account (`<source>-id:`), matched exactly.
    pub source_id: String,
    /// The account's part of its links: `<source>-key:`, or derived from
    /// the id ([`derived_link_key`]).
    pub key: String,
    /// `<source>-invert: TRUE`: negate every amount and the balance.
    pub invert: bool,
    /// `<source>-currency:`: the commodity for a source currency that is
    /// empty or not a commodity (a custom-currency URL). Not yet checked to
    /// be a valid commodity; the converter checks it.
    pub currency: Option<String>,
}

/// Why a mapped account is left out of an import.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Exclusion {
    /// `<source>-ignore: TRUE` on its `open`.
    Ignored,
    /// A `close` directive closes it, on this date.
    Closed(NaiveDate),
}

/// A ledger account whose `open` names a source id but that is left out.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExcludedFeedAccount {
    /// The ledger account.
    pub account: String,
    /// The source's id for it.
    pub source_id: String,
    /// Why it is left out.
    pub why: Exclusion,
}

/// Every ledger account mapped to a feed source's accounts.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FeedAccountMap {
    /// The source (e.g. [`SIMPLEFIN_SOURCE`]).
    pub source: String,
    /// The accounts to import, in ledger-account order.
    pub mapped: Vec<FeedAccount>,
    /// The accounts opted out, in ledger-account order.
    pub excluded: Vec<ExcludedFeedAccount>,
    /// Mapping errors: the same source id on two accounts, an invalid or
    /// colliding key, or a metadata value of the wrong type. An import must
    /// not go ahead while there are any.
    pub problems: Vec<String>,
}

impl FeedAccountMap {
    /// Read the mapping for `source` from the `open` and `close` directives
    /// of a ledger.
    #[must_use]
    pub fn from_directives<'a>(
        source: &str,
        directives: impl IntoIterator<Item = &'a Directive>,
    ) -> Self {
        let id_key = meta_key(source, "id");
        let key_key = meta_key(source, "key");
        let invert_key = meta_key(source, "invert");
        let ignore_key = meta_key(source, "ignore");
        let currency_key = meta_key(source, "currency");

        let mut problems = Vec::new();
        let mut closed: BTreeMap<String, NaiveDate> = BTreeMap::new();
        // Ledger account -> (source id, key, invert, currency, ignored).
        let mut opens: BTreeMap<String, (String, Option<String>, bool, Option<String>, bool)> =
            BTreeMap::new();
        for d in directives {
            match d {
                Directive::Close(c) => {
                    closed.insert(c.account.as_str().to_string(), c.date);
                }
                Directive::Open(o) => {
                    let account = o.account.as_str();
                    let Some(value) = o.meta.get(id_key.as_str()) else {
                        continue;
                    };
                    let mut text = |key: &str, value: &MetaValue| match value {
                        MetaValue::String(s) => Some(s.clone()),
                        MetaValue::Currency(c) => Some(c.as_str().to_string()),
                        other => {
                            problems.push(format!(
                                "{account}: `{key}:` must be a string, not {}",
                                describe(other)
                            ));
                            None
                        }
                    };
                    let Some(id) = text(&id_key, value) else {
                        continue;
                    };
                    let link_key = o.meta.get(key_key.as_str()).and_then(|v| text(&key_key, v));
                    let currency = o
                        .meta
                        .get(currency_key.as_str())
                        .and_then(|v| text(&currency_key, v));
                    let mut flag = |key: &str| match o.meta.get(key) {
                        None => false,
                        Some(MetaValue::Bool(b)) => *b,
                        Some(other) => {
                            problems.push(format!(
                                "{account}: `{key}:` must be TRUE or FALSE, not {}",
                                describe(other)
                            ));
                            false
                        }
                    };
                    let invert = flag(&invert_key);
                    let ignored = flag(&ignore_key);
                    opens.insert(
                        account.to_string(),
                        (id, link_key, invert, currency, ignored),
                    );
                }
                _ => {}
            }
        }

        let mut map = Self {
            source: source.to_string(),
            ..Self::default()
        };
        for (account, (source_id, link_key, invert, currency, ignored)) in opens {
            let why = match (ignored, closed.get(&account)) {
                (_, Some(date)) => Some(Exclusion::Closed(*date)),
                (true, None) => Some(Exclusion::Ignored),
                (false, None) => None,
            };
            if let Some(why) = why {
                map.excluded.push(ExcludedFeedAccount {
                    account,
                    source_id,
                    why,
                });
                continue;
            }
            let key = match link_key {
                Some(key) if is_valid_link_key(&key) => key,
                Some(key) => {
                    problems.push(format!(
                        "{account}: `{key_key}: \"{key}\"` is not a valid link key; \
                         use letters, digits, `-`, `_` and `.` only"
                    ));
                    continue;
                }
                None => {
                    let Some(key) = derived_link_key(&source_id) else {
                        problems.push(format!("{account}: `{id_key}:` is empty"));
                        continue;
                    };
                    key
                }
            };
            map.mapped.push(FeedAccount {
                account,
                source_id,
                key,
                invert,
                currency,
            });
        }

        // One source id on two accounts: which one the feed means is a guess.
        let mut by_id: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        let mut by_key: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for a in &map.mapped {
            by_id.entry(&a.source_id).or_default().push(&a.account);
            by_key.entry(&a.key).or_default().push(&a.account);
        }
        for (id, accounts) in by_id.iter().filter(|(_, a)| a.len() > 1) {
            problems.push(format!(
                "`{id_key}: \"{id}\"` is on more than one account: {}",
                accounts.join(", ")
            ));
        }
        // Two accounts whose links would share a namespace: dedup would
        // compare one account's ids with the other's.
        for (key, accounts) in by_key.iter().filter(|(_, a)| a.len() > 1) {
            problems.push(format!(
                "the link key \"{key}\" is used by more than one account: {}; \
                 give each a distinct `{key_key}:`",
                accounts.join(", ")
            ));
        }
        map.problems = problems;
        map
    }

    /// The ledger account mapped to the source id `source_id` (an exact
    /// match: ids can contain spaces and case matters).
    #[must_use]
    pub fn get(&self, source_id: &str) -> Option<&FeedAccount> {
        self.mapped.iter().find(|a| a.source_id == source_id)
    }

    /// The opted-out account whose `open` names `source_id`, if any.
    #[must_use]
    pub fn excluded(&self, source_id: &str) -> Option<&ExcludedFeedAccount> {
        self.excluded.iter().find(|a| a.source_id == source_id)
    }
}

/// A feed balance to check, softly, against the ledger: the account (its
/// sub-accounts included, as a `balance` assertion counts them) should hold
/// `amount` of `currency` at the end of `date`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SoftBalance {
    /// The ledger account.
    pub account: String,
    /// The commodity.
    pub currency: String,
    /// The amount the feed reports.
    pub amount: rust_decimal::Decimal,
    /// The day it was true on, in the declared time zone.
    pub date: NaiveDate,
}

/// The outcome of [`check_soft_balance`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SoftBalanceCheck {
    /// What the ledger holds at the end of the day.
    pub ledger: rust_decimal::Decimal,
    /// `ledger - amount`.
    pub difference: rust_decimal::Decimal,
    /// The largest difference that still agrees.
    pub tolerance: rust_decimal::Decimal,
    /// Whether the ledger agrees with the feed.
    pub holds: bool,
}

/// Check a feed balance against `directives`.
///
/// `directives` is the ledger's balance view with the new entries. The total is [`crate::reconcile::account_tree_total`]
/// and the tolerance [`rustledger_booking::balance_tolerance`], the ones a
/// `balance` assertion and `rledger verify` use, so a soft check and a hard
/// one can never disagree about the same numbers. A mismatch is a warning
/// for the caller to show: a feed balance is never an assertion (#3397).
#[must_use]
pub fn check_soft_balance<'a>(
    balance: &SoftBalance,
    directives: impl IntoIterator<Item = &'a Directive>,
    tolerance_multiplier: rust_decimal::Decimal,
) -> SoftBalanceCheck {
    let ledger = crate::reconcile::account_tree_total(
        directives,
        &balance.account,
        &balance.currency,
        |d| d <= balance.date,
    );
    let tolerance =
        rustledger_booking::balance_tolerance(balance.amount, None, tolerance_multiplier);
    let difference = ledger - balance.amount;
    SoftBalanceCheck {
        ledger,
        difference,
        tolerance,
        holds: difference.abs() <= tolerance,
    }
}

const fn describe(value: &MetaValue) -> &'static str {
    match value {
        MetaValue::String(_) => "a string",
        MetaValue::Account(_) => "an account",
        MetaValue::Currency(_) => "a currency",
        MetaValue::Tag(_) => "a tag",
        MetaValue::Link(_) => "a link",
        MetaValue::Date(_) => "a date",
        MetaValue::Number(_) | MetaValue::Int(_) => "a number",
        MetaValue::Bool(_) => "a boolean",
        MetaValue::Amount(_) => "an amount",
        MetaValue::None => "an empty value",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustledger_core::{Close, Open};

    fn date(s: &str) -> NaiveDate {
        s.parse().unwrap()
    }

    fn open(account: &str, meta: &[(&str, MetaValue)]) -> Directive {
        let mut o = Open::new(date("2024-01-01"), account);
        for (k, v) in meta {
            o.meta.insert(*k, v.clone());
        }
        Directive::Open(o)
    }

    fn s(v: &str) -> MetaValue {
        MetaValue::String(v.to_string())
    }

    #[test]
    fn test_from_directives_maps_ignores_closes_and_inverts() {
        let directives = [
            open(
                "Liabilities:Card",
                &[
                    ("simplefin-id", s("ACT-1")),
                    ("simplefin-key", s("card")),
                    ("simplefin-invert", MetaValue::Bool(true)),
                ],
            ),
            open("Assets:Savings", &[("simplefin-id", s("Demo Savings"))]),
            open(
                "Assets:Old",
                &[
                    ("simplefin-id", s("ACT-2")),
                    ("simplefin-ignore", MetaValue::Bool(true)),
                ],
            ),
            open("Assets:Closed", &[("simplefin-id", s("ACT-3"))]),
            Directive::Close(Close::new(date("2025-01-01"), "Assets:Closed")),
            open("Assets:Plain", &[]),
        ];
        let map = FeedAccountMap::from_directives(SIMPLEFIN_SOURCE, &directives);
        assert!(map.problems.is_empty(), "{:?}", map.problems);
        let card = map.get("ACT-1").unwrap();
        assert_eq!(card.account, "Liabilities:Card");
        assert_eq!(card.key, "card");
        assert!(card.invert);
        assert_eq!(map.get("Demo Savings").unwrap().key, "Demo_20Savings");
        assert!(map.get("demo savings").is_none(), "ids match exactly");
        assert_eq!(map.excluded("ACT-2").unwrap().why, Exclusion::Ignored);
        assert_eq!(
            map.excluded("ACT-3").unwrap().why,
            Exclusion::Closed(date("2025-01-01"))
        );
        assert_eq!(map.mapped.len(), 2);
    }

    #[test]
    fn test_from_directives_reports_collisions_and_bad_values() {
        let directives = [
            open(
                "Assets:A",
                &[("simplefin-id", s("ACT-1")), ("simplefin-key", s("bank"))],
            ),
            open(
                "Assets:B",
                &[("simplefin-id", s("ACT-2")), ("simplefin-key", s("bank"))],
            ),
            open("Assets:C", &[("simplefin-id", s("ACT-9"))]),
            open("Assets:D", &[("simplefin-id", s("ACT-9"))]),
            open(
                "Assets:E",
                &[("simplefin-id", s("ACT-5")), ("simplefin-key", s("a/b"))],
            ),
            open(
                "Assets:F",
                &[("simplefin-id", s("ACT-6")), ("simplefin-invert", s("yes"))],
            ),
        ];
        let map = FeedAccountMap::from_directives(SIMPLEFIN_SOURCE, &directives);
        let all = map.problems.join("\n");
        assert!(
            all.contains("\"bank\" is used by more than one account: Assets:A, Assets:B"),
            "{all}"
        );
        assert!(
            all.contains("\"ACT-9\"` is on more than one account: Assets:C, Assets:D"),
            "{all}"
        );
        assert!(
            all.contains("Assets:E: `simplefin-key: \"a/b\"` is not a valid link key"),
            "{all}"
        );
        assert!(
            all.contains("Assets:F: `simplefin-invert:` must be TRUE or FALSE"),
            "{all}"
        );
    }

    #[test]
    fn test_is_valid_link_key() {
        assert!(is_valid_link_key("card"));
        assert!(is_valid_link_key("ACT-1.x_2"));
        assert!(!is_valid_link_key(""));
        assert!(!is_valid_link_key("a b"));
        assert!(!is_valid_link_key("a/b"));
        assert!(!is_valid_link_key("--"));
    }

    #[test]
    fn test_meta_key_matches_settlement() {
        // `settlement` reads the same key to find a feed's accounts.
        assert_eq!(
            meta_key(SIMPLEFIN_SOURCE, "id"),
            crate::settlement::SIMPLEFIN_ID_KEY
        );
        let link = feed_id_link(SIMPLEFIN_SOURCE, "card", "1").unwrap();
        assert!(crate::settlement::is_feed_link(&link));
    }
}
