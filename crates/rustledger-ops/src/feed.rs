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
//!   simplefin-key: "card"        ; required: the account's part of its links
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
//! in two accounts). The key is the account's `<source>-key:`, which every
//! mapped account must have: a link is permanent once written, so its key is
//! the user's choice, never derived. An account without one is refused with
//! a suggested key ([`suggested_link_key`]), and two accounts with the same
//! key are refused too.
//!
//! `rledger verify` reads only the `simplefin-id:` keys, for feed coverage
//! (`settlement::simplefin_ids`); this module is the full mapping.

use std::collections::BTreeMap;

use rustledger_core::{Directive, MetaValue, NaiveDate, Transaction};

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

/// A `<source>-key:` to suggest for a ledger account that has none.
///
/// The account's last component, lowercased, with every character outside
/// the link charset as `-` (`Liabilities:Card:Cashback` suggests
/// `cashback`). `None` when nothing usable is left. Only a suggestion in an
/// error message: the key is the user's to write, since every link carries
/// it.
///
/// ```
/// use rustledger_ops::feed::suggested_link_key;
///
/// assert_eq!(suggested_link_key("Liabilities:Card:Cashback").as_deref(), Some("cashback"));
/// assert_eq!(suggested_link_key("Assets:Joint Account").as_deref(), Some("joint-account"));
/// ```
#[must_use]
pub fn suggested_link_key(account: &str) -> Option<String> {
    let last = account.rsplit(':').next().unwrap_or(account);
    let slug = crate::dedup::id_link("", &last.to_lowercase())?.replace('/', "-");
    is_valid_link_key(&slug).then_some(slug)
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
    /// The account's part of its links, its `<source>-key:`.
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
                    let example =
                        suggested_link_key(&account).unwrap_or_else(|| "short-name".to_string());
                    problems.push(format!(
                        "{account}: `{key_key}:` is required on every mapped account, since \
                         each link it imports carries it and a link is permanent; add e.g. \
                         `{key_key}: \"{example}\"` (letters, digits, `-`, `_` and `.`)"
                    ));
                    continue;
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

/// The metadata key marking an entry imported while pending.
///
/// `<source>-pending`, e.g. `simplefin-pending` (decision 24). The importer
/// writes `<key>: TRUE` on every pending charge it imports, and removes the
/// line when the charge posts. Only an entry carrying it can be matched as
/// the pending form of a posted charge, whatever its flag.
#[must_use]
pub fn pending_marker_key(source: &str) -> String {
    meta_key(source, "pending")
}

/// The pending markers `txn` carries with the value `TRUE`, one per feed
/// source whose link it has (`simplefin-pending` for `^simplefin-…`).
#[must_use]
pub fn pending_markers(txn: &Transaction) -> Vec<String> {
    let mut keys: Vec<String> = crate::settlement::FEED_LINK_PREFIXES
        .iter()
        .filter(|p| txn.links().iter().any(|l| l.as_str().starts_with(**p)))
        .map(|p| format!("{p}pending"))
        .filter(|k| matches!(txn.meta.get(k.as_str()), Some(MetaValue::Bool(true))))
        .collect();
    keys.dedup();
    keys
}

/// The feed transaction ids `txn`'s feed links carry: the part of each
/// `^<source>-<key>/<id>` after the account key, as `--force-import` takes
/// them.
#[must_use]
pub fn feed_ids(txn: &Transaction) -> Vec<&str> {
    txn.links()
        .iter()
        .map(rustledger_core::Link::as_str)
        .filter(|l| crate::settlement::is_feed_link(l))
        .filter_map(|l| l.split_once('/').map(|(_, id)| id))
        .collect()
}

/// Whether `id`, as given to `--force-import`, names one of `txn`'s feed
/// transactions: the id as the feed gives it (sanitized as links are) or
/// the whole link, with or without `^`.
#[must_use]
pub fn names_feed_transaction(txn: &Transaction, id: &str) -> bool {
    let id = id.trim().trim_start_matches('^');
    let sanitized = crate::dedup::id_link("", id);
    txn.links()
        .iter()
        .map(rustledger_core::Link::as_str)
        .filter(|l| crate::settlement::is_feed_link(l))
        .any(|l| {
            l == id
                || l.split_once('/')
                    .is_some_and(|(_, own)| Some(own) == sanitized.as_deref())
        })
}

/// The in-place update of an existing feed entry that a new one duplicates
/// (#3397, ingestion decision 18): only the facts the bank owns change.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedUpdate {
    /// The new date: the posting date of a pending entry that posted.
    pub date: Option<NaiveDate>,
    /// Whether the flag goes from `!` to `*` (only while it is still the
    /// importer's `!`; a flag the user set is kept).
    pub settle_flag: bool,
    /// Feed links to add, without `^`: the new entry's, next to the old.
    pub links: Vec<String>,
    /// Importer-owned marker keys whose `<key>: TRUE` line to remove: the
    /// pending marker ([`pending_marker_key`]) once the charge has posted.
    pub remove_meta: Vec<String>,
}

/// What to change in `existing` because `new`, from the feed, matched it
/// for `reason` (decision 18), or `None` when nothing changes.
///
/// - **A pending entry that posted** ([`DuplicateReason::PendingPosted`]):
///   it takes the posting date, `!` becomes `*`, the new feed link is added
///   next to the old one, and its pending marker (`simplefin-pending: TRUE`,
///   decision 24) is removed.
/// - **An id that rotated** (any other text match between two different
///   feed ids in one namespace, [`crate::dedup::changed_feed_id`]): the new
///   link is added, nothing else.
///
/// Everything else stays as the user has it: postings (categorization,
/// splits, amounts), payee and narration, tags, other links, metadata
/// including `transacted:`, comments and formatting. An id-link match
/// changes nothing: the entry already carries the link.
///
/// [`DuplicateReason::PendingPosted`]: crate::dedup::DuplicateReason::PendingPosted
#[must_use]
pub fn feed_update(
    new: &Transaction,
    existing: &Transaction,
    reason: &crate::dedup::DuplicateReason,
) -> Option<FeedUpdate> {
    use crate::dedup::DuplicateReason;
    let new_feed_links = || -> Vec<String> {
        new.links()
            .iter()
            .map(rustledger_core::Link::as_str)
            .filter(|l| crate::settlement::is_feed_link(l))
            .filter(|l| !existing.links().iter().any(|e| e.as_str() == *l))
            .map(str::to_string)
            .collect()
    };
    let update = match reason {
        // An id-link match already carries the link; a near-date match is
        // not taken for the same transaction until the user says so
        // (decision 25), so neither changes the existing entry.
        DuplicateReason::IdLink(_) | DuplicateReason::NearDate { .. } => return None,
        DuplicateReason::PendingPosted => FeedUpdate {
            date: (new.date != existing.date).then_some(new.date),
            settle_flag: true,
            links: new_feed_links(),
            remove_meta: pending_markers(existing),
        },
        _ => {
            let (now, _) = crate::dedup::changed_feed_id(new, existing)?;
            FeedUpdate {
                date: None,
                settle_flag: false,
                links: vec![now.to_string()],
                remove_meta: Vec::new(),
            }
        }
    };
    Some(update)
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
            open(
                "Assets:Savings",
                &[
                    ("simplefin-id", s("Demo Savings")),
                    ("simplefin-key", s("demo")),
                ],
            ),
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
        assert_eq!(map.get("Demo Savings").unwrap().key, "demo");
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
            open(
                "Assets:C",
                &[("simplefin-id", s("ACT-9")), ("simplefin-key", s("c"))],
            ),
            open(
                "Assets:D",
                &[("simplefin-id", s("ACT-9")), ("simplefin-key", s("d"))],
            ),
            open(
                "Liabilities:Card:Joint Card",
                &[("simplefin-id", s("ACT-7"))],
            ),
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
        // Decision 20: no derived key; the error suggests one.
        assert!(
            all.contains(
                "Liabilities:Card:Joint Card: `simplefin-key:` is required on every mapped account"
            ) && all.contains("add e.g. `simplefin-key: \"joint-card\"`"),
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

    #[test]
    fn test_pending_markers() {
        assert_eq!(pending_marker_key(SIMPLEFIN_SOURCE), "simplefin-pending");
        let mut t = Transaction::new(date("2026-12-07"), "x").with_link("simplefin-c/1");
        assert!(pending_markers(&t).is_empty());
        t.meta.insert("simplefin-pending", MetaValue::Bool(false));
        assert!(pending_markers(&t).is_empty());
        t.meta.insert("simplefin-pending", MetaValue::Bool(true));
        assert_eq!(pending_markers(&t), [pending_marker_key(SIMPLEFIN_SOURCE)]);
        // Without a feed link it is not a feed entry's marker.
        let mut plain = Transaction::new(date("2026-12-07"), "x");
        plain
            .meta
            .insert("simplefin-pending", MetaValue::Bool(true));
        assert!(pending_markers(&plain).is_empty());
    }
}
