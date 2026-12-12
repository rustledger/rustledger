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
//!   simplefin-default-credit: Assets:Transfers  ; optional: contra for money in
//!   simplefin-default-debit: Expenses:Card:Fees ; optional: contra for money out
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
    /// `<source>-default-credit:`: the contra account for money coming in
    /// (a positive amount on the account) when no rule categorizes it.
    pub default_credit: Option<String>,
    /// `<source>-default-debit:`: the contra account for money going out
    /// (a negative amount on the account) when no rule categorizes it.
    pub default_debit: Option<String>,
}

/// What an `open` of a mapped account says, before it is checked.
struct OpenMapping {
    source_id: String,
    link_key: Option<String>,
    invert: bool,
    currency: Option<String>,
    ignored: bool,
    default_credit: Option<String>,
    default_debit: Option<String>,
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
        let credit_key = meta_key(source, "default-credit");
        let debit_key = meta_key(source, "default-debit");

        let mut problems = Vec::new();
        let mut closed: BTreeMap<String, NaiveDate> = BTreeMap::new();
        let mut opens: BTreeMap<String, OpenMapping> = BTreeMap::new();
        let mut opened: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        for d in directives {
            match d {
                Directive::Close(c) => {
                    closed.insert(c.account.as_str().to_string(), c.date);
                }
                Directive::Open(o) => {
                    let account = o.account.as_str();
                    opened.insert(account.to_string());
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
                    let mut contra = |key: &str| match o.meta.get(key) {
                        None => None,
                        Some(MetaValue::Account(a)) => Some(a.as_str().to_string()),
                        Some(MetaValue::String(a)) => Some(a.clone()),
                        Some(other) => {
                            problems.push(format!(
                                "{account}: `{key}:` must be an account, not {}",
                                describe(other)
                            ));
                            None
                        }
                    };
                    let default_credit = contra(&credit_key);
                    let default_debit = contra(&debit_key);
                    opens.insert(
                        account.to_string(),
                        OpenMapping {
                            source_id: id,
                            link_key,
                            invert,
                            currency,
                            ignored,
                            default_credit,
                            default_debit,
                        },
                    );
                }
                _ => {}
            }
        }

        let mut map = Self {
            source: source.to_string(),
            ..Self::default()
        };
        for (account, open) in opens {
            let OpenMapping {
                source_id,
                link_key,
                invert,
                currency,
                ignored,
                default_credit,
                default_debit,
            } = open;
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
            // An override must name an account the ledger opens: a typo would
            // otherwise land every default entry on an account `check` rejects.
            for (key, value) in [(&credit_key, &default_credit), (&debit_key, &default_debit)] {
                if let Some(contra) = value
                    && !opened.contains(contra)
                {
                    problems.push(format!(
                        "{account}: `{key}: {contra}` names an account the ledger does not \
                         open; open it, or correct the name"
                    ));
                }
            }
            map.mapped.push(FeedAccount {
                account,
                source_id,
                key,
                invert,
                currency,
                default_credit,
                default_debit,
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

/// The metadata key marking an entry imported while pending: one key for
/// every feed source (decision 53; it renamed decision 24's
/// `simplefin-pending`).
///
/// The importer writes `rledger-pending: TRUE` on every pending charge it
/// imports, and removes the line when the charge posts. Only an entry
/// carrying it can be matched as the pending form of a posted charge,
/// whatever its flag. It is rledger's own bookkeeping, so it takes the
/// `rledger-` prefix; keys whose meaning is the source's own (`simplefin-id`,
/// `simplefin-key`, ...) keep the source's name.
pub const PENDING_MARKER_KEY: &str = "rledger-pending";

/// The pending marker `txn` carries (`[PENDING_MARKER_KEY]`), or none: the
/// key must have the value `TRUE`, and the entry a feed link, since only a
/// feed entry can have been imported pending.
#[must_use]
pub fn pending_markers(txn: &Transaction) -> Vec<String> {
    let feed_entry = txn
        .links()
        .iter()
        .any(|l| crate::settlement::is_feed_link(l.as_str()));
    let marked = matches!(
        txn.meta.get(PENDING_MARKER_KEY),
        Some(MetaValue::Bool(true))
    );
    if feed_entry && marked {
        vec![PENDING_MARKER_KEY.to_string()]
    } else {
        Vec::new()
    }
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
    /// pending marker ([`PENDING_MARKER_KEY`]) once the charge has posted.
    pub remove_meta: Vec<String>,
}

/// What to change in `existing` because `new`, from the feed, matched it
/// for `reason` (decision 18), or `None` when nothing changes.
///
/// - **A pending entry that posted** ([`DuplicateReason::PendingPosted`]):
///   it takes the posting date, `!` becomes `*`, the new feed link is added
///   next to the old one, and its pending marker (`rledger-pending: TRUE`,
///   decision 24) is removed.
/// - **An id that rotated** (any other text match between two different
///   feed ids in one namespace, [`crate::dedup::changed_feed_id`]): the new
///   link is added, nothing else.
/// - **An unlinked entry matched by date, amount and text** (decision 31):
///   the new feed link is added, nothing else, when the match is clean:
///   `sole` (the caller's [`crate::dedup::sole_matches`]: no other entry or
///   row has the same date, account and amount), the reason is exact or
///   fuzzy text, and the entry has no feed link in that namespace. A match
///   on the money alone, a near-dated one or an ambiguous one is never
///   linked: the link would make the guess permanent.
///
/// Everything else stays as the user has it: postings (categorization,
/// splits, amounts), payee and narration, tags, other links, metadata
/// including `rledger-transacted:`, comments and formatting. An id-link match
/// changes nothing: the entry already carries the link.
///
/// [`DuplicateReason::PendingPosted`]: crate::dedup::DuplicateReason::PendingPosted
#[must_use]
pub fn feed_update(
    new: &Transaction,
    existing: &Transaction,
    reason: &crate::dedup::DuplicateReason,
    sole: bool,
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
            let links = if let Some((now, _)) = crate::dedup::changed_feed_id(new, existing) {
                vec![now.to_string()]
            } else if sole
                && matches!(
                    reason,
                    DuplicateReason::ExactText | DuplicateReason::FuzzyText
                )
            {
                // No feed link in a namespace the new one has: an unlinked
                // entry (an id link in the same namespace would have matched
                // in pass 1, a different one is `changed_feed_id`'s).
                let links = new_feed_links();
                let namespaces = |t: &Transaction| -> Vec<String> {
                    t.links()
                        .iter()
                        .map(rustledger_core::Link::as_str)
                        .filter(|l| crate::settlement::is_feed_link(l))
                        .filter_map(|l| l.split_once('/').map(|(ns, _)| ns.to_string()))
                        .collect()
                };
                let theirs = namespaces(existing);
                if links.is_empty() || namespaces(new).iter().any(|ns| theirs.contains(ns)) {
                    return None;
                }
                links
            } else {
                return None;
            };
            FeedUpdate {
                date: None,
                settle_flag: false,
                links,
                remove_meta: Vec::new(),
            }
        }
    };
    Some(update)
}

/// What [`locate_balance_difference`] found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DifferenceLocation {
    /// The first day of the feed window: the account's earliest posted
    /// feed transaction.
    pub window_start: NaiveDate,
    /// The balance the feed implies at the end of the day before the
    /// window: its balance less every posted transaction it reports.
    pub implied_opening: rust_decimal::Decimal,
    /// What the ledger holds at the end of that day.
    pub ledger_opening: rust_decimal::Decimal,
    /// The part of the difference already there before the window
    /// (`ledger_opening - implied_opening`).
    pub before: rust_decimal::Decimal,
    /// The part that arises inside the window (the whole difference less
    /// `before`).
    pub inside: rust_decimal::Decimal,
    /// Whether `before` is within the tolerance (nothing before the window).
    pub before_agrees: bool,
    /// Whether `inside` is within the tolerance (nothing inside it).
    pub inside_agrees: bool,
}

/// Where a feed balance mismatch arises (finding 11): before the feed's
/// window, or inside it.
///
/// `posted` is every posted transaction the feed reports for the account
/// (date and amount, in the ledger's sign), before dedup: the ledger should
/// hold each, imported now or before. The feed then implies the balance the
/// day before its window, `balance - sum(posted)`; the ledger's balance that
/// day, from `directives` as [`check_soft_balance`] reads them, says whether
/// the difference was already there (entries before the window missing or
/// wrong: only a statement can settle that) or arises inside the window (an
/// import or matching problem). Both parts are reported; each is compared
/// with the same tolerance as the check. `None` when the feed reports no
/// transaction on or before the balance date, so it has no window.
#[must_use]
pub fn locate_balance_difference<'a>(
    balance: &SoftBalance,
    check: &SoftBalanceCheck,
    posted: &[(NaiveDate, rust_decimal::Decimal)],
    directives: impl IntoIterator<Item = &'a Directive>,
) -> Option<DifferenceLocation> {
    let in_window: Vec<&(NaiveDate, rust_decimal::Decimal)> =
        posted.iter().filter(|(d, _)| *d <= balance.date).collect();
    let window_start = in_window.iter().map(|(d, _)| *d).min()?;
    let sum = in_window
        .iter()
        .try_fold(rust_decimal::Decimal::ZERO, |acc, (_, n)| {
            acc.checked_add(*n)
        })?;
    let implied_opening = balance.amount.checked_sub(sum)?;
    let ledger_opening = crate::reconcile::account_tree_total(
        directives,
        &balance.account,
        &balance.currency,
        |d| d < window_start,
    );
    let before = ledger_opening.checked_sub(implied_opening)?;
    let inside = check.difference.checked_sub(before)?;
    Some(DifferenceLocation {
        window_start,
        implied_opening,
        ledger_opening,
        before,
        inside,
        before_agrees: before.abs() <= check.tolerance,
        inside_agrees: inside.abs() <= check.tolerance,
    })
}

/// The prefix of the link two legs of a transfer share (decision 29):
/// `^transfer-<id>`. `rledger lint linked-transit --link-prefix transfer-`
/// checks that the transfer account nets to zero over each pair.
pub const TRANSFER_LINK_PREFIX: &str = "transfer-";

/// The account a feed transfer's legs post their contra to by default.
pub const DEFAULT_TRANSFER_ACCOUNT: &str = "Assets:Transfers";

/// The default number of days apart, in either order, two legs of a
/// transfer may be dated.
pub const DEFAULT_TRANSFER_WINDOW_DAYS: u32 = 5;

/// The link two transfer legs share: `transfer-<12 hex digits>`.
///
/// It is a hash of the two legs' feed links in sorted order, so it is the
/// same whichever leg is imported first, in one run or two. `None` when
/// either leg has no feed link to hash.
#[must_use]
pub fn transfer_link(a: &Transaction, b: &Transaction) -> Option<String> {
    fn first_feed_link(t: &Transaction) -> Option<&str> {
        let mut links: Vec<&str> = t
            .links()
            .iter()
            .map(rustledger_core::Link::as_str)
            .filter(|l| crate::settlement::is_feed_link(l))
            .collect();
        links.sort_unstable();
        links.first().copied()
    }
    let (x, y) = (first_feed_link(a)?, first_feed_link(b)?);
    let (lo, hi) = if x <= y { (x, y) } else { (y, x) };
    let mut hasher = blake3::Hasher::new();
    hasher.update(lo.as_bytes());
    hasher.update(b"\n");
    hasher.update(hi.as_bytes());
    let hex = hasher.finalize().to_hex();
    Some(format!("{TRANSFER_LINK_PREFIX}{}", &hex.as_str()[..12]))
}

/// One leg of a feed transfer pair: the index of a new transaction or of an
/// existing one, in the slices given to [`pair_feed_transfers`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TransferLeg {
    /// A transaction this import writes.
    New(usize),
    /// A transaction already in the ledger.
    Existing(usize),
}

/// Two legs of one transfer between mapped feed accounts (decision 29).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedTransfer {
    /// The leg the money leaves (the negative amount).
    pub from: TransferLeg,
    /// The leg the money arrives on.
    pub to: TransferLeg,
    /// The link both carry, without `^` ([`transfer_link`]).
    pub link: String,
}

/// Pair the legs of transfers between mapped feed accounts (decision 29).
///
/// A transfer is money leaving one mapped account and arriving on another,
/// found by the canonical transfer matcher, [`crate::transfer::find_transfers`] (the one
/// `rledger lint transfers` uses): the same amount with opposite signs, the
/// same currency, dated at most `window_days` apart in either order.
///
/// `new` are the feed transactions this import writes that may be a leg
/// (the caller leaves out those a rule categorized); each is scoped to its
/// first posting, the mapped account. New legs are paired with each other
/// first, then each one left with an **existing** leg: a transaction already
/// in the ledger whose first posting is another mapped account, that
/// carries that account's feed link, has two postings, and is not already
/// part of a transfer (no `^transfer-…` link). A hand-entered transaction is
/// never a candidate: without a feed link nothing says it is one leg rather
/// than the whole movement. Each leg is paired at most once; when several
/// legs could pair, the matcher's order decides (accounts in name order,
/// legs in the order given).
#[must_use]
pub fn pair_feed_transfers(
    map: &FeedAccountMap,
    new: &[&Transaction],
    existing: &[&Transaction],
    window_days: u32,
) -> Vec<FeedTransfer> {
    use crate::transfer::{LocatedDirective, TransferConfig, find_transfers};

    const fn located(d: &Directive) -> LocatedDirective<'_> {
        LocatedDirective {
            directive: d,
            filename: None,
            lineno: None,
        }
    }

    let config = TransferConfig {
        date_window_days: i64::from(window_days),
        amount_tolerance: rust_decimal::Decimal::ZERO,
    };
    let first_account =
        |t: &Transaction| t.postings.first().map(|p| p.account.as_str().to_string());
    let has_feed_link = |t: &Transaction| {
        t.links()
            .iter()
            .any(|l| crate::settlement::is_feed_link(l.as_str()))
    };
    let mapped = |account: &str| map.mapped.iter().find(|a| a.account == account);

    // New legs by account; existing candidates by account.
    let mut new_by: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, t) in new.iter().enumerate() {
        if let Some(account) = first_account(t)
            && mapped(&account).is_some()
            && has_feed_link(t)
        {
            new_by.entry(account).or_default().push(i);
        }
    }
    let mut existing_by: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, t) in existing.iter().enumerate() {
        let Some(account) = first_account(t) else {
            continue;
        };
        let Some(feed) = mapped(&account) else {
            continue;
        };
        let namespace = feed_link_namespace(&map.source, &feed.key);
        let links = t.links();
        if t.postings.len() == 2
            && links.iter().any(|l| l.as_str().starts_with(&namespace))
            && !links
                .iter()
                .any(|l| l.as_str().starts_with(TRANSFER_LINK_PREFIX))
        {
            existing_by.entry(account).or_default().push(i);
        }
    }

    // The matcher reads directives; the legs are wrapped once.
    let new_d: Vec<Directive> = new
        .iter()
        .map(|t| Directive::Transaction((*t).clone()))
        .collect();
    let existing_d: BTreeMap<usize, Directive> = existing_by
        .values()
        .flatten()
        .map(|&i| (i, Directive::Transaction(existing[i].clone())))
        .collect();
    let txn = |leg: TransferLeg| match leg {
        TransferLeg::New(i) => new[i],
        TransferLeg::Existing(i) => existing[i],
    };

    let mut pairs: Vec<FeedTransfer> = Vec::new();
    let mut used: std::collections::BTreeSet<TransferLeg> = std::collections::BTreeSet::new();
    // Run the matcher over `groups` (each an account and its legs) and keep
    // what it pairs.
    let run = |groups: Vec<(String, Vec<TransferLeg>)>,
               pairs: &mut Vec<FeedTransfer>,
               used: &mut std::collections::BTreeSet<TransferLeg>| {
        let input: Vec<(String, Vec<LocatedDirective<'_>>)> = groups
            .iter()
            .map(|(account, legs)| {
                let dirs = legs
                    .iter()
                    .map(|leg| match leg {
                        TransferLeg::New(i) => located(&new_d[*i]),
                        TransferLeg::Existing(i) => located(&existing_d[i]),
                    })
                    .collect();
                (account.clone(), dirs)
            })
            .collect();
        for m in find_transfers(&input, &config) {
            let from = groups[m.from_group].1[m.from_index];
            let to = groups[m.to_group].1[m.to_index];
            let Some(link) = transfer_link(txn(from), txn(to)) else {
                continue;
            };
            used.insert(from);
            used.insert(to);
            pairs.push(FeedTransfer { from, to, link });
        }
    };

    // New legs with each other, every account against every other.
    let groups: Vec<(String, Vec<TransferLeg>)> = new_by
        .iter()
        .map(|(a, legs)| {
            (
                a.clone(),
                legs.iter().map(|&i| TransferLeg::New(i)).collect(),
            )
        })
        .collect();
    run(groups, &mut pairs, &mut used);

    // Each new leg left with an existing leg on another account.
    for (account, legs) in &new_by {
        for (other, candidates) in existing_by.iter().filter(|(o, _)| *o != account) {
            let open = |legs: Vec<TransferLeg>| -> Vec<TransferLeg> {
                legs.into_iter().filter(|l| !used.contains(l)).collect()
            };
            let mine = open(legs.iter().map(|&i| TransferLeg::New(i)).collect());
            let theirs = open(
                candidates
                    .iter()
                    .map(|&i| TransferLeg::Existing(i))
                    .collect(),
            );
            if mine.is_empty() || theirs.is_empty() {
                continue;
            }
            run(
                vec![(account.clone(), mine), (other.clone(), theirs)],
                &mut pairs,
                &mut used,
            );
        }
    }
    pairs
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
        assert_eq!(PENDING_MARKER_KEY, "rledger-pending");
        let mut t = Transaction::new(date("2026-12-07"), "x").with_link("simplefin-c/1");
        assert!(pending_markers(&t).is_empty());
        t.meta.insert("rledger-pending", MetaValue::Bool(false));
        assert!(pending_markers(&t).is_empty());
        t.meta.insert("rledger-pending", MetaValue::Bool(true));
        assert_eq!(pending_markers(&t), [PENDING_MARKER_KEY]);
        // Without a feed link it is not a feed entry's marker.
        let mut plain = Transaction::new(date("2026-12-07"), "x");
        plain.meta.insert("rledger-pending", MetaValue::Bool(true));
        assert!(pending_markers(&plain).is_empty());
    }

    #[test]
    fn test_from_directives_reads_default_contra_overrides() {
        let directives = [
            open(
                "Liabilities:Card",
                &[
                    ("simplefin-id", s("ACT-1")),
                    ("simplefin-key", s("card")),
                    (
                        "simplefin-default-credit",
                        MetaValue::Account("Income:Refunds".into()),
                    ),
                    ("simplefin-default-debit", s("Expenses:Card")),
                ],
            ),
            open("Income:Refunds", &[]),
            open("Expenses:Card", &[]),
            open(
                "Assets:Bank",
                &[
                    ("simplefin-id", s("ACT-2")),
                    ("simplefin-key", s("bank")),
                    ("simplefin-default-credit", s("Income:Nowhere")),
                    ("simplefin-default-debit", MetaValue::Bool(true)),
                ],
            ),
        ];
        let map = FeedAccountMap::from_directives(SIMPLEFIN_SOURCE, &directives);
        let card = map.get("ACT-1").unwrap();
        assert_eq!(card.default_credit.as_deref(), Some("Income:Refunds"));
        assert_eq!(card.default_debit.as_deref(), Some("Expenses:Card"));
        assert_eq!(
            map.problems,
            [
                "Assets:Bank: `simplefin-default-debit:` must be an account, not a boolean",
                "Assets:Bank: `simplefin-default-credit: Income:Nowhere` names an account the \
                 ledger does not open; open it, or correct the name",
            ]
        );
    }

    /// A two-posting feed entry: `amount` USD on `account`, the rest elided.
    fn leg(account: &str, day: &str, amount: i64, link: &str) -> Transaction {
        Transaction::new(date(day), "x")
            .with_synthesized_posting(rustledger_core::Posting::new(
                account,
                rustledger_core::Amount::new(rust_decimal::Decimal::new(amount, 2), "USD"),
            ))
            .with_synthesized_posting(rustledger_core::Posting::auto("Expenses:Unknown"))
            .with_link(link)
    }

    fn two_accounts() -> FeedAccountMap {
        let directives = [
            open(
                "Assets:Checking",
                &[("simplefin-id", s("ACT-1")), ("simplefin-key", s("chk"))],
            ),
            open(
                "Liabilities:Card",
                &[("simplefin-id", s("ACT-2")), ("simplefin-key", s("card"))],
            ),
            open(
                "Assets:Savings",
                &[
                    ("simplefin-id", s("ACT-3")),
                    ("simplefin-key", s("savings")),
                ],
            ),
        ];
        FeedAccountMap::from_directives(SIMPLEFIN_SOURCE, &directives)
    }

    #[test]
    fn test_pair_feed_transfers_pairs_new_legs_in_either_order_within_the_window() {
        let map = two_accounts();
        // The card is credited four days BEFORE the bank is debited.
        let bank = leg("Assets:Checking", "2026-11-30", -30000, "simplefin-chk/D1");
        let card = leg("Liabilities:Card", "2026-11-26", 30000, "simplefin-card/E1");
        let pairs = pair_feed_transfers(&map, &[&bank, &card], &[], 5);
        let link = transfer_link(&bank, &card).unwrap();
        assert_eq!(
            pairs,
            [FeedTransfer {
                from: TransferLeg::New(0),
                to: TransferLeg::New(1),
                link: link.clone(),
            }]
        );
        assert!(
            link.starts_with(TRANSFER_LINK_PREFIX) && link.len() == 21,
            "{link}"
        );
        // The link is the same whichever leg comes first.
        assert_eq!(transfer_link(&card, &bank).unwrap(), link);
        // Out of the window, or not the same money: no pair.
        assert!(pair_feed_transfers(&map, &[&bank, &card], &[], 3).is_empty());
        let other = leg("Liabilities:Card", "2026-11-26", 29999, "simplefin-card/E2");
        assert!(pair_feed_transfers(&map, &[&bank, &other], &[], 5).is_empty());
        let same_sign = leg(
            "Liabilities:Card",
            "2026-11-26",
            -30000,
            "simplefin-card/E3",
        );
        assert!(pair_feed_transfers(&map, &[&bank, &same_sign], &[], 5).is_empty());
        // Two legs on one account are never a transfer.
        let refund = leg("Assets:Checking", "2026-11-29", 30000, "simplefin-chk/D2");
        assert!(pair_feed_transfers(&map, &[&bank, &refund], &[], 5).is_empty());
    }

    #[test]
    fn test_pair_feed_transfers_pairs_a_new_leg_with_an_imported_existing_one() {
        let map = two_accounts();
        let bank = leg("Assets:Checking", "2026-11-30", -30000, "simplefin-chk/D1");
        let imported = leg("Liabilities:Card", "2026-11-26", 30000, "simplefin-card/E1");
        // A hand entry has no feed link: nothing says it is one leg.
        let mut by_hand = leg("Liabilities:Card", "2026-11-28", 30000, "x");
        by_hand.set_links(rustledger_core::LinkSet::new());
        // One already part of a transfer is taken.
        let linked = leg("Liabilities:Card", "2026-11-29", 30000, "simplefin-card/E9")
            .with_link("transfer-000000000000");
        let pairs = pair_feed_transfers(&map, &[&bank], &[&by_hand, &linked, &imported], 5);
        assert_eq!(
            pairs,
            [FeedTransfer {
                from: TransferLeg::New(0),
                to: TransferLeg::Existing(2),
                link: transfer_link(&bank, &imported).unwrap(),
            }]
        );
        // New legs pair with each other before an existing one is tried.
        let card = leg("Liabilities:Card", "2026-11-30", 30000, "simplefin-card/E2");
        let pairs = pair_feed_transfers(&map, &[&bank, &card], &[&imported], 5);
        assert_eq!(pairs.len(), 1);
        assert_eq!(pairs[0].to, TransferLeg::New(1));
    }

    fn balance(amount: i64) -> SoftBalance {
        SoftBalance {
            account: "Assets:Checking".into(),
            currency: "USD".into(),
            amount: rust_decimal::Decimal::new(amount, 2),
            date: date("2026-12-09"),
        }
    }

    fn located(opening: i64, in_window: &[(&str, i64)], feed: i64) -> DifferenceLocation {
        let mut ledger = vec![Directive::Transaction(leg(
            "Assets:Checking",
            "2026-09-30",
            opening,
            "o",
        ))];
        for (day, amount) in in_window {
            ledger.push(Directive::Transaction(leg(
                "Assets:Checking",
                day,
                *amount,
                "w",
            )));
        }
        let posted = [(date("2026-11-27"), rust_decimal::Decimal::new(-2500, 2))];
        let b = balance(feed);
        let check = check_soft_balance(&b, &ledger, rust_decimal::Decimal::ONE);
        assert!(!check.holds);
        locate_balance_difference(&b, &check, &posted, &ledger).unwrap()
    }

    #[test]
    fn test_locate_balance_difference_before_and_inside_the_window() {
        // The feed: 1000.00 now, after -25.00 on 2026-11-27, so 1025.00 on
        // 2026-11-26. The ledger opened with 1000.00: the -25.00 is before.
        let before = located(100_000, &[("2026-11-27", -2500)], 100_000);
        assert_eq!(before.window_start, date("2026-11-27"));
        assert_eq!(
            before.implied_opening,
            rust_decimal::Decimal::new(102_500, 2)
        );
        assert_eq!(
            before.ledger_opening,
            rust_decimal::Decimal::new(100_000, 2)
        );
        assert_eq!(before.before, rust_decimal::Decimal::new(-2500, 2));
        assert!(!before.before_agrees && before.inside_agrees);
        // The ledger agrees before the window but holds an extra -10.00.
        let inside = located(
            102_500,
            &[("2026-11-27", -2500), ("2026-11-28", -1000)],
            100_000,
        );
        assert!(inside.before_agrees && !inside.inside_agrees);
        assert_eq!(inside.inside, rust_decimal::Decimal::new(-1000, 2));
        // Both at once.
        let both = located(
            100_000,
            &[("2026-11-27", -2500), ("2026-11-28", -1000)],
            100_000,
        );
        assert!(!both.before_agrees && !both.inside_agrees);
        assert_eq!(
            (both.before, both.inside),
            (
                rust_decimal::Decimal::new(-2500, 2),
                rust_decimal::Decimal::new(-1000, 2)
            )
        );
        // No feed transaction: no window to place it in.
        let b = balance(100_000);
        let check = check_soft_balance(&b, &[], rust_decimal::Decimal::ONE);
        assert_eq!(locate_balance_difference(&b, &check, &[], &[]), None);
    }

    #[test]
    fn test_feed_update_links_only_a_sole_text_match() {
        use crate::dedup::DuplicateReason;
        let new = leg(
            "Assets:Checking",
            "2026-11-27",
            -2500,
            "simplefin-chk/TRN-a1",
        );
        let mut unlinked = leg("Assets:Checking", "2026-11-27", -2500, "x");
        unlinked.set_links(rustledger_core::LinkSet::new());
        for reason in [DuplicateReason::ExactText, DuplicateReason::FuzzyText] {
            let update = feed_update(&new, &unlinked, &reason, true).unwrap();
            assert_eq!(update.links, ["simplefin-chk/TRN-a1"]);
            assert_eq!((update.date, update.settle_flag), (None, false));
            assert!(update.remove_meta.is_empty());
            // An ambiguous one is never linked.
            assert_eq!(feed_update(&new, &unlinked, &reason, false), None);
        }
        for reason in [
            DuplicateReason::AmountOnly,
            DuplicateReason::NearDate { days: 1 },
        ] {
            assert_eq!(
                feed_update(&new, &unlinked, &reason, true),
                None,
                "{reason}"
            );
        }
    }
}
