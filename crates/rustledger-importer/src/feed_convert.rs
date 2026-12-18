//! Feed snapshot to Beancount entries: the one conversion every feed source
//! goes through (#3398). **Experimental.**
//!
//! A source-specific reader (`SimpleFIN` today, [`crate::simplefin`]) turns
//! its input into a [`FeedSnapshot`]; [`feed_to_entries`] turns that into
//! provisional entries for the ledger accounts the ledger maps
//! ([`FeedAccountMap`]). Nothing here knows which source it is converting.
//!
//! Each booked transaction becomes:
//!
//! ```beancount
//! 2026-11-14 * "Corner Grocer" "CORNER GROCER #12" ^simplefin-card/TRN-0001
//!   rledger-transacted: 2026-11-12
//!   Liabilities:Card  -42.10 USD
//!   Expenses:Unknown
//! ```
//!
//! - **Date**: the posting date; the purchase date goes in `rledger-transacted:`. A
//!   [`Moment::Date`](crate::feed_record::Moment::Date) is taken as is; an instant is converted in the
//!   declared time zone ([`ConvertOptions::time_zone`]).
//! - **Link**: `^<source>-<key>/<id>`, scoped to the account
//!   ([`rustledger_ops::feed::feed_id_link`]). Never a statement link.
//! - **Narration** from the description; **payee** when the source gives
//!   one.
//! - **Memo** as `memo:` metadata, only when it adds something: non-empty
//!   and different from both the description and the payee
//!   ([`memo_worth_keeping`]).
//! - **Contra account** ([`ContraSource`]): the first rule that matches
//!   (`importers.toml` mappings, the merchant dictionary); else the
//!   account's own `simplefin-default-credit:` (money in) or
//!   `simplefin-default-debit:` (money out); else by the account's type
//!   (decision 30): money coming in to a liability is a payment, so it goes
//!   to the transfer account ([`ConvertOptions::transfer_account`]); every
//!   other amount to the default income (in) or expense (out) account. A
//!   caller that pairs the two legs of a transfer replaces any contra but a
//!   rule's with the transfer account.
//! - **Pending** transactions are skipped unless
//!   [`ConvertOptions::include_pending`]; kept, they are flagged `!` and
//!   dated by their purchase date, since they have not posted, and
//!   carry `rledger-pending: TRUE`, the marker that lets the next import
//!   update them in place once they post (decision 24).
//! - **Zero amounts** are skipped with a note: a zero posting moves no money.
//! - **Future dates** are imported with a warning.
//! - **Order**: by date, then id, whatever order the source listed them in.
//!
//! The booked balance becomes a [`SoftBalance`] to check against the ledger
//! once the entries are deduplicated ([`rustledger_ops::feed::check_soft_balance`]),
//! never a `balance` assertion: only a statement asserts a balance (#3399).
//! A balance dated before the account's newest posted transaction, or more
//! than [`ConvertOptions::stale_after_days`] before the snapshot's newest
//! moment that is not after [`ConvertOptions::today`], is stale: noted, not
//! checked. A future-dated moment is never taken for today.
//!
//! An account is looked up by its connection and its id
//! ([`FeedAccountMap::get`]): an id is unique only within its connection,
//! so an id the snapshot lists under several connections needs
//! `<source>-connection:` on its `open`, or it is an error.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use rust_decimal::Decimal;
use rustledger_core::{Amount, Directive, MetaValue, NaiveDate, Posting, Transaction};
use rustledger_ops::categorize::RulesEngine;
use rustledger_ops::feed::{Exclusion, FeedAccountMap, SoftBalance, feed_id_link};
use rustledger_ops::settlement::TRANSACTED_KEY;

use crate::feed_record::{BalanceKind, FeedSnapshot, FeedTransaction, TransactionStatus};
use crate::{ImportCode, ImportStatus, SourceRef};

/// The metadata key a feed transaction's memo is written under.
pub const MEMO_KEY: &str = "memo";

/// The memo to write as `memo:` metadata, if it adds something (#3397).
///
/// It must be non-empty, and different from both the description and the payee. Compared
/// trimmed and case-insensitively, so a memo that repeats either in another
/// case adds nothing. Real `SimpleFIN` memos are almost always empty, and
/// when present usually repeat the description.
#[must_use]
pub fn memo_worth_keeping(t: &FeedTransaction) -> Option<&str> {
    let memo = t.memo.as_deref()?.trim();
    let same = |other: &str| other.trim().to_lowercase() == memo.to_lowercase();
    (!memo.is_empty() && !same(&t.description) && !t.payee.as_deref().is_some_and(same))
        .then_some(memo)
}

/// The default number of days a balance may be older than the snapshot's
/// newest moment and still be checked.
pub const DEFAULT_STALE_AFTER_DAYS: i32 = 7;

/// How to convert a feed snapshot.
#[derive(Debug, Clone)]
pub struct ConvertOptions {
    /// The time zone an instant's date is taken in.
    pub time_zone: jiff::tz::TimeZone,
    /// Keep pending transactions, flagged `!`.
    pub include_pending: bool,
    /// Today, for the future-date warning.
    pub today: NaiveDate,
    /// How many days older than the snapshot's newest moment a balance may
    /// be and still be checked.
    pub stale_after_days: i32,
    /// The contra account for money out when no rule matches.
    pub default_expense: String,
    /// The contra account for money in when no rule matches.
    pub default_income: String,
    /// The contra account for a payment onto a liability (money in) when no
    /// rule or override says otherwise, and for each leg of a transfer.
    pub transfer_account: String,
    /// The ledger's account roots, to tell a liability by
    /// (`option "name_liabilities"`).
    pub account_types: rustledger_core::AccountTypes,
}

impl ConvertOptions {
    /// Options with the defaults: pending skipped, a stale threshold of
    /// [`DEFAULT_STALE_AFTER_DAYS`], `Expenses:Unknown` / `Income:Unknown`,
    /// the transfer account
    /// [`DEFAULT_TRANSFER_ACCOUNT`](rustledger_ops::feed::DEFAULT_TRANSFER_ACCOUNT)
    /// and the default account roots.
    #[must_use]
    pub fn new(time_zone: jiff::tz::TimeZone, today: NaiveDate) -> Self {
        Self {
            time_zone,
            include_pending: false,
            today,
            stale_after_days: DEFAULT_STALE_AFTER_DAYS,
            default_expense: "Expenses:Unknown".to_string(),
            default_income: "Income:Unknown".to_string(),
            transfer_account: rustledger_ops::feed::DEFAULT_TRANSFER_ACCOUNT.to_string(),
            account_types: rustledger_core::AccountTypes::default(),
        }
    }
}

/// Something the conversion did or noticed, for the caller to report.
///
/// Its reason is a code of the one list every importer reports under
/// ([`ImportCode`]), so a zero amount skipped from a feed and from a CSV
/// file are the same `ZERO_AMOUNT` (#3398).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedNote {
    /// Why.
    pub code: ImportCode,
    /// The transaction it is about, when it is about one:
    /// [`SourceRef::Transaction`] with the transaction's 1-based position
    /// among all of the snapshot's transactions, in the order the snapshot
    /// lists them (the `SimpleFIN` reader lists its accounts by id), and
    /// its id.
    pub source: Option<SourceRef>,
    /// The ledger account, when it concerns one.
    pub account: Option<String>,
    /// The date, when it concerns one.
    pub date: Option<NaiveDate>,
    /// The message.
    pub message: String,
}

impl FeedNote {
    /// Whether the note is a warning (something to look at), rather than
    /// information about what was done: a skipped transaction (each a
    /// deliberate choice), an excluded account, an unmapped account's
    /// detail and a stale balance are information.
    #[must_use]
    pub fn is_warning(&self) -> bool {
        self.code.status() != ImportStatus::Skipped
            && !matches!(
                self.code,
                ImportCode::AccountExcluded
                    | ImportCode::AccountUnmappedDetail
                    | ImportCode::BalanceOmittedStale
            )
    }

    /// About `source`.
    #[must_use]
    fn at(mut self, source: &SourceRef) -> Self {
        self.source = Some(source.clone());
        self
    }
}

/// Where a converted entry's contra account came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContraSource {
    /// A rule (`importers.toml` mappings, the merchant dictionary).
    Rule,
    /// The account's `simplefin-default-credit:` / `simplefin-default-debit:`.
    Override,
    /// The default by the account's type and the amount's sign.
    Default,
}

/// One converted entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedEntry {
    /// The ledger account it posts to.
    pub account: String,
    /// The entry (a transaction).
    pub directive: Directive,
    /// Where its contra account came from: anything but a rule's may be
    /// replaced by the transfer account when the entry is one leg of a
    /// transfer.
    pub contra: ContraSource,
}

/// The result of [`feed_to_entries`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FeedConversion {
    /// The entries, by date, then id.
    pub entries: Vec<FeedEntry>,
    /// The booked balances to check once the entries are deduplicated.
    pub balances: Vec<SoftBalance>,
    /// What was skipped or noticed, in a stable order.
    pub notes: Vec<FeedNote>,
    /// Errors: an account that cannot be converted (no currency). The
    /// caller must not write a partial import while there are any.
    pub errors: Vec<String>,
}

/// The contra account of a feed transaction of `amount` on `mapped` (see
/// the module docs): a rule's match, else the account's override, else the
/// default by type (decision 30).
fn contra_for(
    rule: Option<rustledger_ops::categorize::RuleMatch>,
    mapped: &rustledger_ops::feed::FeedAccount,
    amount: Decimal,
    options: &ConvertOptions,
) -> (String, ContraSource) {
    if let Some(m) = rule {
        return (m.account, ContraSource::Rule);
    }
    let money_in = amount > Decimal::ZERO;
    let own = if money_in {
        &mapped.default_credit
    } else {
        &mapped.default_debit
    };
    if let Some(account) = own {
        return (account.clone(), ContraSource::Override);
    }
    let liability = options.account_types.kind(&mapped.account)
        == Some(rustledger_core::AccountTypeKind::Liabilities);
    let account = if money_in && liability {
        &options.transfer_account
    } else if money_in {
        &options.default_income
    } else {
        &options.default_expense
    };
    (account.clone(), ContraSource::Default)
}

/// Convert a feed snapshot to entries for the accounts `map` maps (see the
/// module docs). `rules` categorizes the contra account.
#[must_use]
pub fn feed_to_entries(
    snapshot: &FeedSnapshot,
    map: &FeedAccountMap,
    options: &ConvertOptions,
    rules: Option<&RulesEngine>,
) -> FeedConversion {
    let tz = &options.time_zone;
    let mut out = FeedConversion::default();

    for e in &snapshot.errors {
        out.notes.push(note(
            ImportCode::SourceError,
            None,
            None,
            format!("{} reported an error: {e}", map.source),
        ));
    }
    for m in &snapshot.messages {
        out.notes.push(note(
            ImportCode::SourceMessage,
            None,
            None,
            format!("{} says: {m}", map.source),
        ));
    }

    // The newest moment the snapshot speaks for, the reference for stale
    // balances. A future-dated one is warned about and never taken for
    // today: one bogus `balance-date` would otherwise make every other
    // account's balance stale.
    let newest = snapshot
        .accounts
        .iter()
        .flat_map(|a| {
            a.balances
                .iter()
                .map(|b| b.at)
                .chain(a.transactions.iter().filter_map(|t| t.posted))
        })
        .map(|m| m.date_in(tz))
        .filter(|d| *d <= options.today)
        .max();

    // Account ids listed under more than one connection: an id is unique
    // only within its connection, so an `open` naming no connection cannot
    // say which of them it means.
    let mut connections_of: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for a in &snapshot.accounts {
        let shown = match (&a.key.connection, &a.name) {
            (Some(c), Some(name)) => format!("{c:?} ({name})"),
            (Some(c), None) => format!("{c:?}"),
            (None, _) => "no connection".to_string(),
        };
        connections_of
            .entry(&a.key.account)
            .or_default()
            .push(shown);
    }
    let mut ambiguous_reported: Vec<&str> = Vec::new();

    // (date, id, account, amount, narration) sorts the entries.
    let mut keyed: Vec<((NaiveDate, String, String, Decimal, String), FeedEntry)> = Vec::new();
    // Each account with the 1-based position, among all of the snapshot's
    // transactions in the order it lists them, that its first transaction
    // has: a transaction's locator ([`FeedNote::source`]).
    let mut first = 1u32;
    let mut accounts: Vec<(u32, &crate::feed_record::FeedAccountRecord)> = snapshot
        .accounts
        .iter()
        .map(|a| {
            let at = first;
            first = first.saturating_add(u32::try_from(a.transactions.len()).unwrap_or(u32::MAX));
            (at, a)
        })
        .collect();
    accounts.sort_by(|(_, a), (_, b)| {
        a.key
            .account
            .cmp(&b.key.account)
            .then_with(|| a.key.connection.cmp(&b.key.connection))
    });
    let mut unmapped: Vec<String> = Vec::new();
    for (first, record) in accounts {
        let id = &record.key.account;
        let connection = record.key.connection.as_deref();
        let shared = connections_of.get(id.as_str()).filter(|c| c.len() > 1);
        let named = match (&record.name, shared.and(connection)) {
            (Some(name), Some(c)) => format!("{id:?} ({name}, connection {c:?})"),
            (Some(name), None) => format!("{id:?} ({name})"),
            (None, Some(c)) => format!("{id:?} (connection {c:?})"),
            (None, None) => format!("{id:?}"),
        };
        if let (Some(mapped), Some(listed)) = (map.get(connection, id), shared)
            && mapped.connection.is_none()
        {
            if !ambiguous_reported.contains(&mapped.account.as_str()) {
                ambiguous_reported.push(&mapped.account);
                out.errors.push(format!(
                    "{}: `{}-id: {id:?}` is listed under {} connections in this snapshot: \
                     {}; add `{}-connection: \"<connection id>\"` to the `open` of {} to say \
                     which one it is",
                    mapped.account,
                    map.source,
                    listed.len(),
                    listed.join(" and "),
                    map.source,
                    mapped.account,
                ));
            }
            continue;
        }
        let Some(mapped) = map.get(connection, id) else {
            if let Some(excluded) = map.excluded(connection, id) {
                let why = match excluded.why {
                    Exclusion::Ignored => format!("`{}-ignore: TRUE`", map.source),
                    Exclusion::Closed(date) => format!("closed on {date}"),
                };
                out.notes.push(note(
                    ImportCode::AccountExcluded,
                    Some(&excluded.account),
                    None,
                    format!(
                        "{} account {named} maps to {}, which is {why}: nothing imported",
                        map.source, excluded.account
                    ),
                ));
            } else {
                unmapped.push(named.clone());
                let with_connection = match shared.and(connection) {
                    Some(c) => format!(" and `{}-connection: {c:?}`", map.source),
                    None => String::new(),
                };
                out.notes.push(note(
                    ImportCode::AccountUnmappedDetail,
                    None,
                    None,
                    format!(
                        "{} account {named} with {} transaction(s) is not mapped to a ledger \
                         account; to import it, add `{}-id: {id:?}`{with_connection} to its \
                         `open`, or `{}-ignore: TRUE` to silence this",
                        map.source,
                        record.transactions.len(),
                        map.source,
                        map.source,
                    ),
                ));
            }
            continue;
        };
        let account = mapped.account.as_str();

        // The currency: the source's, or the ledger's when the source has
        // none; never a default.
        let currency = match (&record.currency, &mapped.currency) {
            (Some(c), None) => c.clone(),
            (Some(c), Some(m)) if c == m => c.clone(),
            (Some(c), Some(m)) => {
                out.errors.push(format!(
                    "{account}: {} account {named} is in {c}, but its `open` says \
                     `{}-currency: \"{m}\"`; remove `{}-currency:`, which is only for \
                     an account the source gives no currency for",
                    map.source, map.source, map.source
                ));
                continue;
            }
            (None, Some(m)) if rustledger_parser::is_valid_currency(m) => m.clone(),
            (None, Some(m)) => {
                out.errors.push(format!(
                    "{account}: `{}-currency: \"{m}\"` is not a valid commodity",
                    map.source
                ));
                continue;
            }
            (None, None) => {
                let given = record.source_currency.as_deref().unwrap_or("");
                out.errors.push(format!(
                    "{account}: {} account {named} has no usable currency (it gives {given:?}); \
                     add `{}-currency: \"…\"` to the `open` of {account}, or \
                     `{}-ignore: TRUE` to skip it",
                    map.source, map.source, map.source
                ));
                continue;
            }
        };
        let sign = if mapped.invert {
            Decimal::NEGATIVE_ONE
        } else {
            Decimal::ONE
        };

        let mut newest_posted: Option<NaiveDate> = None;
        // Every pending amount, imported or not, for the soft balance
        // check: the institution's balance may count them or not.
        let pending: Vec<Decimal> = record
            .transactions
            .iter()
            .filter(|t| t.status == TransactionStatus::Pending && !t.amount.is_zero())
            .map(|t| t.amount * sign)
            .collect();
        let mut txns: Vec<(SourceRef, &crate::feed_record::FeedTransaction)> = record
            .transactions
            .iter()
            .zip(first..)
            .map(|(t, index)| (SourceRef::transaction(index, Some(t.id.clone())), t))
            .collect();
        txns.sort_by(|(_, a), (_, b)| a.id.cmp(&b.id));
        for (source, t) in txns {
            let (date, flag) = match t.status {
                TransactionStatus::Information => {
                    out.notes.push(
                        note(
                            ImportCode::InformationOnly,
                            Some(account),
                            None,
                            format!(
                                "skipped information-only transaction {:?} on {account}",
                                t.id
                            ),
                        )
                        .at(&source),
                    );
                    continue;
                }
                TransactionStatus::Pending if !options.include_pending => {
                    out.notes.push(
                        note(
                            ImportCode::Pending,
                            Some(account),
                            None,
                            format!(
                                "skipped pending transaction {:?} on {account}; \
                                 --include-pending keeps it, flagged `!`",
                                t.id
                            ),
                        )
                        .at(&source),
                    );
                    continue;
                }
                // Not posted: dated by the purchase, the only date it has.
                TransactionStatus::Pending => (t.transacted.or(t.posted), '!'),
                TransactionStatus::Booked => (t.posted, '*'),
            };
            let Some(date) = date.map(|m| m.date_in(tz)) else {
                out.notes.push(
                    note(
                        ImportCode::NoDate,
                        Some(account),
                        None,
                        format!(
                            "skipped transaction {:?} on {account}: it has no {} date",
                            t.id,
                            if flag == '!' { "transacted" } else { "posted" }
                        ),
                    )
                    .at(&source),
                );
                continue;
            };
            if flag == '*' {
                newest_posted = Some(newest_posted.map_or(date, |d| d.max(date)));
            }
            if t.amount.is_zero() {
                out.notes.push(
                    note(
                        ImportCode::ZeroAmount,
                        Some(account),
                        Some(date),
                        format!(
                            "skipped zero-amount transaction {:?} on {account} ({date}, {:?}): \
                         it moves no money",
                            t.id, t.description
                        ),
                    )
                    .at(&source),
                );
                continue;
            }
            if date > options.today {
                out.notes.push(
                    note(
                        ImportCode::FutureDate,
                        Some(account),
                        Some(date),
                        format!(
                            "transaction {:?} on {account} is dated {date}, after today ({}); \
                         imported as given",
                            t.id, options.today
                        ),
                    )
                    .at(&source),
                );
            }
            let amount = t.amount * sign;
            let (contra, contra_source) = contra_for(
                rules.and_then(|r| r.categorize(t.payee.as_deref(), &t.description)),
                mapped,
                amount,
                options,
            );
            let mut txn = Transaction::new(date, t.description.as_str())
                .with_flag(flag)
                .with_synthesized_posting(Posting::new(account, Amount::new(amount, &currency)))
                .with_synthesized_posting(Posting::auto(contra.as_str()));
            if let Some(payee) = &t.payee {
                txn = txn.with_payee(payee.as_str());
            }
            if let Some(memo) = memo_worth_keeping(t) {
                txn.meta
                    .insert(MEMO_KEY, MetaValue::String(memo.to_string()));
            }
            match feed_id_link(&map.source, &mapped.key, &t.id) {
                Some(link) => txn = txn.with_link(link.as_str()),
                None => out.notes.push(
                    note(
                        ImportCode::NoLink,
                        Some(account),
                        Some(date),
                        format!(
                            "transaction {:?} on {account} has an id with no letter or digit, \
                         so it gets no link; a re-import matches it by date, amount and text",
                            t.id
                        ),
                    )
                    .at(&source),
                ),
            }
            if let Some(transacted) = t.transacted {
                txn.meta
                    .insert(TRANSACTED_KEY, MetaValue::Date(transacted.date_in(tz)));
            }
            // Decision 24: a pending charge carries the importer's marker, so the
            // next import can recognize it when it posts, whatever its flag.
            if flag == '!' {
                txn.meta.insert(
                    rustledger_ops::feed::PENDING_MARKER_KEY,
                    MetaValue::Bool(true),
                );
            }
            let mut directive = Directive::Transaction(txn);
            let fields = crate::imported_text::neutralize_directive(&mut directive);
            if !fields.is_empty() {
                out.notes.push(
                    note(
                        ImportCode::TextNeutralized,
                        Some(account),
                        Some(date),
                        crate::imported_text::warning(
                            &format!("transaction {:?} on {account}", t.id.escape_debug()),
                            &fields,
                        ),
                    )
                    .at(&source),
                );
            }
            keyed.push((
                (
                    date,
                    t.id.clone(),
                    account.to_string(),
                    amount,
                    t.description.clone(),
                ),
                FeedEntry {
                    account: account.to_string(),
                    directive,
                    contra: contra_source,
                },
            ));
        }
        for balance in record
            .balances
            .iter()
            .filter(|b| b.kind == BalanceKind::Booked)
        {
            let date = balance.at.date_in(tz);
            let amount = balance.amount * sign;
            let shown = format!("{amount} {currency}");
            if date > options.today {
                out.notes.push(note(
                    ImportCode::BalanceFutureDate,
                    Some(account),
                    Some(date),
                    format!(
                        "the balance of {account} ({shown}) is dated {date}, after today ({})",
                        options.today
                    ),
                ));
            }
            let stale = match (newest_posted, newest) {
                (Some(posted), _) if date < posted => {
                    Some(format!("before its newest posted transaction ({posted})"))
                }
                (_, Some(newest))
                    if (newest - date).get_days() > options.stale_after_days && date < newest =>
                {
                    Some(format!(
                        "more than {} days before the snapshot's newest date ({newest})",
                        options.stale_after_days
                    ))
                }
                _ => None,
            };
            if let Some(why) = stale {
                out.notes.push(note(
                    ImportCode::BalanceOmittedStale,
                    Some(account),
                    Some(date),
                    format!(
                        "the balance of {account} ({shown}) is dated {date}, {why}: \
                         stale, so not checked"
                    ),
                ));
                continue;
            }
            out.balances.push(SoftBalance {
                account: account.to_string(),
                currency: currency.clone(),
                amount,
                date,
                pending: pending.clone(),
            });
        }
    }
    if !unmapped.is_empty() {
        out.notes.push(note(
            ImportCode::AccountUnmapped,
            None,
            None,
            format!(
                "{} {} account(s) not mapped: {}; add `{}-ignore: TRUE` to silence",
                unmapped.len(),
                map.source,
                unmapped.join(", "),
                map.source,
            ),
        ));
    }

    // Mapped accounts the snapshot left out: not refreshed, which says
    // nothing about whether they are closed (accounts drop out of a feed).
    let mut failed: Vec<&str> = snapshot
        .errors
        .iter()
        .filter_map(|e| e.connection.as_deref())
        .collect();
    failed.sort_unstable();
    failed.dedup();
    for mapped in &map.mapped {
        if snapshot.accounts.iter().any(|a| {
            map.get(a.key.connection.as_deref(), &a.key.account)
                .is_some_and(|m| m.account == mapped.account)
        }) {
            continue;
        }
        let mut message = format!(
            "{} ({}-id: {:?}) is not in this snapshot, so it was not refreshed",
            mapped.account, map.source, mapped.source_id
        );
        // Name only the failed connection the account is on: the one its
        // `open` names, or one an error names it under. Without either,
        // the account may or may not be on one.
        let mut own: Vec<&str> = snapshot
            .errors
            .iter()
            .filter(|e| e.account.as_deref() == Some(mapped.source_id.as_str()))
            .filter_map(|e| e.connection.as_deref())
            .filter(|c| mapped.connection.as_deref().is_none_or(|m| m == *c))
            .collect();
        if let Some(c) = mapped.connection.as_deref()
            && failed.contains(&c)
        {
            own.push(c);
        }
        own.sort_unstable();
        own.dedup();
        if !own.is_empty() {
            message.push_str(&format!(
                "; {} reported errors for its connection {}",
                map.source,
                own.join(", ")
            ));
        } else if mapped.connection.is_none() && !failed.is_empty() {
            message.push_str(&format!(
                "; {} reported errors for connection(s) {}, and it may be on one \
                 (`{}-connection:` on its `open` says which)",
                map.source,
                failed.join(", "),
                map.source
            ));
        }
        out.notes.push(note(
            ImportCode::AccountNotRefreshed,
            Some(&mapped.account),
            None,
            message,
        ));
    }

    keyed.sort_by(|(a, _), (b, _)| cmp_keys(a, b));
    out.entries = keyed.into_iter().map(|(_, e)| e).collect();
    out
}

fn cmp_keys(
    a: &(NaiveDate, String, String, Decimal, String),
    b: &(NaiveDate, String, String, Decimal, String),
) -> Ordering {
    a.0.cmp(&b.0)
        .then_with(|| a.1.cmp(&b.1))
        .then_with(|| a.2.cmp(&b.2))
        .then_with(|| a.3.cmp(&b.3))
        .then_with(|| a.4.cmp(&b.4))
}

fn note(
    code: ImportCode,
    account: Option<&str>,
    date: Option<NaiveDate>,
    message: String,
) -> FeedNote {
    FeedNote {
        code,
        source: None,
        account: account.map(str::to_string),
        date,
        message,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simplefin::{parse_str, to_feed_snapshot};
    use rustledger_core::Open;

    fn map(meta: &[(&str, &str)]) -> FeedAccountMap {
        let mut open = Open::new("2020-01-01".parse().unwrap(), "Assets:Bank");
        for (k, v) in meta {
            open.meta.insert(*k, MetaValue::String((*v).to_string()));
        }
        FeedAccountMap::from_directives("simplefin", &[Directive::Open(open)])
    }

    fn convert(json: &str, map: &FeedAccountMap) -> FeedConversion {
        let snapshot = to_feed_snapshot(&parse_str(json, "t.json").unwrap());
        let options = ConvertOptions::new(jiff::tz::TimeZone::UTC, "2026-12-10".parse().unwrap());
        feed_to_entries(&snapshot, map, &options, None)
    }

    fn feed(balance_date: i64, transactions: &str) -> String {
        format!(
            r#"{{"errlist": [], "accounts": [{{"id": "ACT-1", "currency": "USD",
            "balance": "-5.00", "balance-date": {balance_date}, "transactions": [{transactions}]}}]}}"#
        )
    }

    const TXN: &str = r#"{"id": "B", "posted": 1796040000, "amount": "-5.00", "description": "x"},
        {"id": "A", "posted": 1796040000, "amount": "-1.00", "description": "y"},
        {"id": "C", "posted": 1795953600, "amount": "1.00", "description": "z"}"#;

    #[test]
    fn test_feed_to_entries_orders_by_date_then_id() {
        let out = convert(
            &feed(1_796_040_000, TXN),
            &map(&[("simplefin-id", "ACT-1"), ("simplefin-key", "one")]),
        );
        let order: Vec<String> = out
            .entries
            .iter()
            .map(|e| match &e.directive {
                Directive::Transaction(t) => t.links().iter().next().unwrap().to_string(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            order,
            ["simplefin-one/C", "simplefin-one/A", "simplefin-one/B"]
        );
        assert_eq!(out.balances.len(), 1, "{:?}", out.notes);
    }

    /// #3398: each skipped transaction is its own note under the code a CSV
    /// row gets for the same reason, located by its position among all of
    /// the snapshot's transactions and its id. The `SimpleFIN` reader lists
    /// the accounts by id (`ACT-0` before `ACT-1`), each account's
    /// transactions as the file does; an unmapped account's count too.
    #[test]
    fn test_feed_to_entries_skips_are_per_transaction_with_locators() {
        let json = r#"{"errlist": [], "accounts": [
            {"id": "ACT-0", "currency": "USD", "balance": "0", "balance-date": 1796040000,
             "transactions": [
               {"id": "X", "posted": 1796040000, "amount": "-1.00", "description": "x"}]},
            {"id": "ACT-1", "currency": "USD", "balance": "-5.00", "balance-date": 1796040000,
             "transactions": [
               {"id": "P2", "posted": 0, "amount": "-2.00", "description": "p",
                "transacted_at": 1796040000, "pending": true},
               {"id": "Z", "posted": 1796040000, "amount": "0.00", "description": "z"},
               {"id": "P1", "posted": 0, "amount": "-3.00", "description": "q",
                "transacted_at": 1796040000, "pending": true}]}]}"#;
        let out = convert(
            json,
            &map(&[("simplefin-id", "ACT-1"), ("simplefin-key", "one")]),
        );
        let skips: Vec<(ImportCode, Option<SourceRef>)> = out
            .notes
            .iter()
            .filter(|n| n.code.status() == ImportStatus::Skipped)
            .map(|n| (n.code, n.source.clone()))
            .collect();
        assert_eq!(
            skips,
            [
                (
                    ImportCode::Pending,
                    Some(SourceRef::transaction(4, Some("P1".to_string())))
                ),
                (
                    ImportCode::Pending,
                    Some(SourceRef::transaction(2, Some("P2".to_string())))
                ),
                (
                    ImportCode::ZeroAmount,
                    Some(SourceRef::transaction(3, Some("Z".to_string())))
                ),
            ],
            "{:?}",
            out.notes
        );
        assert!(
            out.notes
                .iter()
                .all(|n| n.code.status() != ImportStatus::Skipped
                    || (n.account.as_deref() == Some("Assets:Bank") && !n.is_warning()))
        );
        // About the snapshot, not a transaction.
        let unmapped = out
            .notes
            .iter()
            .find(|n| n.code == ImportCode::AccountUnmapped)
            .unwrap();
        assert_eq!(unmapped.source, None);
        assert!(unmapped.is_warning());
    }

    #[test]
    fn test_feed_to_entries_stale_balance_is_noted_not_checked() {
        // Balance on 2026-11-29, newest posted transaction on 2026-11-30.
        let out = convert(
            &feed(1_795_953_600, TXN),
            &map(&[("simplefin-id", "ACT-1"), ("simplefin-key", "one")]),
        );
        assert!(out.balances.is_empty());
        assert!(
            out.notes
                .iter()
                .any(|n| n.code == ImportCode::BalanceOmittedStale
                    && n.message
                        .contains("before its newest posted transaction (2026-11-30)")),
            "{:?}",
            out.notes
        );
    }

    #[test]
    fn test_feed_to_entries_invert_negates_amounts_and_balance() {
        let mut m = map(&[("simplefin-id", "ACT-1"), ("simplefin-key", "one")]);
        m.mapped[0].invert = true;
        let out = convert(&feed(1_796_040_000, TXN), &m);
        assert_eq!(out.balances[0].amount, Decimal::new(500, 2));
        let Directive::Transaction(t) = &out.entries[0].directive else {
            unreachable!()
        };
        // C was +1.00: inverted, it is money out, so its contra is an expense.
        assert_eq!(
            t.postings[0].amount().unwrap().number,
            Decimal::NEGATIVE_ONE
        );
        assert_eq!(t.postings[1].account.as_str(), "Expenses:Unknown");
    }

    /// The memo of the one converted entry of a feed whose transaction has
    /// this description, payee and memo.
    fn memo_of(description: &str, payee: Option<&str>, memo: &str) -> Option<MetaValue> {
        let txn = serde_json::json!({"id": "T", "posted": 1_796_040_000, "amount": "-5.00",
            "description": description, "payee": payee, "memo": memo});
        let out = convert(
            &feed(1_796_040_000, &txn.to_string()),
            &map(&[("simplefin-id", "ACT-1"), ("simplefin-key", "one")]),
        );
        let Directive::Transaction(t) = &out.entries[0].directive else {
            unreachable!()
        };
        t.meta.get(MEMO_KEY).cloned()
    }

    #[test]
    fn test_contra_for_defaults_by_type_overrides_and_rules() {
        let options = ConvertOptions::new(jiff::tz::TimeZone::UTC, "2026-12-10".parse().unwrap());
        let account = |name: &str| rustledger_ops::feed::FeedAccount {
            account: name.to_string(),
            source_id: "ACT-1".into(),
            connection: None,
            key: "k".into(),
            invert: false,
            currency: None,
            default_credit: None,
            default_debit: None,
        };
        let (card, bank) = (account("Liabilities:Card"), account("Assets:Bank"));
        let contra = |a: &rustledger_ops::feed::FeedAccount, cents: i64| {
            contra_for(None, a, Decimal::new(cents, 2), &options)
        };
        // Decision 30: a payment onto a liability is a transfer; a charge an
        // expense; on an asset, money in is income and out an expense.
        assert_eq!(
            contra(&card, 30000),
            ("Assets:Transfers".to_string(), ContraSource::Default)
        );
        assert_eq!(contra(&card, -500).0, "Expenses:Unknown");
        assert_eq!(contra(&bank, 30000).0, "Income:Unknown");
        assert_eq!(contra(&bank, -500).0, "Expenses:Unknown");
        // `option "name_liabilities"` decides what a liability is.
        let mut renamed = options.clone();
        renamed.account_types.liabilities = "Schulden".into();
        assert_eq!(
            contra_for(None, &account("Schulden:Karte"), Decimal::ONE, &renamed).0,
            "Assets:Transfers"
        );
        assert_eq!(
            contra_for(None, &card, Decimal::ONE, &renamed).0,
            "Income:Unknown"
        );
        // The account's own overrides come next ...
        let mut own = card;
        own.default_credit = Some("Income:Refunds".into());
        own.default_debit = Some("Expenses:Card".into());
        assert_eq!(
            contra(&own, 30000),
            ("Income:Refunds".to_string(), ContraSource::Override)
        );
        assert_eq!(contra(&own, -500).0, "Expenses:Card");
        // ... and a rule wins over both.
        let rule = rustledger_ops::categorize::RuleMatch {
            account: "Expenses:Fees".into(),
            rule_name: None,
            method: rustledger_ops::enrichment::CategorizationMethod::Rule,
            confidence: 1.0,
        };
        assert_eq!(
            contra_for(Some(rule), &own, Decimal::ONE, &options),
            ("Expenses:Fees".to_string(), ContraSource::Rule)
        );
    }

    #[test]
    fn test_feed_to_entries_memo_only_when_it_adds_information() {
        // Empty: nothing.
        assert_eq!(memo_of("CORNER GROCER", Some("Corner Grocer"), ""), None);
        assert_eq!(memo_of("CORNER GROCER", Some("Corner Grocer"), "   "), None);
        // The description or the payee again, in any case: nothing.
        assert_eq!(
            memo_of("CORNER GROCER", Some("Corner Grocer"), "CORNER GROCER"),
            None
        );
        assert_eq!(
            memo_of("CORNER GROCER", Some("Corner Grocer"), "corner grocer "),
            None
        );
        assert_eq!(
            memo_of("CORNER GROCER #12", None, "corner grocer #12"),
            None
        );
        // Something new: kept, as written.
        assert_eq!(
            memo_of("CORNER GROCER", Some("Corner Grocer"), "Store 12, aisle 4"),
            Some(MetaValue::String("Store 12, aisle 4".into()))
        );
    }

    /// Two connections each with an account `"1"`, of 1.00 and 2.00.
    const TWO_CONNECTIONS: &str = r#"{"errlist": [], "accounts": [
        {"id": "1", "name": "Bank A", "conn_id": "CON-A", "currency": "USD", "balance": "-1.00",
         "balance-date": 1796040000, "transactions": [
           {"id": "T", "posted": 1796040000, "amount": "-1.00", "description": "a"}]},
        {"id": "1", "name": "Bank B", "conn_id": "CON-B", "currency": "USD", "balance": "-2.00",
         "balance-date": 1796040000, "transactions": [
           {"id": "T", "posted": 1796040000, "amount": "-2.00", "description": "b"}]}]}"#;

    #[test]
    fn test_feed_to_entries_same_id_under_two_connections_needs_the_connection() {
        // No connection on the `open`: which account is meant is a guess.
        let out = convert(
            TWO_CONNECTIONS,
            &map(&[("simplefin-id", "1"), ("simplefin-key", "one")]),
        );
        assert_eq!(
            out.errors,
            [
                "Assets:Bank: `simplefin-id: \"1\"` is listed under 2 connections in this \
              snapshot: \"CON-A\" (Bank A) and \"CON-B\" (Bank B); add \
              `simplefin-connection: \"<connection id>\"` to the `open` of Assets:Bank to \
              say which one it is"
            ]
        );
        // With it, only that connection's account imports.
        let out = convert(
            TWO_CONNECTIONS,
            &map(&[
                ("simplefin-id", "1"),
                ("simplefin-key", "one"),
                ("simplefin-connection", "CON-B"),
            ]),
        );
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert_eq!(out.entries.len(), 1);
        let Directive::Transaction(t) = &out.entries[0].directive else {
            unreachable!()
        };
        assert_eq!(t.narration.as_str(), "b");
        assert_eq!(out.balances[0].amount, Decimal::new(-200, 2));
        // The other connection's account is unmapped, and the note says how
        // to map it.
        assert!(
            out.notes
                .iter()
                .any(|n| n.code == ImportCode::AccountUnmappedDetail
                    && n.message.contains("\"1\" (Bank A, connection \"CON-A\")")
                    && n.message.contains("`simplefin-connection: \"CON-A\"`")),
            "{:?}",
            out.notes
        );
    }

    #[test]
    fn test_feed_to_entries_future_balance_is_never_today() {
        // Account A's balance (2026-12-09) agrees; B's is dated 2027-01-15,
        // after today (2026-12-10). A's must still be checked.
        let json = r#"{"errors": [], "accounts": [
            {"id": "A", "currency": "USD", "balance": "-5.00", "balance-date": 1796817600,
             "transactions": [
               {"id": "T", "posted": 1796817600, "amount": "-5.00", "description": "x"}]},
            {"id": "B", "currency": "USD", "balance": "0", "balance-date": 1800014400,
             "transactions": []}]}"#;
        let mut a = Open::new("2020-01-01".parse().unwrap(), "Assets:A");
        a.meta.insert("simplefin-id", MetaValue::String("A".into()));
        a.meta
            .insert("simplefin-key", MetaValue::String("a".into()));
        let mut b = Open::new("2020-01-01".parse().unwrap(), "Assets:B");
        b.meta.insert("simplefin-id", MetaValue::String("B".into()));
        b.meta
            .insert("simplefin-key", MetaValue::String("b".into()));
        let m =
            FeedAccountMap::from_directives("simplefin", &[Directive::Open(a), Directive::Open(b)]);
        let out = convert(json, &m);
        assert!(
            !out.notes
                .iter()
                .any(|n| n.code == ImportCode::BalanceOmittedStale),
            "{:?}",
            out.notes
        );
        let checked: Vec<&str> = out.balances.iter().map(|b| b.account.as_str()).collect();
        assert_eq!(checked, ["Assets:A", "Assets:B"]);
        assert!(
            out.notes
                .iter()
                .any(|n| n.code == ImportCode::BalanceFutureDate
                    && n.message.contains("dated 2027-01-15, after today")),
            "{:?}",
            out.notes
        );
    }

    #[test]
    fn test_feed_to_entries_not_refreshed_names_only_its_own_connection() {
        let json = r#"{"errlist": [
              {"code": "con.auth", "msg": "reauth", "conn_id": "CON-2"},
              {"code": "act.x", "msg": "gone", "conn_id": "CON-3", "account_id": "ACT-9"}],
            "accounts": []}"#;
        let open = |account: &str, meta: &[(&str, &str)]| {
            let mut o = Open::new("2020-01-01".parse().unwrap(), account);
            for (k, v) in meta {
                o.meta.insert(*k, MetaValue::String((*v).to_string()));
            }
            Directive::Open(o)
        };
        let m = FeedAccountMap::from_directives(
            "simplefin",
            &[
                // Its `open` names a connection that did not fail.
                open(
                    "Assets:A",
                    &[
                        ("simplefin-id", "ACT-1"),
                        ("simplefin-key", "a"),
                        ("simplefin-connection", "CON-1"),
                    ],
                ),
                // Its `open` names the failed connection.
                open(
                    "Assets:B",
                    &[
                        ("simplefin-id", "ACT-2"),
                        ("simplefin-key", "b"),
                        ("simplefin-connection", "CON-2"),
                    ],
                ),
                // An error names the account itself.
                open(
                    "Assets:C",
                    &[("simplefin-id", "ACT-9"), ("simplefin-key", "c")],
                ),
                // Nothing says which connection it is on.
                open(
                    "Assets:D",
                    &[("simplefin-id", "ACT-4"), ("simplefin-key", "d")],
                ),
            ],
        );
        let out = convert(json, &m);
        let message = |account: &str| -> String {
            out.notes
                .iter()
                .find(|n| {
                    n.code == ImportCode::AccountNotRefreshed
                        && n.account.as_deref() == Some(account)
                })
                .map(|n| n.message.clone())
                .unwrap_or_default()
        };
        assert_eq!(
            message("Assets:A"),
            "Assets:A (simplefin-id: \"ACT-1\") is not in this snapshot, so it was not refreshed"
        );
        assert!(
            message("Assets:B").ends_with("; simplefin reported errors for its connection CON-2"),
            "{}",
            message("Assets:B")
        );
        assert!(
            message("Assets:C").ends_with("; simplefin reported errors for its connection CON-3"),
            "{}",
            message("Assets:C")
        );
        assert!(
            message("Assets:D").ends_with(
                "; simplefin reported errors for connection(s) CON-2, CON-3, and it may be on \
                 one (`simplefin-connection:` on its `open` says which)"
            ),
            "{}",
            message("Assets:D")
        );
    }

    #[test]
    fn test_feed_to_entries_soft_balance_carries_every_pending_amount() {
        let json = r#"{"errors": [], "accounts": [{"id": "ACT-1", "currency": "USD",
            "balance": "-89.00", "balance-date": 1796817600, "transactions": [
              {"id": "P1", "posted": 0, "amount": "-88.00", "description": "fuel",
               "transacted_at": 1796680800, "pending": true},
              {"id": "P2", "posted": 0, "amount": "-1.00", "description": "hold",
               "transacted_at": 1796680800, "pending": true}]}]}"#;
        let mut m = map(&[("simplefin-id", "ACT-1"), ("simplefin-key", "one")]);
        m.mapped[0].invert = true;
        // Skipped (no --include-pending), yet still carried, in the
        // ledger's sign.
        let out = convert(json, &m);
        assert!(out.entries.is_empty());
        assert_eq!(
            out.balances[0].pending,
            [Decimal::new(8800, 2), Decimal::new(100, 2)]
        );
    }
}
