//! Statement verification: does a ledger period agree with the bank's
//! statement for it? (**Experimental**, the read-only first step of #3399.)
//!
//! The model (#3399, and the ingestion decisions behind it):
//!
//! - A **statement** is declared in one of two forms, which verify alike:
//!   - a `document` directive with a `rledger-statement-start:` date
//!     ([`STATEMENT_START_KEY`]), carrying exactly one link, the statement's
//!     link (decision 6);
//!   - a `custom "rledger-statement"` directive (decision 51), which
//!     Beancount does not check against the filesystem:
//!
//!     ```text
//!     2026-11-30 custom "rledger-statement" "stmt-card-2026-11" Liabilities:Card
//!       rledger-statement-start: 2026-11-01
//!       rledger-statement-record: "statements/card-2026-11.json"
//!       rledger-statement-pdf: "private/card-2026-11.pdf"
//!     ```
//!
//!     Its two values are the link (a string, without `^`) and the account,
//!     in that order. `rledger-statement-start:` is required,
//!     `rledger-statement-record:` names the statement-record file (the
//!     evidence, resolved like a `document` path), and
//!     `rledger-statement-pdf:` optionally names the PDF.
//!
//!   Either way the period runs from the start date to the directive's
//!   date, both inclusive.
//! - The statement's **closing balance** is a `balance` assertion dated the
//!   day after the period ends. Beancount does not allow links on `balance`,
//!   so the assertion names its statement with `rledger-statement: "<link>"`
//!   metadata ([`STATEMENT_BALANCE_KEY`]).
//! - Every key rledger itself defines is prefixed `rledger-` (decision 54),
//!   so a user's own `statement:` or `transacted:` notes are never misread.
//! - An entry is **settled** for an account when one of its links names a
//!   statement document of that account, **provisional** when it carries a
//!   feed link ([`FEED_LINK_PREFIXES`]) and no such statement link, and
//!   **unaccounted** otherwise.
//! - Each statement is verified on its own account: its lines are matched
//!   one to one against the period's entries ([`match_lines`]), and the
//!   balance must hold. Settlement is all or nothing
//!   ([`StatementReport::would_settle`]).
//!
//! Everything here is pure: the caller loads the ledger and reads each
//! statement's evidence file, and gets a typed [`VerifyReport`] back. Nothing
//! is written here: `rledger settle` adds the statement links, for the entries
//! [`StatementReport::settles`] names, through the parser's `header_edit`.

use std::collections::{BTreeMap, BTreeSet};

use rust_decimal::Decimal;
use rustledger_core::{Directive, MetaValue, NaiveDate, Transaction};

use crate::reconcile::{account_tree_total, transaction_tree_total};

/// The default date tolerance, in days, between a statement line and the
/// entry it matches.
pub const DEFAULT_DATE_TOLERANCE_DAYS: u32 = 3;

/// The metadata key that marks a `document` as a statement, holding the
/// first day of its period (also required on a `custom "rledger-statement"`).
pub const STATEMENT_START_KEY: &str = "rledger-statement-start";

/// The metadata key on a closing `balance` assertion naming the statement it
/// belongs to (the statement's link, with or without the leading `^`).
pub const STATEMENT_BALANCE_KEY: &str = "rledger-statement";

/// The `custom` directive type declaring a statement without a `document`
/// (decision 51).
pub const CUSTOM_STATEMENT_TYPE: &str = "rledger-statement";

/// The metadata key on a `custom "rledger-statement"` naming its
/// statement-record file.
pub const STATEMENT_RECORD_KEY: &str = "rledger-statement-record";

/// The metadata key on a `custom "rledger-statement"` naming its PDF.
pub const STATEMENT_PDF_KEY: &str = "rledger-statement-pdf";

/// The metadata key holding a feed entry's customer-action (purchase) date.
pub const TRANSACTED_KEY: &str = "rledger-transacted";

/// The `open` metadata key that maps a ledger account to a `SimpleFIN`
/// account id (#3397).
pub const SIMPLEFIN_ID_KEY: &str = "simplefin-id";

/// The `open` metadata key naming the account's id on its statements, for
/// sources other than `SimpleFIN` (decision 22).
pub const STATEMENT_ID_KEY: &str = "rledger-statement-id";

/// Link prefixes that mark a feed link. A link with one of these prefixes
/// makes an entry provisional unless a statement link settles it.
pub const FEED_LINK_PREFIXES: &[&str] = &["simplefin-"];

/// A statement found in the ledger, declared by a `document` or a
/// `custom "rledger-statement"` directive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementDoc {
    /// Index of the declaring directive in the entries given to
    /// [`find_statements`].
    pub index: usize,
    /// The account the statement is for.
    pub account: String,
    /// The statement's link (without `^`).
    pub link: String,
    /// First day of the period (`rledger-statement-start:`).
    pub start: NaiveDate,
    /// Last day of the period (the directive's date).
    pub end: NaiveDate,
    /// The evidence file's path, as written in the ledger: the `document`'s
    /// path, or a custom statement's `rledger-statement-record:` (empty when
    /// it has none).
    pub path: String,
}

/// How a statement is declared in the ledger.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "kebab-case"))]
pub enum StatementForm {
    /// A `document` with `rledger-statement-start:`.
    Document,
    /// A `custom "rledger-statement"` directive.
    Custom,
}

/// A statement declaration (`rledger-statement-start:` or `custom "rledger-statement"`) that is not a usable statement.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct DocumentProblem {
    /// Index of the `document` directive in the entries.
    #[cfg_attr(feature = "serde", serde(skip))]
    pub index: usize,
    /// Where the directive is (`file:line`), filled in by the caller.
    pub location: Option<String>,
    /// The document's account.
    pub account: String,
    /// What is wrong with it.
    pub message: String,
}

/// The statements of a ledger, from [`find_statements`].
#[derive(Debug, Clone, Default)]
pub struct StatementIndex {
    /// Usable statements, sorted by account, then period.
    pub statements: Vec<StatementDoc>,
    /// Statement documents that could not be used.
    pub problems: Vec<DocumentProblem>,
    by_link: BTreeMap<String, usize>,
    /// Custom-form statements, by link, with their PDF path if any.
    custom: BTreeMap<String, Option<String>>,
}

impl StatementIndex {
    /// The statement whose link is `link`, if any.
    #[must_use]
    pub fn by_link(&self, link: &str) -> Option<&StatementDoc> {
        self.by_link.get(link).map(|&i| &self.statements[i])
    }

    /// How `stmt` is declared.
    #[must_use]
    pub fn form(&self, stmt: &StatementDoc) -> StatementForm {
        if self.custom.contains_key(&stmt.link) {
            StatementForm::Custom
        } else {
            StatementForm::Document
        }
    }

    /// The PDF a custom statement names (`rledger-statement-pdf:`), if any.
    #[must_use]
    pub fn pdf(&self, stmt: &StatementDoc) -> Option<&str> {
        self.custom.get(&stmt.link).and_then(|p| p.as_deref())
    }

    /// The statement of `account` that one of `links` names, if any: the
    /// statement that settles an entry carrying `links` on `account`.
    ///
    /// The one rule for it: `verify` judges each entry by it, and `rledger
    /// settle --prune-feed-links` asks it whether an entry is settled for
    /// every feed account it posts to.
    #[must_use]
    pub fn settling<'a>(
        &self,
        links: impl IntoIterator<Item = &'a str>,
        account: &str,
    ) -> Option<&StatementDoc> {
        links
            .into_iter()
            .filter_map(|l| self.by_link(l))
            .find(|s| s.account == account)
    }
}

/// How many statements `entries` declare: `document`s carrying
/// `rledger-statement-start:` and `custom "rledger-statement"` directives,
/// usable or not. One cheap pass, for `rledger check`'s hint (decision 50).
#[must_use]
pub fn count_statement_declarations<'a>(entries: impl IntoIterator<Item = &'a Directive>) -> usize {
    entries
        .into_iter()
        .filter(|d| match d {
            Directive::Document(doc) => doc.meta.contains_key(STATEMENT_START_KEY),
            Directive::Custom(c) => c.custom_type == CUSTOM_STATEMENT_TYPE,
            _ => false,
        })
        .count()
}

/// A statement as declared, before the checks every form shares.
struct Declared {
    account: String,
    link: Option<String>,
    links_found: usize,
    start: Option<Result<NaiveDate, String>>,
    end: NaiveDate,
    path: String,
    pdf: Option<String>,
    form: StatementForm,
}

/// The statement `d` declares, if it declares one.
fn declared(d: &Directive) -> Option<Result<Declared, (String, String)>> {
    let start_of = |meta: &rustledger_core::MetaMap| match meta.get(STATEMENT_START_KEY) {
        None => None,
        Some(MetaValue::Date(date)) => Some(Ok(*date)),
        Some(other) => Some(Err(other.to_string())),
    };
    match d {
        Directive::Document(doc) => {
            let start = start_of(&doc.meta)?;
            let links: Vec<&str> = doc
                .links
                .iter()
                .map(rustledger_core::Link::as_str)
                .collect();
            Some(Ok(Declared {
                account: doc.account.as_str().to_string(),
                link: (links.len() == 1).then(|| links[0].to_string()),
                links_found: links.len(),
                start: Some(start),
                end: doc.date,
                path: doc.path.clone(),
                pdf: None,
                form: StatementForm::Document,
            }))
        }
        Directive::Custom(c) if c.custom_type == CUSTOM_STATEMENT_TYPE => {
            let (link, account) = match c.values.as_slice() {
                [MetaValue::String(link), MetaValue::Account(account)] => {
                    (link.strip_prefix('^').unwrap_or(link).to_string(), account)
                }
                _ => {
                    return Some(Err((
                        // Any account among the values, so `--account` still
                        // shows the problem; empty when there is none.
                        c.values
                            .iter()
                            .find_map(|v| match v {
                                MetaValue::Account(a) => Some(a.as_str().to_string()),
                                _ => None,
                            })
                            .unwrap_or_default(),
                        format!(
                            "`custom \"{CUSTOM_STATEMENT_TYPE}\"` takes two values, the link as a string and the account: `custom \"{CUSTOM_STATEMENT_TYPE}\" \"<link>\" <Account>`"
                        ),
                    )));
                }
            };
            let string = |key: &str| match c.meta.get(key) {
                Some(MetaValue::String(s)) => Some(s.clone()),
                _ => None,
            };
            Some(Ok(Declared {
                account: account.as_str().to_string(),
                link: Some(link),
                links_found: 1,
                start: start_of(&c.meta),
                end: c.date,
                path: string(STATEMENT_RECORD_KEY).unwrap_or_default(),
                pdf: string(STATEMENT_PDF_KEY),
                form: StatementForm::Custom,
            }))
        }
        _ => None,
    }
}

/// Find the statements among `entries`, in either form (see the module
/// docs).
///
/// A declaration is a statement when its start date is a date no later
/// than the directive's date and it has exactly one link that no earlier
/// statement already uses. Any other is reported in
/// [`StatementIndex::problems`].
#[must_use]
pub fn find_statements(entries: &[&Directive]) -> StatementIndex {
    let mut index = StatementIndex::default();
    let mut found = Vec::new();
    let mut seen_links = BTreeSet::new();
    for (i, d) in entries.iter().enumerate() {
        let decl = match declared(d) {
            None => continue,
            Some(Ok(decl)) => decl,
            Some(Err((account, message))) => {
                index.problems.push(DocumentProblem {
                    index: i,
                    location: None,
                    account,
                    message,
                });
                continue;
            }
        };
        let mut problem = |message: String| {
            index.problems.push(DocumentProblem {
                index: i,
                location: None,
                account: decl.account.clone(),
                message,
            });
        };
        let start = match decl.start {
            Some(Ok(start)) => start,
            Some(Err(found)) => {
                problem(format!(
                    "`{STATEMENT_START_KEY}:` must be a date, found {found}"
                ));
                continue;
            }
            None => {
                problem(format!(
                    "a `custom \"{CUSTOM_STATEMENT_TYPE}\"` needs `{STATEMENT_START_KEY}:`"
                ));
                continue;
            }
        };
        if start > decl.end {
            problem(format!(
                "`{STATEMENT_START_KEY}: {start}` is after the statement's date {}",
                decl.end
            ));
            continue;
        }
        let Some(link) = decl.link else {
            problem(format!(
                "a statement document carries exactly one link, found {}",
                decl.links_found
            ));
            continue;
        };
        if !seen_links.insert(link.clone()) {
            problem(format!("^{link} is already the link of another statement"));
            continue;
        }
        if decl.form == StatementForm::Custom {
            index.custom.insert(link.clone(), decl.pdf);
        }
        found.push(StatementDoc {
            index: i,
            account: decl.account,
            link,
            start,
            end: decl.end,
            path: decl.path,
        });
    }
    found.sort_by(|a, b| (&a.account, a.start, a.end).cmp(&(&b.account, b.start, b.end)));
    index.by_link = found
        .iter()
        .enumerate()
        .map(|(i, s)| (s.link.clone(), i))
        .collect();
    index.statements = found;
    index
}

/// One line of a statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementLine {
    /// The line's (posting) date.
    pub date: NaiveDate,
    /// Signed amount: positive is money (or units) into the account.
    pub amount: Decimal,
    /// The line's commodity: a currency, or a security counted in units.
    pub commodity: String,
    /// The bank's description.
    pub description: String,
    /// The bank's id for the line, when it gives one.
    pub id: Option<String>,
    /// Its purchase date, when the statement gives one: matched as well as
    /// `date` (decision 27).
    pub transacted: Option<NaiveDate>,
}

/// A statement's opening and closing balance in one commodity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommodityBalance {
    /// The commodity: a currency, or a security counted in units.
    pub commodity: String,
    /// Balance at the start of the period.
    pub opening: Decimal,
    /// Balance at the end of the period.
    pub closing: Decimal,
}

/// Where a statement says it comes from: its source and its id for the
/// account, checked against the ledger account's id (decision 22).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementSource {
    /// The source, e.g. `simplefin`.
    pub source: String,
    /// The source's id for the account.
    pub account_id: String,
}

/// What a statement's evidence file says.
///
/// A statement covers one or more commodities (decision 21): matching and
/// the balance check run for each, and the statement settles only if every
/// one passes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementEvidence {
    /// First day of the period, as the file states it.
    pub start: NaiveDate,
    /// Last day of the period, as the file states it.
    pub end: NaiveDate,
    /// One opening and closing balance per commodity the statement covers.
    pub balances: Vec<CommodityBalance>,
    /// The statement's lines, in any of its commodities; empty for a
    /// balance-only statement.
    pub lines: Vec<StatementLine>,
    /// The account id the statement names, if any.
    pub source: Option<StatementSource>,
}

/// The feed's coverage, for the feed-gap check.
///
/// Each account is judged by its own window: how far back the feed reached
/// for one account says nothing about another, and borrowing it hides gaps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedCoverage {
    /// The earliest posted date of any transaction in the feed, for the
    /// report only; never used to bound an account's gap.
    pub start: Option<NaiveDate>,
    /// The feed's account ids (matched against `simplefin-id:` on `open`).
    pub account_ids: BTreeSet<String>,
    /// Where each account's window starts, by feed account id. An account
    /// in the feed without an entry here has no transactions, so its
    /// window, and any gap, cannot be bounded.
    pub windows: BTreeMap<String, FeedWindowStart>,
}

/// Where one account's feed window starts, and how that was found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct FeedWindowStart {
    /// The first day the feed covers for the account.
    pub start: NaiveDate,
    /// Where `start` comes from.
    pub source: WindowSource,
}

/// Where an account's feed window comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[cfg_attr(feature = "serde", serde(rename_all = "kebab-case"))]
pub enum WindowSource {
    /// The request window the snapshot records.
    RequestWindow,
    /// Inferred from the account's own earliest posted transaction.
    EarliestTransaction,
}

impl WindowSource {
    /// How the report describes the source.
    #[must_use]
    pub const fn describe(self) -> &'static str {
        match self {
            Self::RequestWindow => "from the snapshot's recorded request window",
            Self::EarliestTransaction => "inferred from this account's earliest transaction",
        }
    }
}

/// Options for [`verify`].
#[derive(Debug, Clone)]
pub struct VerifyOptions {
    /// How many days a line's date may be from its entry's date.
    pub date_tolerance_days: u32,
    /// Verify only this account.
    pub account: Option<String>,
    /// The ledger's `tolerance_multiplier` option, for the closing balance's
    /// tolerance ([`rustledger_booking::balance_tolerance`]).
    pub tolerance_multiplier: Decimal,
}

impl Default for VerifyOptions {
    fn default() -> Self {
        Self {
            date_tolerance_days: DEFAULT_DATE_TOLERANCE_DAYS,
            account: None,
            tolerance_multiplier: rustledger_booking::DEFAULT_TOLERANCE_MULTIPLIER,
        }
    }
}

/// A statement line, as reported.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct LineRef {
    /// 1-based position of the line in the statement.
    pub line: usize,
    /// The line's date.
    pub date: NaiveDate,
    /// The line's amount.
    pub amount: Decimal,
    /// The line's commodity.
    pub commodity: String,
    /// The line's description.
    pub description: String,
    /// The bank's id for the line.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub id: Option<String>,
}

/// A ledger entry, as reported.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct EntryRef {
    /// Index of the transaction in the entries given to [`verify`].
    #[cfg_attr(feature = "serde", serde(skip))]
    pub index: usize,
    /// Where the transaction is (`file:line`), filled in by the caller.
    pub location: Option<String>,
    /// The transaction's date.
    pub date: NaiveDate,
    /// Its `transacted:` date, when it has one.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub transacted: Option<NaiveDate>,
    /// Net amount (units, for a security) it posts to the statement's
    /// account in `commodity`.
    pub amount: Decimal,
    /// The commodity of `amount`.
    pub commodity: String,
    /// Payee and narration, as one description.
    pub description: String,
    /// The transaction's links, sorted.
    pub links: Vec<String>,
}

/// A statement line and the entry it matched.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct MatchedPair {
    /// The statement line.
    pub line: LineRef,
    /// The entry.
    pub entry: EntryRef,
    /// Entry date minus line date, in days (between their closest dates,
    /// when either side also has a purchase date).
    pub days_apart: i64,
    /// Whether the line is one of several identical lines (same dates and
    /// amount) paired with identical entries, where the pairing among them
    /// could have gone another way: any pairing links the same entries.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "std::ops::Not::not"))]
    pub interchangeable: bool,
}

/// A missing line and an extra entry that are probably one transaction.
///
/// They have the same amount and commodity, and dates further apart than
/// the date tolerance but within twice it. Only a hint: they stay missing
/// and extra, and the statement does not settle.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct NearMiss {
    /// The missing statement line.
    pub line: LineRef,
    /// The extra entry.
    pub entry: EntryRef,
    /// Entry date minus line date, in days.
    pub days_apart: i64,
}

/// Lines and entries that could pair up in more than one way, reported
/// instead of guessed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct AmbiguousGroup {
    /// The statement lines.
    pub lines: Vec<LineRef>,
    /// The entries they could each match.
    pub entries: Vec<EntryRef>,
}

/// The balance check of one statement in one commodity.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct BalanceResult {
    /// The commodity checked (a currency, or a security in units).
    pub currency: String,
    /// The statement's opening balance.
    pub statement_opening: Decimal,
    /// The ledger's balance at the start of the period.
    pub ledger_opening: Decimal,
    /// The statement's closing balance (expected).
    pub expected: Decimal,
    /// The ledger's balance at the end of the period (actual).
    pub actual: Decimal,
    /// `actual - expected`.
    pub difference: Decimal,
    /// The largest difference that still holds: the tolerance `rledger
    /// check` gives the closing `balance` assertion.
    pub tolerance: Decimal,
    /// Whether the closing balance holds (`|difference| <= tolerance`).
    pub holds: bool,
}

/// The verification of one statement.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct StatementReport {
    /// The statement's link.
    pub link: String,
    /// The evidence file's path, as written in the ledger (see
    /// [`StatementDoc::path`]).
    pub document: String,
    /// How the statement is declared.
    pub declared_by: StatementForm,
    /// The PDF a custom statement names, if any.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub pdf: Option<String>,
    /// Whether that PDF exists, filled in by the caller (`None` when there
    /// is no PDF or it was not looked for). A missing PDF is reported, not
    /// failed: the required-or-optional policy (decision 46) is not
    /// implemented yet.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Option::is_none"))]
    pub pdf_present: Option<bool>,
    /// First day of the period.
    pub start: NaiveDate,
    /// Last day of the period.
    pub end: NaiveDate,
    /// Why the statement's evidence could not be read, if it could not.
    pub error: Option<String>,
    /// Number of statement lines (`None` without evidence; `0` for a
    /// balance-only statement).
    pub lines: Option<usize>,
    /// Entries in the period that already carry this statement's link.
    pub already_linked: usize,
    /// Lines matched to an entry.
    pub matched: Vec<MatchedPair>,
    /// Lines with no entry.
    pub missing: Vec<LineRef>,
    /// Entries with no line.
    pub extra: Vec<EntryRef>,
    /// For a statement without lines (balance only): the period's entries,
    /// per commodity, whose sum is checked against the statement's movement
    /// in that commodity. They are what the statement settles, as the
    /// matched entries are for one with lines.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Vec::is_empty"))]
    pub by_sum: Vec<EntryRef>,
    /// Lines and entries that could not be paired without guessing.
    pub ambiguous: Vec<AmbiguousGroup>,
    /// Entries posting to the account in the period in a commodity the
    /// statement does not cover. Never ignored: each one stops settlement.
    pub not_covered: Vec<EntryRef>,
    /// Missing lines and extra entries that are probably the same
    /// transaction, just outside the date tolerance: a hint only.
    pub near_misses: Vec<NearMiss>,
    /// The balance check, one per commodity of the statement (empty without
    /// evidence).
    pub balances: Vec<BalanceResult>,
    /// Whether the statement's account id agrees with the ledger's.
    pub account_id: AccountIdCheck,
    /// Anything else that stops the statement from settling.
    pub issues: Vec<String>,
    /// The closing `balance` assertions the ledger lacks, one per commodity
    /// that lacks one (also described in [`Self::issues`]): what to add.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "Vec::is_empty"))]
    pub missing_closing: Vec<MissingClosing>,
    /// Whether settling would link the statement now: every line matched
    /// exactly one entry, no entry is left over or not covered, the balance
    /// holds in every commodity, and nothing in `issues`.
    pub would_settle: bool,
}

/// The statement's account id against the ledger account's (decision 22).
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[cfg_attr(
    feature = "serde",
    serde(
        tag = "status",
        rename_all = "kebab-case",
        rename_all_fields = "snake_case"
    )
)]
pub enum AccountIdCheck {
    /// Both sides name the account, and they agree.
    Agrees {
        /// The `open` metadata key compared (`simplefin-id` or
        /// `rledger-statement-id`).
        key: String,
        /// The id.
        id: String,
    },
    /// Both sides name the account, and they disagree: a hard error, and
    /// the statement is not checked further.
    Mismatch {
        /// The `open` metadata key compared.
        key: String,
        /// The statement's id.
        statement_id: String,
        /// The ledger's id.
        ledger_id: String,
    },
    /// One side has no id, so nothing was compared.
    Skipped {
        /// Which side had none.
        reason: String,
    },
}

impl StatementReport {
    /// The entries settling this statement links: when it
    /// [would settle](Self::would_settle), its matched entries (or, for a
    /// balance-only statement, [`Self::by_sum`]), including those that
    /// already carry its link; otherwise none, as settling is all or
    /// nothing.
    ///
    /// Each entry once, in report order: an entry with postings in several
    /// of the statement's commodities is matched (or summed) once per
    /// commodity, and is settled only when every commodity passes, which
    /// [`Self::would_settle`] requires.
    #[must_use]
    pub fn settles(&self) -> Vec<&EntryRef> {
        if !self.would_settle {
            return Vec::new();
        }
        let mut seen = BTreeSet::new();
        self.matched
            .iter()
            .map(|m| &m.entry)
            .chain(&self.by_sum)
            .filter(|e| seen.insert(e.index))
            .collect()
    }
}

/// A statement's closing `balance` assertion that the ledger lacks.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct MissingClosing {
    /// The assertion's date: the day after the period ends.
    pub date: NaiveDate,
    /// The statement's account.
    pub account: String,
    /// The statement's link, for the assertion's
    /// [`STATEMENT_BALANCE_KEY`] metadata.
    pub link: String,
    /// The closing balance, when the statement's file was read.
    pub amount: Option<Decimal>,
    /// Its currency, when the statement's file was read.
    pub currency: Option<String>,
    /// A `balance` on that date and account exists but does not name the
    /// statement: only its `statement:` metadata is missing.
    pub unnamed: bool,
}

/// Settlement status counts for one account.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct StatusCounts {
    /// Entries a statement of this account settles.
    pub settled: usize,
    /// Entries with a feed link and no statement link for this account.
    pub provisional: usize,
    /// Entries with neither.
    pub unaccounted: usize,
    /// Entries dated before the account's first statement, which are not
    /// judged.
    pub before_statements: usize,
}

/// A break in an account's chain of statements.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[cfg_attr(
    feature = "serde",
    serde(
        tag = "kind",
        rename_all = "kebab-case",
        rename_all_fields = "snake_case"
    )
)]
pub enum ChainIssue {
    /// Days between two statements that no statement covers.
    Gap {
        /// The statement before the gap.
        after: String,
        /// The statement after the gap.
        before: String,
        /// First uncovered day.
        from: NaiveDate,
        /// Last uncovered day.
        to: NaiveDate,
    },
    /// Two statements whose periods overlap.
    Overlap {
        /// The earlier statement.
        first: String,
        /// The later statement.
        second: String,
    },
    /// A statement whose opening balance is not the previous closing.
    OpeningMismatch {
        /// The statement whose opening is checked.
        statement: String,
        /// The commodity whose balances disagree.
        commodity: String,
        /// The statement before it.
        previous: String,
        /// The previous statement's closing balance.
        expected: Decimal,
        /// This statement's opening balance.
        actual: Decimal,
        /// `actual - expected`.
        difference: Decimal,
    },
}

/// Whether the feed reaches back to the account's last statement.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[cfg_attr(
    feature = "serde",
    serde(
        tag = "status",
        rename_all = "kebab-case",
        rename_all_fields = "snake_case"
    )
)]
pub enum FeedCheck {
    /// The account's feed window starts no later than the day after the
    /// last statement.
    Covered {
        /// The account's feed window.
        window: FeedWindowStart,
    },
    /// Days after the last statement that the account's feed window does
    /// not cover. It fails verification only when the window is the one the
    /// snapshot recorded ([`WindowSource::RequestWindow`]); a window
    /// inferred from the account's earliest transaction only says when the
    /// account was last active, so the gap is a warning (decision 26: a
    /// quiet account is normal). See [`FeedCheck::fails`].
    Gap {
        /// First uncovered day.
        from: NaiveDate,
        /// Last uncovered day.
        to: NaiveDate,
        /// The account's feed window.
        window: FeedWindowStart,
    },
    /// The account is in the feed with no transactions, so its window, and
    /// any gap, cannot be bounded. Another account's window is never
    /// borrowed. Reported only: it does not fail verification (decision 26).
    NoTransactions,
    /// The account has no `simplefin-id:` naming an account of the feed.
    NotInFeed,
}

impl FeedCheck {
    /// Whether this check fails the account: only a gap measured from the
    /// feed's recorded request window. A gap from an inferred window, an
    /// account with no feed transactions, and an account not in the feed
    /// are reported without failing (decision 26).
    #[must_use]
    pub fn fails(&self) -> bool {
        matches!(
            self,
            Self::Gap { window, .. } if window.source == WindowSource::RequestWindow
        )
    }
}

/// The verification of one account.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct AccountReport {
    /// The account.
    pub account: String,
    /// Whether everything about this account verifies.
    pub ok: bool,
    /// Its entries' settlement status.
    pub status: StatusCounts,
    /// Its statements, in period order.
    pub statements: Vec<StatementReport>,
    /// Breaks in its chain of statements.
    pub chain: Vec<ChainIssue>,
    /// The feed-gap check (`None` without a feed).
    pub feed: Option<FeedCheck>,
}

/// The result of [`verify`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct VerifyReport {
    /// Whether everything verifies: at least one statement, every one would
    /// settle, no chain break, no feed gap that fails ([`FeedCheck::fails`]),
    /// no unusable statement document.
    pub ok: bool,
    /// The date tolerance used, in days.
    pub date_tolerance_days: u32,
    /// The earliest posted date of any transaction in the feed, when a
    /// feed with transactions was given (for information: each account is
    /// judged by its own window, see [`AccountReport::feed`]).
    pub feed_start: Option<NaiveDate>,
    /// Statement documents that could not be used.
    pub problems: Vec<DocumentProblem>,
    /// Advice that does not fail verification, filled in by the caller
    /// (e.g. a statement document Beancount would also discover, decision
    /// 57).
    pub warnings: Vec<DocumentProblem>,
    /// One report per account with statements.
    pub accounts: Vec<AccountReport>,
}

/// The outcome of [`match_lines_dated`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LineMatching {
    /// `(line, entry)` index pairs that matched.
    pub matched: Vec<(usize, usize)>,
    /// The pairs of `matched` whose pairing could have gone another way
    /// among identical items: the line has an identical line (same dates
    /// and amount), the entry an identical entry, and the two pairs could
    /// be swapped. Any such choice links the same entries, so it changes
    /// nothing that settling would do.
    pub interchangeable: Vec<(usize, usize)>,
    /// Lines with no entry.
    pub missing: Vec<usize>,
    /// Entries with no line.
    pub extra: Vec<usize>,
    /// Groups of `(lines, entries)` that pair up in more than one way, with
    /// different entries linked.
    pub ambiguous: Vec<(Vec<usize>, Vec<usize>)>,
}

/// The union-find root of `x`, halving the path on the way.
const fn find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

/// Signed days from `a` to `b`, for reports (which side is later); the
/// matching itself measures with [`crate::matching::days_apart`].
fn days_between(a: NaiveDate, b: NaiveDate) -> i64 {
    // Civil dates span at most ~20 000 years, far inside i64 even in days.
    i64::from((b - a).get_days())
}

/// Signed days between the closest of a line's dates and an entry's (entry
/// minus line), for reports.
fn closest_days(line: &[NaiveDate], entry: &[NaiveDate]) -> i64 {
    line.iter()
        .flat_map(|a| entry.iter().map(move |b| days_between(*a, *b)))
        .min_by_key(|d| d.unsigned_abs())
        .unwrap_or_default()
}

/// [`match_lines_dated`] with one date per line and per entry.
#[must_use]
pub fn match_lines(
    lines: &[(NaiveDate, Decimal)],
    entries: &[(NaiveDate, Decimal)],
    tolerance_days: u32,
) -> LineMatching {
    let one = |keys: &[(NaiveDate, Decimal)]| -> Vec<(Vec<NaiveDate>, Decimal)> {
        keys.iter().map(|(d, a)| (vec![*d], *a)).collect()
    };
    match_lines_dated(&one(lines), &one(entries), tolerance_days)
}

/// Match statement lines to candidate entries by their dates and amounts.
///
/// Each is given as its dates and its amount: a line's posting date and its
/// `transacted` purchase date when the record gives one; an entry's date and
/// its `rledger-transacted:`.
///
/// A line and an entry can pair under the shared rule
/// ([`crate::matching::date_amount_match`], decision 27): their amounts are
/// equal and some date of the one is at most `tolerance_days` from some
/// date of the other. A pair's distance is the days between those closest
/// dates.
///
/// The result pairs as many lines as possible and, among the pairings that
/// do, takes one with the least total distance, so a same-day entry is
/// preferred to one three days away whatever order either side lists them
/// in. Then, decision 14:
///
/// - where every such best pairing links the same entries, the lines match,
///   even when the pairing among them varies (two identical $4.50 coffees on
///   one day and two identical entries); those pairs are listed in
///   [`LineMatching::interchangeable`] when the items swapped are identical;
/// - where two best pairings link different entries (one line and two
///   same-day entries of its amount), the lines and entries involved are
///   ambiguous, and nothing among them matches: which entry is right is
///   never guessed. Only those are ambiguous: one duplicated entry in a
///   month of daily identical charges makes that day's line ambiguous, not
///   the month's.
///
/// Lines left unpaired are missing; entries left unpaired are extra.
///
/// It runs in polynomial time (a min-cost maximum matching per group of
/// same-amount items, then one strongly-connected-components pass), so any
/// number of identical lines is fine.
#[must_use]
pub fn match_lines_dated(
    lines: &[(Vec<NaiveDate>, Decimal)],
    entries: &[(Vec<NaiveDate>, Decimal)],
    tolerance_days: u32,
) -> LineMatching {
    // The canonical date-and-amount rule extract's near-date dedup uses too
    // (decisions 25 and 27), so verify and extract agree on what is the
    // same transaction. Its day count is the pair's distance.
    let edges: Vec<Vec<(usize, u32)>> = lines
        .iter()
        .map(|(ld, la)| {
            entries
                .iter()
                .enumerate()
                .filter_map(|(j, (ed, ea))| {
                    crate::matching::date_amount_match(*la, ld, *ea, ed, tolerance_days)
                        .map(|days| (j, days))
                })
                .collect()
        })
        .collect();

    // Connected components over lines (0..n) and entries (n..n+m): each is
    // solved on its own.
    let n = lines.len();
    let mut parent: Vec<usize> = (0..n + entries.len()).collect();
    for (i, js) in edges.iter().enumerate() {
        for &(j, _) in js {
            let (a, b) = (find(&mut parent, i), find(&mut parent, n + j));
            parent[a] = b;
        }
    }
    let mut components: BTreeMap<usize, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        components.entry(root).or_default().0.push(i);
    }
    for j in 0..entries.len() {
        let root = find(&mut parent, n + j);
        components.entry(root).or_default().1.push(j);
    }

    let mut out = LineMatching::default();
    let mut local = vec![0; entries.len()];
    for (comp_lines, comp_entries) in components.into_values() {
        match (comp_lines.as_slice(), comp_entries.as_slice()) {
            ([], es) => out.extra.extend_from_slice(es),
            (ls, []) => out.missing.extend_from_slice(ls),
            ([l], [e]) => out.matched.push((*l, *e)),
            _ => {
                for (k, &e) in comp_entries.iter().enumerate() {
                    local[e] = k;
                }
                resolve_group(
                    &comp_lines,
                    &comp_entries,
                    &edges,
                    &local,
                    (lines, entries),
                    &mut out,
                );
            }
        }
    }
    out.matched.sort_unstable();
    out.interchangeable.sort_unstable();
    out.missing.sort_unstable();
    out.extra.sort_unstable();
    out.ambiguous.sort_unstable();
    out
}

/// One residual arc of [`resolve_group`]'s flow network (every capacity is
/// one, so an arc is open or used).
struct FlowArc {
    to: usize,
    cost: i64,
    open: bool,
    /// Index of the reverse arc in `to`'s list.
    rev: usize,
}

/// The flow network of one group: source `0`, lines `1..=a`, entries
/// `a+1..=a+b`, sink `a+b+1`.
struct FlowNet {
    arcs: Vec<Vec<FlowArc>>,
}

impl FlowNet {
    /// Add the arc `u -> v` (and its closed reverse); returns its index in
    /// `u`'s list.
    fn add(&mut self, u: usize, v: usize, cost: i64) -> usize {
        let (ku, kv) = (self.arcs[u].len(), self.arcs[v].len());
        self.arcs[u].push(FlowArc {
            to: v,
            cost,
            open: true,
            rev: kv,
        });
        self.arcs[v].push(FlowArc {
            to: u,
            cost: -cost,
            open: false,
            rev: ku,
        });
        ku
    }

    /// Cost of arc `k` of `u` reduced by the potentials `pot`.
    fn reduced(&self, pot: &[i64], u: usize, k: usize) -> i64 {
        let arc = &self.arcs[u][k];
        arc.cost + pot[u] - pot[arc.to]
    }

    /// Successive shortest augmenting paths (Dijkstra on reduced costs)
    /// from `s` to `t`, until none is left: a maximum flow of least cost.
    /// Returns potentials under which every open arc has a reduced cost of
    /// at least zero.
    fn min_cost_max_flow(&mut self, s: usize, t: usize) -> Vec<i64> {
        use std::cmp::Reverse;
        use std::collections::BinaryHeap;
        let size = self.arcs.len();
        let mut pot = vec![0_i64; size];
        loop {
            let mut dist = vec![i64::MAX; size];
            let mut prev: Vec<Option<(usize, usize)>> = vec![None; size];
            let mut heap = BinaryHeap::new();
            dist[s] = 0;
            heap.push(Reverse((0_i64, s)));
            while let Some(Reverse((d, u))) = heap.pop() {
                if d > dist[u] {
                    continue;
                }
                for k in 0..self.arcs[u].len() {
                    if !self.arcs[u][k].open {
                        continue;
                    }
                    let v = self.arcs[u][k].to;
                    let nd = d + self.reduced(&pot, u, k);
                    if nd < dist[v] {
                        dist[v] = nd;
                        prev[v] = Some((u, k));
                        heap.push(Reverse((nd, v)));
                    }
                }
            }
            // Nodes the search did not reach get the largest distance it
            // did: no open arc leads from a reached node to an unreached
            // one, so every open arc keeps a reduced cost of at least zero.
            let reached = dist
                .iter()
                .copied()
                .filter(|d| *d != i64::MAX)
                .max()
                .unwrap_or(0);
            for (p, d) in pot.iter_mut().zip(&dist) {
                *p += if *d == i64::MAX { reached } else { *d };
            }
            if dist[t] == i64::MAX {
                return pot;
            }
            let mut v = t;
            while let Some((u, k)) = prev[v] {
                self.arcs[u][k].open = false;
                let r = self.arcs[u][k].rev;
                self.arcs[v][r].open = true;
                v = u;
            }
        }
    }
}

/// The strongly connected component of each node of the graph `succ`
/// (Kosaraju, iterative).
fn strongly_connected(succ: &[Vec<usize>]) -> Vec<usize> {
    let size = succ.len();
    let mut pred: Vec<Vec<usize>> = vec![Vec::new(); size];
    for (u, vs) in succ.iter().enumerate() {
        for &v in vs {
            pred[v].push(u);
        }
    }
    // First pass: nodes in order of finishing.
    let mut seen = vec![false; size];
    let mut order = Vec::with_capacity(size);
    for root in 0..size {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        let mut stack = vec![(root, 0)];
        while let Some(top) = stack.last_mut() {
            let (u, next) = *top;
            if let Some(&v) = succ[u].get(next) {
                top.1 += 1;
                if !seen[v] {
                    seen[v] = true;
                    stack.push((v, 0));
                }
            } else {
                order.push(u);
                stack.pop();
            }
        }
    }
    // Second pass, on the reversed graph, in reverse finishing order.
    let mut comp = vec![usize::MAX; size];
    let mut count = 0;
    for &root in order.iter().rev() {
        if comp[root] != usize::MAX {
            continue;
        }
        comp[root] = count;
        let mut stack = vec![root];
        while let Some(u) = stack.pop() {
            for &v in &pred[u] {
                if comp[v] == usize::MAX {
                    comp[v] = count;
                    stack.push(v);
                }
            }
        }
        count += 1;
    }
    comp
}

/// Resolve one connected group of lines and entries into `out` (see
/// [`match_lines_dated`]).
///
/// The group is a flow network: source to each line, line to each entry it
/// can pair with (cost: their distance in days), entry to sink, every
/// capacity one. A least-cost maximum flow is a largest pairing of least
/// total distance. The other best pairings differ from it exactly by
/// cycles of zero cost in the residual network: with the flow's potentials,
/// those are the cycles made only of arcs of zero reduced cost, so they lie
/// within the strongly connected components of that "tight" subgraph. A
/// cycle through the sink swaps one linked entry for another: the items on
/// it are ambiguous. A cycle that avoids the sink only re-pairs the same
/// entries (or swaps which line is missing), which decision 14 allows.
///
/// Why the least total distance: a pairing that moves lines further from
/// their dates than another, when both link as many, is not an equally good
/// reading of the statement. Without it, any long run of same-amount daily
/// charges could be shifted by a day and every line of it would look
/// ambiguous; with it, a duplicate is pinned to its own day.
fn resolve_group(
    group_lines: &[usize],
    group_entries: &[usize],
    edges: &[Vec<(usize, u32)>],
    local: &[usize],
    (line_keys, entry_keys): (&[(Vec<NaiveDate>, Decimal)], &[(Vec<NaiveDate>, Decimal)]),
    out: &mut LineMatching,
) {
    let (n_lines, n_entries) = (group_lines.len(), group_entries.len());
    let (source, sink) = (0, n_lines + n_entries + 1);
    let line_node = |k: usize| 1 + k;
    let entry_node = |k: usize| 1 + n_lines + k;
    let mut net = FlowNet {
        arcs: (0..n_lines + n_entries + 2).map(|_| Vec::new()).collect(),
    };
    for k in 0..n_lines {
        net.add(source, line_node(k), 0);
    }
    // (line, entry, arc index in the line's list), all local.
    let mut pair_arcs = Vec::new();
    for (k, &l) in group_lines.iter().enumerate() {
        for &(e, days) in &edges[l] {
            let arc = net.add(line_node(k), entry_node(local[e]), i64::from(days));
            pair_arcs.push((k, local[e], arc));
        }
    }
    for k in 0..n_entries {
        net.add(entry_node(k), sink, 0);
    }
    let pot = net.min_cost_max_flow(source, sink);

    // The tight residual graph and its strongly connected components.
    let tight: Vec<Vec<usize>> = (0..net.arcs.len())
        .map(|u| {
            (0..net.arcs[u].len())
                .filter(|&k| net.arcs[u][k].open && net.reduced(&pot, u, k) == 0)
                .map(|k| net.arcs[u][k].to)
                .collect()
        })
        .collect();
    let comp = strongly_connected(&tight);

    // Ambiguous: the items on zero-cost cycles through the sink, split into
    // pieces that touch each other only through the source or sink.
    let mut piece: Vec<usize> = (0..net.arcs.len()).collect();
    let in_sink_cycle = |u: usize| u != source && u != sink && comp[u] == comp[sink];
    for (u, vs) in tight.iter().enumerate() {
        for &v in vs {
            if in_sink_cycle(u) && in_sink_cycle(v) {
                let (x, y) = (find(&mut piece, u), find(&mut piece, v));
                piece[x] = y;
            }
        }
    }
    let touches_sink: BTreeSet<usize> = (0..net.arcs.len())
        .filter(|&u| in_sink_cycle(u) && (tight[u].contains(&sink) || tight[sink].contains(&u)))
        .map(|u| find(&mut piece, u))
        .collect();
    let mut ambiguous: BTreeMap<usize, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    let mut is_ambiguous = vec![false; net.arcs.len()];
    for u in 1..sink {
        if !in_sink_cycle(u) {
            continue;
        }
        let root = find(&mut piece, u);
        if !touches_sink.contains(&root) {
            continue;
        }
        is_ambiguous[u] = true;
        let group = ambiguous.entry(root).or_default();
        if u <= n_lines {
            group.0.push(group_lines[u - 1]);
        } else {
            group.1.push(group_entries[u - 1 - n_lines]);
        }
    }
    out.ambiguous.extend(ambiguous.into_values());

    // The pairing the flow chose, outside the ambiguous pieces.
    let mut line_entry: Vec<Option<usize>> = vec![None; n_lines];
    let mut entry_used = vec![false; n_entries];
    for &(k, e, arc) in &pair_arcs {
        if !net.arcs[line_node(k)][arc].open {
            line_entry[k] = Some(e);
            entry_used[e] = true;
        }
    }
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for (k, e) in line_entry.iter().enumerate() {
        if is_ambiguous[line_node(k)] {
            continue;
        }
        match e {
            Some(e) => pairs.push((k, *e)),
            None => out.missing.push(group_lines[k]),
        }
    }
    for (e, used) in entry_used.iter().enumerate() {
        if !used && !is_ambiguous[entry_node(e)] {
            out.extra.push(group_entries[e]);
        }
    }
    // A pair whose pairing varies lies on a tight cycle with its entry; it
    // is reported as interchangeable only when another such pair in that
    // cycle has an identical line and an identical entry.
    let varies = |k: usize, e: usize| comp[line_node(k)] == comp[entry_node(e)];
    for &(k, e) in &pairs {
        let (l, ge) = (group_lines[k], group_entries[e]);
        let identical_twin = varies(k, e)
            && pairs.iter().any(|&(k2, e2)| {
                k2 != k
                    && comp[line_node(k2)] == comp[line_node(k)]
                    && line_keys[group_lines[k2]] == line_keys[l]
                    && entry_keys[group_entries[e2]] == entry_keys[ge]
            });
        if identical_twin {
            out.interchangeable.push((l, ge));
        }
        out.matched.push((l, ge));
    }
}

/// Whether `link` is a feed link ([`FEED_LINK_PREFIXES`]).
#[must_use]
pub fn is_feed_link(link: &str) -> bool {
    FEED_LINK_PREFIXES.iter().any(|p| link.starts_with(p))
}

/// The transaction behind an entry, unless it is a synthesized pad (which
/// counts towards balances but is not an entry anyone wrote).
fn real_transaction(d: &Directive) -> Option<&Transaction> {
    match d {
        Directive::Transaction(t) if !rustledger_booking::is_synthesized_pad(t) => Some(t),
        _ => None,
    }
}

/// Whether `txn` moves `account` in `commodity`, counting the account's
/// sub-accounts, as the closing `balance` assertion counts them.
///
/// One scope for everything a statement judges (the balance, the entries
/// matched, `not_covered`, the status counts), so a posting that moves the
/// statement's balance is never left out of matching. A transfer between
/// the account and its sub-accounts (or among them) that nets to zero
/// moves nothing a statement could list, so it is not an entry here.
fn moves_in(txn: &Transaction, account: &str, commodity: &str) -> bool {
    let legs = || {
        txn.postings.iter().filter(|p| {
            rustledger_core::is_subaccount_or_equal(p.account.as_str(), account)
                && p.amount().is_some_and(|u| u.currency.as_str() == commodity)
        })
    };
    let Some(_) = legs().next() else {
        return false;
    };
    let below = legs().any(|p| p.account.as_str() != account);
    !(below && transaction_tree_total(txn, account, commodity).is_zero())
}

/// Whether `txn` moves `account` (sub-accounts included) in any commodity
/// ([`moves_in`]).
fn moves(txn: &Transaction, account: &str) -> bool {
    txn.postings
        .iter()
        .filter(|p| rustledger_core::is_subaccount_or_equal(p.account.as_str(), account))
        .filter_map(|p| p.amount())
        .any(|units| moves_in(txn, account, units.currency.as_str()))
}

fn entry_ref(index: usize, txn: &Transaction, amount: Decimal, commodity: &str) -> EntryRef {
    let mut links: Vec<String> = txn.links().iter().map(|l| l.as_str().to_string()).collect();
    links.sort();
    EntryRef {
        index,
        location: None,
        date: txn.date,
        transacted: match txn.meta.get(TRANSACTED_KEY) {
            Some(MetaValue::Date(d)) => Some(*d),
            _ => None,
        },
        amount,
        commodity: commodity.to_string(),
        // The canonical payee-and-narration join (beancount's).
        description: txn.description().into_owned(),
        links,
    }
}

fn line_ref(i: usize, line: &StatementLine) -> LineRef {
    LineRef {
        line: i + 1,
        date: line.date,
        amount: line.amount,
        commodity: line.commodity.clone(),
        description: line.description.clone(),
        id: line.id.clone(),
    }
}

/// Whether a `balance` directive names `link` in its
/// [`STATEMENT_BALANCE_KEY`] metadata.
fn names_statement(value: Option<&MetaValue>, link: &str) -> bool {
    match value {
        Some(MetaValue::String(s)) => s.strip_prefix('^').unwrap_or(s) == link,
        Some(MetaValue::Link(l)) => l.as_str() == link,
        _ => false,
    }
}

/// The statement's closing `balance` assertion, as `(amount, currency,
/// explicit tolerance)`, plus an issue and what to add when it is missing or
/// does not name the statement.
type Assertion = (Decimal, String, Option<Decimal>);

fn closing_assertion(
    entries: &[&Directive],
    stmt: &StatementDoc,
    currency: Option<&str>,
) -> (Option<Assertion>, Option<String>, Option<MissingClosing>) {
    let Ok(day_after) = stmt.end.tomorrow() else {
        return (
            None,
            Some("the period ends on the last representable day".into()),
            None,
        );
    };
    let candidates: Vec<_> = entries
        .iter()
        .filter_map(|d| match d {
            Directive::Balance(b)
                if b.date == day_after
                    && b.account.as_str() == stmt.account
                    && currency.is_none_or(|c| b.amount.currency.as_str() == c) =>
            {
                Some(b)
            }
            _ => None,
        })
        .collect();
    if let Some(b) = candidates
        .iter()
        .find(|b| names_statement(b.meta.get(STATEMENT_BALANCE_KEY), &stmt.link))
    {
        return (
            Some((
                b.amount.number,
                b.amount.currency.as_str().to_string(),
                b.tolerance(),
            )),
            None,
            None,
        );
    }
    let issue = if candidates.is_empty() {
        format!(
            "no closing `balance` assertion on {day_after} with `{STATEMENT_BALANCE_KEY}: \"{}\"`",
            stmt.link
        )
    } else {
        format!(
            "the `balance` assertion on {day_after} does not carry `{STATEMENT_BALANCE_KEY}: \"{}\"`",
            stmt.link
        )
    };
    let missing = MissingClosing {
        date: day_after,
        account: stmt.account.clone(),
        link: stmt.link.clone(),
        amount: None,
        currency: currency.map(str::to_string),
        unnamed: !candidates.is_empty(),
    };
    (None, Some(issue), Some(missing))
}

/// Every closing `balance` assertion naming the statement, in any
/// commodity, as `(amount, commodity)`: the statement's closing balances
/// when its file cannot be read.
fn closing_assertions(entries: &[&Directive], stmt: &StatementDoc) -> Vec<(Decimal, String)> {
    let Ok(day_after) = stmt.end.tomorrow() else {
        return Vec::new();
    };
    entries
        .iter()
        .filter_map(|d| match d {
            Directive::Balance(b)
                if b.date == day_after
                    && b.account.as_str() == stmt.account
                    && names_statement(b.meta.get(STATEMENT_BALANCE_KEY), &stmt.link) =>
            {
                Some((b.amount.number, b.amount.currency.as_str().to_string()))
            }
            _ => None,
        })
        .collect()
}

/// The `open` directive of `account`, if any.
fn open_of<'a>(entries: &[&'a Directive], account: &str) -> Option<&'a rustledger_core::Open> {
    entries.iter().find_map(|d| match d {
        Directive::Open(o) if o.account.as_str() == account => Some(o),
        _ => None,
    })
}

/// Decision 22: compare the statement's account id with the ledger
/// account's. A `SimpleFIN` statement is compared with `simplefin-id:`, any
/// other with `rledger-statement-id:`.
fn check_account_id(
    entries: &[&Directive],
    account: &str,
    source: Option<&StatementSource>,
) -> AccountIdCheck {
    let Some(source) = source else {
        return AccountIdCheck::Skipped {
            reason: "the statement names no account id".into(),
        };
    };
    let key = if source.source == "simplefin" {
        SIMPLEFIN_ID_KEY
    } else {
        STATEMENT_ID_KEY
    };
    let ledger_id = open_of(entries, account).and_then(|o| match o.meta.get(key) {
        Some(MetaValue::String(id)) if !id.is_empty() => Some(id.clone()),
        _ => None,
    });
    match ledger_id {
        None => AccountIdCheck::Skipped {
            reason: format!("the account's `open` has no `{key}:`"),
        },
        Some(id) if id == source.account_id => AccountIdCheck::Agrees {
            key: key.into(),
            id,
        },
        Some(ledger_id) => AccountIdCheck::Mismatch {
            key: key.into(),
            statement_id: source.account_id.clone(),
            ledger_id,
        },
    }
}

/// Verify one statement against the ledger.
///
/// `entries` are the ledger's directives (statement documents, `balance`
/// assertions and the entries to match); `balance_view` is what balances
/// are computed from (the entries plus any padding, see
/// `Ledger::balance_view`). `evidence` is what the statement's file says,
/// or why it could not be read.
///
/// Each commodity of the statement is checked on its own (decision 21):
/// its lines are matched against the period's entries in that commodity,
/// and its closing balance holds as `rledger check` would hold its closing
/// `balance` assertion: the account's balance, sub-accounts included,
/// within [`rustledger_booking::balance_tolerance`] of the assertion's
/// amount (its explicit `~ tolerance` when it has one; the statement's
/// closing balance when there is no assertion). A security is checked by
/// units, never by cost. A posting in a commodity the statement does not
/// cover is reported in [`StatementReport::not_covered`].
///
/// When the statement's account id disagrees with the ledger's
/// ([`AccountIdCheck::Mismatch`]), it is an error and nothing else is
/// checked.
#[must_use]
pub fn verify_statement(
    entries: &[&Directive],
    balance_view: &[Directive],
    index: &StatementIndex,
    stmt: &StatementDoc,
    evidence: Result<&StatementEvidence, &str>,
    options: &VerifyOptions,
) -> StatementReport {
    let mut report = StatementReport {
        link: stmt.link.clone(),
        document: stmt.path.clone(),
        declared_by: index.form(stmt),
        pdf: index.pdf(stmt).map(str::to_string),
        pdf_present: None,
        start: stmt.start,
        end: stmt.end,
        error: None,
        lines: None,
        already_linked: 0,
        matched: Vec::new(),
        missing: Vec::new(),
        extra: Vec::new(),
        by_sum: Vec::new(),
        ambiguous: Vec::new(),
        not_covered: Vec::new(),
        near_misses: Vec::new(),
        balances: Vec::new(),
        account_id: AccountIdCheck::Skipped {
            reason: "the statement could not be read".into(),
        },
        issues: Vec::new(),
        missing_closing: Vec::new(),
        would_settle: false,
    };
    let evidence = match evidence {
        Ok(e) => e,
        Err(reason) => {
            report.error = Some(reason.to_string());
            let (_, issue, missing) = closing_assertion(entries, stmt, None);
            report.issues.extend(issue);
            report.missing_closing.extend(missing);
            return report;
        }
    };
    let account = stmt.account.as_str();
    report.account_id = check_account_id(entries, account, evidence.source.as_ref());
    if let AccountIdCheck::Mismatch {
        key,
        statement_id,
        ledger_id,
    } = &report.account_id
    {
        report.error = Some(format!(
            "the statement is for account id {statement_id}, but {account} has `{key}: \"{ledger_id}\"`"
        ));
        return report;
    }
    report.lines = Some(evidence.lines.len());

    // The file must describe the document's period, and its lines must lie
    // in it and add up, per commodity, from the opening to the closing
    // balance.
    if (evidence.start, evidence.end) != (stmt.start, stmt.end) {
        report.issues.push(format!(
            "the statement file covers {} to {}, the document {} to {}",
            evidence.start, evidence.end, stmt.start, stmt.end
        ));
    }
    let outside = evidence
        .lines
        .iter()
        .filter(|l| l.date < stmt.start || l.date > stmt.end)
        .count();
    if outside > 0 {
        report.issues.push(format!(
            "{outside} statement line(s) dated outside the period"
        ));
    }
    let covered: BTreeSet<&str> = evidence
        .balances
        .iter()
        .map(|b| b.commodity.as_str())
        .collect();
    if let Some(l) = evidence
        .lines
        .iter()
        .find(|l| !covered.contains(l.commodity.as_str()))
    {
        report.issues.push(format!(
            "a statement line is in {}, which has no balance on the statement",
            l.commodity
        ));
    }

    // A closing assertion naming this statement in a commodity it does not
    // cover contradicts it.
    for (_, commodity) in closing_assertions(entries, stmt) {
        if !covered.contains(commodity.as_str()) {
            report.issues.push(format!(
                "a closing `balance` assertion names this statement in {commodity}, which the statement does not cover"
            ));
        }
    }

    // The period's transactions on this account (sub-accounts included,
    // the scope of the closing `balance` assertion) that no other statement
    // of the account settles, each with its net amount per commodity.
    let mut period: Vec<(usize, &Transaction)> = Vec::new();
    // Entries dated just outside the period, within the date tolerance of
    // it, that no statement of the account settles: a line near either end
    // of the period may only match one of these. They are second-choice
    // candidates (see the matching below), never extra.
    let mut nearby: Vec<(usize, &Transaction)> = Vec::new();
    let tolerance_days = options.date_tolerance_days;
    for (i, d) in entries.iter().enumerate() {
        let Some(txn) = real_transaction(d) else {
            continue;
        };
        if !moves(txn, account) {
            continue;
        }
        if txn.date < stmt.start || txn.date > stmt.end {
            // Either of its dates (decision 27) within the tolerance of the
            // period.
            let transacted = match txn.meta.get(TRANSACTED_KEY) {
                Some(MetaValue::Date(d)) => Some(*d),
                _ => None,
            };
            let near = std::iter::once(txn.date).chain(transacted).any(|d| {
                let outside = if d < stmt.start {
                    crate::matching::days_apart(d, stmt.start)
                } else if d > stmt.end {
                    crate::matching::days_apart(stmt.end, d)
                } else {
                    0
                };
                outside <= tolerance_days
            });
            if near
                && index
                    .settling(
                        txn.links().iter().map(rustledger_core::Link::as_str),
                        account,
                    )
                    .is_none()
            {
                nearby.push((i, txn));
            }
            continue;
        }
        match index.settling(
            txn.links().iter().map(rustledger_core::Link::as_str),
            account,
        ) {
            Some(other) if other.link != stmt.link => {
                report.issues.push(format!(
                    "an entry on {} carries ^{}, another statement of this account",
                    txn.date, other.link
                ));
                continue;
            }
            Some(_) => report.already_linked += 1,
            None => {}
        }
        period.push((i, txn));
        // Decision 21: nothing on the account is ignored. A posting in a
        // commodity the statement does not cover is reported.
        let mut uncovered: Vec<&str> = txn
            .postings
            .iter()
            .filter(|p| rustledger_core::is_subaccount_or_equal(p.account.as_str(), account))
            .filter_map(|p| p.amount())
            .map(|a| a.currency.as_str())
            .filter(|c| !covered.contains(c) && moves_in(txn, account, c))
            .collect();
        uncovered.sort_unstable();
        uncovered.dedup();
        for commodity in uncovered {
            report.not_covered.push(entry_ref(
                i,
                txn,
                transaction_tree_total(txn, account, commodity),
                commodity,
            ));
        }
    }

    let balance_only = evidence.lines.is_empty();
    for balance in &evidence.balances {
        let commodity = balance.commodity.as_str();
        let movement = balance.closing - balance.opening;
        let lines: Vec<(usize, &StatementLine)> = evidence
            .lines
            .iter()
            .enumerate()
            .filter(|(_, l)| l.commodity == commodity)
            .collect();
        if !balance_only {
            let lines_sum: Decimal = lines.iter().map(|(_, l)| l.amount).sum();
            if lines_sum != movement {
                report.issues.push(format!(
                    "the statement's lines sum to {lines_sum} {commodity}, but its balances move by {movement} {commodity}"
                ));
            }
        }

        let (assertion, issue, missing) = closing_assertion(entries, stmt, Some(commodity));
        report.issues.extend(issue);
        report
            .missing_closing
            .extend(missing.map(|m| MissingClosing {
                amount: Some(balance.closing),
                ..m
            }));
        if let Some((amount, _, _)) = &assertion
            && *amount != balance.closing
        {
            report.issues.push(format!(
                "the closing `balance` assertion says {amount} {commodity}, the statement {} {commodity}",
                balance.closing
            ));
        }
        // The tolerance `rledger check` gives the closing assertion, from
        // the one function its balance check calls, so the two cannot
        // disagree.
        let tolerance = match &assertion {
            Some((amount, _, explicit)) => rustledger_booking::balance_tolerance(
                *amount,
                *explicit,
                options.tolerance_multiplier,
            ),
            None => rustledger_booking::balance_tolerance(
                balance.closing,
                None,
                options.tolerance_multiplier,
            ),
        };

        // The pool: the period's entries that move this account (sub-accounts
        // included) in this commodity (units for a security, never its cost).
        let pool: Vec<EntryRef> = period
            .iter()
            .filter(|(_, txn)| moves_in(txn, account, commodity))
            .map(|&(i, txn)| {
                entry_ref(
                    i,
                    txn,
                    transaction_tree_total(txn, account, commodity),
                    commodity,
                )
            })
            .collect();

        // Sub-accounts included, as a `balance` assertion counts them.
        let ledger_opening =
            account_tree_total(balance_view, account, commodity, |d| d < stmt.start);
        let actual = account_tree_total(balance_view, account, commodity, |d| d <= stmt.end);
        let difference = actual - balance.closing;
        report.balances.push(BalanceResult {
            currency: commodity.to_string(),
            statement_opening: balance.opening,
            ledger_opening,
            expected: balance.closing,
            actual,
            difference,
            tolerance,
            holds: difference.abs() <= tolerance,
        });

        if balance_only {
            // Balance-only: the period's entries must move the opening
            // balance to the closing one.
            let pool_sum: Decimal = pool.iter().map(|e| e.amount).sum();
            if (pool_sum - movement).abs() > tolerance {
                report.issues.push(format!(
                    "the period's entries move the balance by {pool_sum} {commodity}, the statement by {movement} {commodity}"
                ));
            }
            report.by_sum.extend(pool);
            continue;
        }
        // Both dates of each side (decision 27): a line's posting date and
        // its purchase date, an entry's date and its `rledger-transacted:`.
        let line_dates: Vec<Vec<NaiveDate>> = lines
            .iter()
            .map(|(_, l)| std::iter::once(l.date).chain(l.transacted).collect())
            .collect();
        let entry_dates: Vec<Vec<NaiveDate>> = pool
            .iter()
            .map(|e| std::iter::once(e.date).chain(e.transacted).collect())
            .collect();
        let line_keys: Vec<_> = lines
            .iter()
            .zip(&line_dates)
            .map(|((_, l), d)| (d.clone(), l.amount))
            .collect();
        let entry_keys: Vec<_> = pool
            .iter()
            .zip(&entry_dates)
            .map(|(e, d)| (d.clone(), e.amount))
            .collect();
        let m = match_lines_dated(&line_keys, &entry_keys, options.date_tolerance_days);
        // Signed days between the closest dates of a line and an entry.
        let closest = |l: usize, e: usize| closest_days(&line_dates[l], &entry_dates[e]);
        let line = |k: usize| line_ref(lines[k].0, lines[k].1);
        report
            .matched
            .extend(m.matched.iter().map(|&(l, e)| MatchedPair {
                line: line(l),
                entry: pool[e].clone(),
                days_apart: closest(l, e),
                interchangeable: m.interchangeable.contains(&(l, e)),
            }));
        // A line the period's entries leave unmatched may be an entry dated
        // just outside the period (a line on the 29th booked on the 1st).
        // Those entries are matched second, against the missing lines only,
        // so an entry in the period always wins. A pair found is reported as
        // matched with an issue, so the statement does not settle: the
        // closing balance cannot count an entry outside the period, and
        // linking it would claim an entry of the neighboring statement's
        // period (decision 7: the candidates are the period's entries).
        let mut missing = m.missing.clone();
        let near_pool: Vec<EntryRef> = nearby
            .iter()
            .filter(|(_, txn)| moves_in(txn, account, commodity))
            .map(|&(i, txn)| {
                entry_ref(
                    i,
                    txn,
                    transaction_tree_total(txn, account, commodity),
                    commodity,
                )
            })
            .collect();
        if !missing.is_empty() && !near_pool.is_empty() {
            let near_dates: Vec<Vec<NaiveDate>> = near_pool
                .iter()
                .map(|e| std::iter::once(e.date).chain(e.transacted).collect())
                .collect();
            let near_keys: Vec<_> = near_pool
                .iter()
                .zip(&near_dates)
                .map(|(e, d)| (d.clone(), e.amount))
                .collect();
            let missing_keys: Vec<_> = missing.iter().map(|&l| line_keys[l].clone()).collect();
            let near = match_lines_dated(&missing_keys, &near_keys, options.date_tolerance_days);
            let mut taken = BTreeSet::new();
            for &(k, e) in &near.matched {
                let l = missing[k];
                taken.insert(l);
                let shown = line(l);
                let entry = near_pool[e].clone();
                report.issues.push(format!(
                    "statement line {} ({} {} {}) matches the entry on {} \"{}\", which is dated outside the period: date it within {} to {} so the closing balance counts it",
                    shown.line,
                    shown.date,
                    shown.amount,
                    commodity,
                    entry.date,
                    entry.description,
                    stmt.start,
                    stmt.end
                ));
                report.matched.push(MatchedPair {
                    line: shown,
                    entry,
                    days_apart: closest_days(&line_dates[l], &near_dates[e]),
                    interchangeable: false,
                });
            }
            for (ks, es) in &near.ambiguous {
                taken.extend(ks.iter().map(|&k| missing[k]));
                report.ambiguous.push(AmbiguousGroup {
                    lines: ks.iter().map(|&k| line(missing[k])).collect(),
                    entries: es.iter().map(|&e| near_pool[e].clone()).collect(),
                });
            }
            missing.retain(|l| !taken.contains(l));
        }
        // A missing line and an extra entry of the same amount, just past
        // the tolerance, are most likely one transaction with a date the
        // two sides disagree on: say so, but keep matching strict. The same
        // rule as the matching (and extract's near-date dedup), at twice the
        // tolerance: `matching::date_amount_match` (decisions 25 and 27).
        let reach = 2 * options.date_tolerance_days;
        for &l in &missing {
            for &e in &m.extra {
                let (ld, le) = (lines[l].1, &pool[e]);
                if crate::matching::date_amount_match(
                    ld.amount,
                    &line_dates[l],
                    le.amount,
                    &entry_dates[e],
                    reach,
                )
                .is_some()
                {
                    report.near_misses.push(NearMiss {
                        line: line(l),
                        entry: le.clone(),
                        // Signed, to say which side is later.
                        days_apart: closest(l, e),
                    });
                }
            }
        }
        report.missing.extend(missing.iter().map(|&l| line(l)));
        report
            .extra
            .extend(m.extra.iter().map(|&e| pool[e].clone()));
        report
            .ambiguous
            .extend(m.ambiguous.iter().map(|(ls, es)| AmbiguousGroup {
                lines: ls.iter().map(|&l| line(l)).collect(),
                entries: es.iter().map(|&e| pool[e].clone()).collect(),
            }));
    }
    // In statement-line order, then entry order, whatever the commodity.
    report.matched.sort_by_key(|m| (m.line.line, m.entry.index));
    report.missing.sort_by_key(|l| l.line);
    report
        .near_misses
        .sort_by_key(|n| (n.line.line, n.entry.index));
    report
        .extra
        .sort_by(|a, b| (a.index, &a.commodity).cmp(&(b.index, &b.commodity)));

    report.would_settle = report.missing.is_empty()
        && report.extra.is_empty()
        && report.ambiguous.is_empty()
        && report.not_covered.is_empty()
        && report.issues.is_empty()
        && !report.balances.is_empty()
        && report.balances.iter().all(|b| b.holds);
    report
}

/// The settlement status counts of `account`'s entries. Entries dated
/// before `first_start` (the account's first statement) are only counted as
/// [`StatusCounts::before_statements`].
#[must_use]
pub fn status_counts(
    entries: &[&Directive],
    index: &StatementIndex,
    account: &str,
    first_start: Option<NaiveDate>,
) -> StatusCounts {
    let mut counts = StatusCounts::default();
    for txn in entries.iter().filter_map(|d| real_transaction(d)) {
        if !moves(txn, account) {
            continue;
        }
        if first_start.is_some_and(|s| txn.date < s) {
            counts.before_statements += 1;
        } else if index
            .settling(
                txn.links().iter().map(rustledger_core::Link::as_str),
                account,
            )
            .is_some()
        {
            counts.settled += 1;
        } else if txn.links().iter().any(|l| is_feed_link(l.as_str())) {
            counts.provisional += 1;
        } else {
            counts.unaccounted += 1;
        }
    }
    counts
}

/// The chain checks over one account's statements, in period order:
/// contiguity, and each opening balance against the previous closing, per
/// commodity.
///
/// `closings[i]` and `openings[i]` are statement `i`'s closing and opening
/// balances as `(amount, commodity)`, where known. A commodity only one of
/// two adjacent statements lists is not compared, and a statement with no
/// entry in `openings` or `closings` (a shorter slice) is treated as having
/// none known.
#[must_use]
pub fn chain_issues(
    statements: &[&StatementDoc],
    openings: &[Vec<(Decimal, String)>],
    closings: &[Vec<(Decimal, String)>],
) -> Vec<ChainIssue> {
    let mut issues = Vec::new();
    for (k, pair) in statements.windows(2).enumerate() {
        let (prev, next) = (pair[0], pair[1]);
        let expected_start = prev.end.tomorrow().ok();
        if Some(next.start) != expected_start {
            if next.start <= prev.end {
                issues.push(ChainIssue::Overlap {
                    first: prev.link.clone(),
                    second: next.link.clone(),
                });
            } else if let (Some(from), Ok(to)) = (expected_start, next.start.yesterday()) {
                issues.push(ChainIssue::Gap {
                    after: prev.link.clone(),
                    before: next.link.clone(),
                    from,
                    to,
                });
            }
        }
        let opening = openings.get(k + 1).map_or(&[][..], Vec::as_slice);
        let closing = closings.get(k).map_or(&[][..], Vec::as_slice);
        for (actual, commodity) in opening {
            if let Some((expected, _)) = closing.iter().find(|(_, c)| c == commodity)
                && expected != actual
            {
                issues.push(ChainIssue::OpeningMismatch {
                    statement: next.link.clone(),
                    commodity: commodity.clone(),
                    previous: prev.link.clone(),
                    expected: *expected,
                    actual: *actual,
                    difference: *actual - *expected,
                });
            }
        }
    }
    issues
}

/// Two statements of one account that would both settle the same entry
/// settle neither: an entry carries one statement link per account (the
/// second link would make the other statement fail, [`verify_statement`]'s
/// "another statement of this account"). It happens when periods overlap (a
/// mistyped `rledger-statement-start:`) or one statement is declared twice.
/// Each such statement gets an issue naming the others and stops settling,
/// all or nothing, so `verify` and `settle` agree and settle never plans a
/// link set its own check would reject.
///
/// `statements` are one account's reports.
fn refuse_shared_entries(statements: &mut [StatementReport]) {
    // Entry -> the statements that would settle it.
    let mut claims: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (k, s) in statements.iter().enumerate() {
        for e in s.settles() {
            claims.entry(e.index).or_default().push(k);
        }
    }
    // Per statement, per set of other claimants: how many entries, and the
    // first one.
    let mut shared: BTreeMap<(usize, Vec<usize>), (usize, NaiveDate, String)> = BTreeMap::new();
    for (entry, ks) in &claims {
        if ks.len() < 2 {
            continue;
        }
        for &k in ks {
            let others: Vec<usize> = ks.iter().copied().filter(|&o| o != k).collect();
            let Some(e) = statements[k]
                .settles()
                .into_iter()
                .find(|e| e.index == *entry)
            else {
                continue;
            };
            let (date, description) = (e.date, e.description.clone());
            shared
                .entry((k, others))
                .and_modify(|c| c.0 += 1)
                .or_insert((1, date, description));
        }
    }
    for ((k, others), (n, date, description)) in shared {
        let names: Vec<String> = others
            .iter()
            .map(|&o| format!("^{}", statements[o].link))
            .collect();
        let s = &mut statements[k];
        let which = if n == 1 {
            format!("its entry on {date} \"{description}\"")
        } else {
            format!("{n} of its entries (the first on {date} \"{description}\")")
        };
        s.issues.push(format!(
            "{which} would also be settled by {}, another statement of this account: resolve the overlap (a mistyped period, or the statement declared twice)",
            names.join(", ")
        ));
        s.would_settle = false;
    }
}

/// Verify every statement of the ledger (or of
/// [`VerifyOptions::account`]).
///
/// `evidence[i]` is what the file of `index.statements[i]` says, or why it
/// could not be read; a statement with no entry in `evidence` (a shorter
/// slice) is reported as unread. `feed` enables the feed-gap check.
#[must_use]
pub fn verify(
    entries: &[&Directive],
    balance_view: &[Directive],
    index: &StatementIndex,
    evidence: &[Result<StatementEvidence, String>],
    feed: Option<&FeedCoverage>,
    options: &VerifyOptions,
) -> VerifyReport {
    let mut accounts: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, s) in index.statements.iter().enumerate() {
        accounts.entry(s.account.as_str()).or_default().push(i);
    }
    if let Some(only) = &options.account {
        accounts.retain(|a, _| a == only);
        accounts.entry(only.as_str()).or_default();
    }
    let feed_ids = feed.map(|_| simplefin_ids(entries));

    let mut reports = Vec::new();
    for (account, stmt_ids) in accounts {
        let stmts: Vec<&StatementDoc> = stmt_ids.iter().map(|&i| &index.statements[i]).collect();
        let mut statements: Vec<StatementReport> = stmt_ids
            .iter()
            .map(|&i| {
                verify_statement(
                    entries,
                    balance_view,
                    index,
                    &index.statements[i],
                    evidence
                        .get(i)
                        .map_or(Err("no evidence was given for this statement"), |e| {
                            e.as_ref().map_err(String::as_str)
                        }),
                    options,
                )
            })
            .collect();
        refuse_shared_entries(&mut statements);
        // A statement whose file is unreadable, or names another account,
        // gives the chain only its closing assertions.
        let usable = |k: usize| {
            evidence
                .get(stmt_ids[k])
                .and_then(|e| e.as_ref().ok())
                .filter(|_| !matches!(statements[k].account_id, AccountIdCheck::Mismatch { .. }))
        };
        let openings: Vec<Vec<(Decimal, String)>> = (0..stmt_ids.len())
            .map(|k| {
                usable(k).map_or_else(Vec::new, |e| {
                    e.balances
                        .iter()
                        .map(|b| (b.opening, b.commodity.clone()))
                        .collect()
                })
            })
            .collect();
        let closings: Vec<Vec<(Decimal, String)>> = (0..stmt_ids.len())
            .map(|k| match usable(k) {
                Some(e) => e
                    .balances
                    .iter()
                    .map(|b| (b.closing, b.commodity.clone()))
                    .collect(),
                None => closing_assertions(entries, &index.statements[stmt_ids[k]]),
            })
            .collect();
        let chain = chain_issues(&stmts, &openings, &closings);
        let feed_check = feed.zip(feed_ids.as_ref()).map(|(feed, ids)| {
            let Some(id) = ids.get(account).filter(|id| feed.account_ids.contains(*id)) else {
                return FeedCheck::NotInFeed;
            };
            let Some(window) = feed.windows.get(id).copied() else {
                return FeedCheck::NoTransactions;
            };
            let next = stmts
                .iter()
                .map(|s| s.end)
                .max()
                .and_then(|e| e.tomorrow().ok());
            match next {
                Some(next) if window.start > next => FeedCheck::Gap {
                    from: next,
                    to: window.start.yesterday().unwrap_or(window.start),
                    window,
                },
                _ => FeedCheck::Covered { window },
            }
        });
        // Decision 26: a quiet account is reported but does not fail, and
        // only a gap the feed's recorded window proves fails
        // (`FeedCheck::fails`).
        let ok = !statements.is_empty()
            && statements.iter().all(|s| s.would_settle)
            && chain.is_empty()
            && !feed_check.as_ref().is_some_and(FeedCheck::fails);
        reports.push(AccountReport {
            account: account.to_string(),
            ok,
            status: status_counts(entries, index, account, stmts.first().map(|s| s.start)),
            statements,
            chain,
            feed: feed_check,
        });
    }
    let problems: Vec<DocumentProblem> = index
        .problems
        .iter()
        // A declaration too malformed to name its account could be the
        // statement `--account` asks about: it is always shown.
        .filter(|p| {
            p.account.is_empty() || options.account.as_ref().is_none_or(|a| *a == p.account)
        })
        .cloned()
        .collect();
    VerifyReport {
        ok: !reports.is_empty() && reports.iter().all(|a| a.ok) && problems.is_empty(),
        date_tolerance_days: options.date_tolerance_days,
        feed_start: feed.and_then(|f| f.start),
        problems,
        warnings: Vec::new(),
        accounts: reports,
    }
}

/// The feed accounts: those whose `open` maps a `SimpleFIN` id
/// (`simplefin-id:`), so a feed link on their entries makes them
/// provisional.
#[must_use]
pub fn feed_accounts(entries: &[&Directive]) -> BTreeSet<String> {
    simplefin_ids(entries).into_keys().collect()
}

/// Each account's `simplefin-id:` from its `open` directive.
///
/// Only the ids, for feed coverage: the importer's full mapping (ignored and
/// closed accounts, link keys, collisions) is
/// [`crate::feed::FeedAccountMap`], which reads the same key
/// (`feed::tests::test_meta_key_matches_settlement` pins that).
fn simplefin_ids(entries: &[&Directive]) -> BTreeMap<String, String> {
    entries
        .iter()
        .filter_map(|d| match d {
            Directive::Open(o) => match o.meta.get(SIMPLEFIN_ID_KEY) {
                Some(MetaValue::String(id)) => Some((o.account.as_str().to_string(), id.clone())),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustledger_core::{Amount, Balance, Document, Link, Posting};

    fn date(s: &str) -> NaiveDate {
        s.parse().unwrap()
    }

    fn dec(s: &str) -> Decimal {
        s.parse().unwrap()
    }

    fn key(d: &str, a: &str) -> (NaiveDate, Decimal) {
        (date(d), dec(a))
    }

    #[test]
    fn test_match_lines_exact_pairs() {
        let lines = [key("2026-11-03", "-9.81"), key("2026-11-05", "-20.00")];
        let entries = [key("2026-11-06", "-20.00"), key("2026-11-04", "-9.81")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.matched, vec![(0, 1), (1, 0)]);
        assert!(m.missing.is_empty() && m.extra.is_empty() && m.ambiguous.is_empty());
    }

    #[test]
    fn test_match_lines_outside_tolerance_is_missing_and_extra() {
        let lines = [key("2026-11-01", "-5.00")];
        let entries = [key("2026-11-05", "-5.00")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.missing, vec![0]);
        assert_eq!(m.extra, vec![0]);
        // A wider tolerance pairs them.
        assert_eq!(match_lines(&lines, &entries, 4).matched, vec![(0, 0)]);
    }

    #[test]
    fn test_match_lines_amount_must_be_equal() {
        let m = match_lines(
            &[key("2026-11-01", "-5.00")],
            &[key("2026-11-01", "5.00")],
            3,
        );
        assert_eq!((m.missing, m.extra), (vec![0], vec![0]));
    }

    #[test]
    fn test_match_lines_one_line_two_entries_is_ambiguous() {
        let lines = [key("2026-11-18", "-2.90")];
        let entries = [key("2026-11-18", "-2.90"), key("2026-11-18", "-2.90")];
        let m = match_lines(&lines, &entries, 3);
        assert!(m.matched.is_empty() && m.missing.is_empty() && m.extra.is_empty());
        assert_eq!(m.ambiguous, vec![(vec![0], vec![0, 1])]);
    }

    #[test]
    fn test_match_lines_identical_same_day_pair_is_matched() {
        // Two identical lines and two identical entries: every pairing links
        // the same two entries, so the group matches, in order, and is
        // marked interchangeable.
        let lines = [key("2026-11-18", "-4.50"), key("2026-11-18", "-4.50")];
        let entries = [key("2026-11-18", "-4.50"), key("2026-11-18", "-4.50")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.matched, vec![(0, 0), (1, 1)]);
        assert_eq!(m.interchangeable, vec![(0, 0), (1, 1)]);
        assert!(m.ambiguous.is_empty() && m.missing.is_empty() && m.extra.is_empty());
    }

    #[test]
    fn test_match_lines_pairings_linking_the_same_entries_match() {
        // Different dates, but both pairings link both entries.
        let lines = [key("2026-11-18", "-2.90"), key("2026-11-20", "-2.90")];
        let entries = [key("2026-11-18", "-2.90"), key("2026-11-21", "-2.90")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.matched, vec![(0, 0), (1, 1)]);
        assert!(m.ambiguous.is_empty());
    }

    #[test]
    fn test_match_lines_two_lines_one_entry_links_that_entry() {
        // Either line could take the one entry; both pairings link it, so
        // the entry matches (the earlier line takes it) and the other line
        // is missing.
        let lines = [key("2026-11-18", "-2.90"), key("2026-11-18", "-2.90")];
        let entries = [key("2026-11-18", "-2.90")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.matched, vec![(0, 0)]);
        assert_eq!(m.missing, vec![1]);
        assert!(m.ambiguous.is_empty());
    }

    #[test]
    fn test_match_lines_one_line_two_entries_on_different_days_is_ambiguous() {
        let lines = [key("2026-11-18", "-2.90")];
        let entries = [key("2026-11-17", "-2.90"), key("2026-11-19", "-2.90")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.ambiguous, vec![(vec![0], vec![0, 1])]);
    }

    #[test]
    fn test_match_lines_forced_pairing_is_unique() {
        // Line 0 could take either entry, but line 1 can only take entry 1,
        // so exactly one complete pairing exists.
        let lines = [key("2026-11-10", "-7.00"), key("2026-11-14", "-7.00")];
        let entries = [key("2026-11-08", "-7.00"), key("2026-11-12", "-7.00")];
        let m = match_lines(&lines, &entries, 2);
        assert_eq!(m.matched, vec![(0, 0), (1, 1)]);
        assert!(m.ambiguous.is_empty());
    }

    #[test]
    fn test_match_lines_empty_inputs() {
        assert_eq!(match_lines(&[], &[], 3), LineMatching::default());
        let m = match_lines(&[], &[key("2026-11-01", "1.00")], 3);
        assert_eq!(m.extra, vec![0]);
    }

    fn txn(d: &str, account: &str, amount: &str, links: &[&str]) -> Directive {
        let mut t = Transaction::new(date(d), "x")
            .with_synthesized_posting(Posting::new(account, Amount::new(dec(amount), "USD")))
            .with_synthesized_posting(Posting::new("Expenses:X", Amount::new(-dec(amount), "USD")));
        for l in links {
            t.links_mut().insert(Link::new(*l));
        }
        Directive::Transaction(t)
    }

    fn statement_doc(d: &str, start: &str, link: &str) -> Directive {
        let mut doc = Document::new(date(d), "Liabilities:Card", "s.json");
        doc.links.insert(Link::new(link));
        doc.meta.insert(
            STATEMENT_START_KEY.to_string(),
            MetaValue::Date(date(start)),
        );
        Directive::Document(doc)
    }

    fn closing(d: &str, amount: &str, link: &str) -> Directive {
        let mut b = Balance::new(date(d), "Liabilities:Card", Amount::new(dec(amount), "USD"));
        b.meta.insert(
            STATEMENT_BALANCE_KEY.to_string(),
            MetaValue::String(link.into()),
        );
        Directive::Balance(b)
    }

    fn evidence(lines: &[(&str, &str)], opening: &str, closing: &str) -> StatementEvidence {
        StatementEvidence {
            start: date("2026-11-01"),
            end: date("2026-11-30"),
            balances: vec![CommodityBalance {
                commodity: "USD".into(),
                opening: dec(opening),
                closing: dec(closing),
            }],
            lines: lines
                .iter()
                .map(|(d, a)| StatementLine {
                    date: date(d),
                    amount: dec(a),
                    commodity: "USD".into(),
                    description: String::new(),
                    id: None,
                    transacted: None,
                })
                .collect(),
            source: None,
        }
    }

    fn run(directives: &[Directive], ev: &StatementEvidence) -> StatementReport {
        let refs: Vec<&Directive> = directives.iter().collect();
        let index = find_statements(&refs);
        assert!(index.problems.is_empty(), "{:?}", index.problems);
        verify_statement(
            &refs,
            directives,
            &index,
            &index.statements[0],
            Ok(ev),
            &VerifyOptions::default(),
        )
    }

    #[test]
    fn test_verify_statement_settles_when_lines_and_balance_agree() {
        let ledger = vec![
            txn(
                "2026-11-03",
                "Liabilities:Card",
                "-10.00",
                &["simplefin-card/a"],
            ),
            txn(
                "2026-11-04",
                "Liabilities:Card",
                "-5.00",
                &["simplefin-card/b"],
            ),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-15.00", "stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(
                &[("2026-11-03", "-10.00"), ("2026-11-04", "-5.00")],
                "0",
                "-15.00",
            ),
        );
        assert_eq!(r.matched.len(), 2);
        assert!(r.would_settle, "{r:?}");
        let settles: Vec<usize> = r.settles().iter().map(|e| e.index).collect();
        assert_eq!(settles, vec![0, 1]);
    }

    #[test]
    fn test_verify_statement_extra_entry_blocks_settlement() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            txn(
                "2026-11-09",
                "Liabilities:Card",
                "-200.00",
                &["simplefin-card/hold"],
            ),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert_eq!(r.extra.len(), 1);
        assert_eq!(r.balances[0].difference, dec("-200.00"));
        assert!(!r.would_settle);
        // All or nothing: the matched entry is not linked either.
        assert_eq!(r.matched.len(), 1);
        assert!(r.settles().is_empty());
    }

    #[test]
    fn test_verify_statement_balance_only_by_sum() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let r = run(&ledger, &evidence(&[], "0", "-10.00"));
        assert!(r.would_settle);
        // What it settles is the entries summed.
        let settles: Vec<usize> = r.settles().iter().map(|e| e.index).collect();
        assert_eq!(settles, vec![0]);
        // A wrong statement movement is caught even with no lines.
        let r = run(&ledger, &evidence(&[], "5.00", "-10.00"));
        assert!(!r.would_settle);
        assert_eq!(r.issues.len(), 1, "{:?}", r.issues);
    }

    #[test]
    fn test_verify_statement_requires_named_closing_assertion() {
        let mut ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert!(!r.would_settle);
        assert!(
            r.issues[0].contains("no closing `balance` assertion"),
            "{:?}",
            r.issues
        );
        assert_eq!(
            r.missing_closing,
            vec![MissingClosing {
                date: date("2026-12-01"),
                account: "Liabilities:Card".into(),
                link: "stmt-11".into(),
                amount: Some(dec("-10.00")),
                currency: Some("USD".into()),
                unnamed: false,
            }]
        );
        ledger.push(Directive::Balance(Balance::new(
            date("2026-12-01"),
            "Liabilities:Card",
            Amount::new(dec("-10.00"), "USD"),
        )));
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert!(r.issues[0].contains("does not carry"), "{:?}", r.issues);
        assert!(!r.missing_closing.is_empty() && r.missing_closing.iter().all(|m| m.unnamed));
    }

    #[test]
    fn test_verify_statement_already_linked_entries_still_verify() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &["stmt-11"]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "^stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert_eq!(r.already_linked, 1);
        assert!(r.would_settle, "{r:?}");
    }

    #[test]
    fn test_find_statements_reports_malformed_documents() {
        let mut no_link = Document::new(date("2026-11-30"), "Liabilities:Card", "a.json");
        no_link.meta.insert(
            STATEMENT_START_KEY.to_string(),
            MetaValue::Date(date("2026-11-01")),
        );
        let ledger = [
            Directive::Document(no_link),
            statement_doc("2026-11-30", "2026-12-05", "late-start"),
            statement_doc("2026-11-30", "2026-11-01", "dup"),
            statement_doc("2026-12-31", "2026-12-01", "dup"),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert_eq!(index.statements.len(), 1);
        assert_eq!(index.problems.len(), 3, "{:?}", index.problems);
    }

    #[test]
    fn test_status_counts_classifies_by_links_per_account() {
        let ledger = [
            txn("2026-10-15", "Liabilities:Card", "-1.00", &[]),
            txn(
                "2026-11-03",
                "Liabilities:Card",
                "-2.00",
                &["stmt-11", "simplefin-card/a"],
            ),
            txn(
                "2026-11-04",
                "Liabilities:Card",
                "-3.00",
                &["simplefin-card/b"],
            ),
            txn("2026-11-05", "Liabilities:Card", "-4.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let counts = status_counts(&refs, &index, "Liabilities:Card", Some(date("2026-11-01")));
        assert_eq!(
            counts,
            StatusCounts {
                settled: 1,
                provisional: 1,
                unaccounted: 1,
                before_statements: 1
            }
        );
        // The statement link settles only for the statement's own account.
        let other = status_counts(&refs, &index, "Expenses:X", None);
        assert_eq!(other.settled, 0);
        assert_eq!(other.provisional, 2);
    }

    #[test]
    fn test_chain_issues_gap_overlap_and_opening() {
        let doc = |link: &str, start: &str, end: &str| StatementDoc {
            index: 0,
            account: "A".into(),
            link: link.into(),
            start: date(start),
            end: date(end),
            path: String::new(),
        };
        let (a, b, c) = (
            doc("a", "2026-09-01", "2026-09-30"),
            doc("b", "2026-11-01", "2026-11-30"),
            doc("c", "2026-11-20", "2026-12-31"),
        );
        let usd = |s: &str| vec![(dec(s), "USD".to_string())];
        let issues = chain_issues(
            &[&a, &b, &c],
            &[usd("0"), usd("10"), usd("20")],
            &[usd("10"), usd("25"), usd("30")],
        );
        assert_eq!(
            issues,
            vec![
                ChainIssue::Gap {
                    after: "a".into(),
                    before: "b".into(),
                    from: date("2026-10-01"),
                    to: date("2026-10-31"),
                },
                ChainIssue::Overlap {
                    first: "b".into(),
                    second: "c".into()
                },
                ChainIssue::OpeningMismatch {
                    statement: "c".into(),
                    commodity: "USD".into(),
                    previous: "b".into(),
                    expected: dec("25"),
                    actual: dec("20"),
                    difference: dec("-5"),
                },
            ]
        );
    }

    #[test]
    fn test_verify_statement_balance_uses_check_tolerance() {
        // An FX entry with four decimals: 100.0049 against a 2-decimal
        // statement of 100.00 holds, as `rledger check` holds the assertion.
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "100.0049", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "100.00", "stmt-11"),
        ];
        let r = run(&ledger, &evidence(&[], "0", "100.00"));
        let b = &r.balances[0];
        assert_eq!(b.tolerance, dec("0.010"));
        assert!(b.holds && r.would_settle, "{r:?}");
    }

    #[test]
    fn test_verify_statement_balance_beyond_tolerance_fails() {
        // 0.02 off a 2-decimal statement is past beancount's 0.01.
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "100.02", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "100.00", "stmt-11"),
        ];
        let r = run(&ledger, &evidence(&[], "0", "100.00"));
        assert!(!r.balances[0].holds);
        assert!(!r.would_settle);
    }

    #[test]
    fn test_verify_statement_balance_counts_sub_accounts() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            txn("2026-11-04", "Liabilities:Card:Fees", "-1.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-11.00", "stmt-11"),
        ];
        let r = run(&ledger, &evidence(&[], "0", "-11.00"));
        assert_eq!(r.balances[0].actual, dec("-11.00"));
    }

    /// A transaction posting `legs` (account, amount, commodity) and
    /// balancing nothing: verification reads only the account's legs.
    fn legs(d: &str, legs: &[(&str, &str, &str)]) -> Directive {
        let mut t = Transaction::new(date(d), "x");
        for (account, amount, commodity) in legs {
            t = t.with_synthesized_posting(Posting::new(
                *account,
                Amount::new(dec(amount), *commodity),
            ));
        }
        Directive::Transaction(t)
    }

    fn closing_in(d: &str, amount: &str, commodity: &str, link: &str) -> Directive {
        let mut b = Balance::new(
            date(d),
            "Liabilities:Card",
            Amount::new(dec(amount), commodity),
        );
        b.meta.insert(
            STATEMENT_BALANCE_KEY.to_string(),
            MetaValue::String(link.into()),
        );
        Directive::Balance(b)
    }

    fn multi_evidence(
        balances: &[(&str, &str, &str)],
        lines: &[(&str, &str, &str)],
    ) -> StatementEvidence {
        StatementEvidence {
            balances: balances
                .iter()
                .map(|(c, o, cl)| CommodityBalance {
                    commodity: (*c).into(),
                    opening: dec(o),
                    closing: dec(cl),
                })
                .collect(),
            lines: lines
                .iter()
                .map(|(d, a, c)| StatementLine {
                    date: date(d),
                    amount: dec(a),
                    commodity: (*c).into(),
                    description: String::new(),
                    id: None,
                    transacted: None,
                })
                .collect(),
            ..evidence(&[], "0", "0")
        }
    }

    #[test]
    fn test_verify_statement_checks_each_commodity() {
        // A buy: the cash leg and the security leg are both statement lines,
        // matched by units in each commodity.
        let a = "Liabilities:Card";
        let ledger = vec![
            legs("2026-11-03", &[(a, "-1000.00", "USD"), (a, "5", "AAPL")]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing_in("2026-12-01", "-1000.00", "USD", "stmt-11"),
            closing_in("2026-12-01", "5", "AAPL", "stmt-11"),
        ];
        let ev = multi_evidence(
            &[("USD", "0", "-1000.00"), ("AAPL", "0", "5")],
            &[
                ("2026-11-03", "-1000.00", "USD"),
                ("2026-11-03", "5", "AAPL"),
            ],
        );
        let r = run(&ledger, &ev);
        assert_eq!(r.matched.len(), 2);
        assert_eq!(r.balances.len(), 2);
        assert_eq!(
            r.balances[1].tolerance,
            Decimal::ZERO,
            "integer units match exactly"
        );
        assert!(r.would_settle, "{r:?}");

        // One commodity failing fails the whole statement.
        let ev = multi_evidence(
            &[("USD", "0", "-1000.00"), ("AAPL", "0", "6")],
            &[
                ("2026-11-03", "-1000.00", "USD"),
                ("2026-11-03", "6", "AAPL"),
            ],
        );
        let r = run(&ledger, &ev);
        assert!(r.balances[0].holds && !r.balances[1].holds);
        assert!(!r.would_settle);
    }

    #[test]
    fn test_verify_statement_reports_postings_not_covered() {
        let a = "Liabilities:Card";
        let ledger = vec![
            txn("2026-11-03", a, "-10.00", &[]),
            legs(
                "2026-11-05",
                &[(a, "-20.00", "EUR"), ("Expenses:X", "20.00", "EUR")],
            ),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert_eq!(r.matched.len(), 1);
        assert_eq!(r.not_covered.len(), 1);
        assert_eq!(r.not_covered[0].commodity, "EUR");
        assert_eq!(r.not_covered[0].amount, dec("-20.00"));
        assert!(r.balances[0].holds);
        assert!(!r.would_settle);
    }

    #[test]
    fn test_verify_statement_account_id_check() {
        let mut open = rustledger_core::Open::new(date("2026-01-01"), "Liabilities:Card");
        open.meta.insert(
            SIMPLEFIN_ID_KEY.to_string(),
            MetaValue::String("ACT-1".into()),
        );
        let ledger = vec![
            Directive::Open(open),
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let with = |source: &str, id: &str| StatementEvidence {
            source: Some(StatementSource {
                source: source.into(),
                account_id: id.into(),
            }),
            ..evidence(&[("2026-11-03", "-10.00")], "0", "-10.00")
        };
        let r = run(&ledger, &with("simplefin", "ACT-1"));
        assert!(
            matches!(r.account_id, AccountIdCheck::Agrees { .. }),
            "{r:?}"
        );
        assert!(r.would_settle);

        let r = run(&ledger, &with("simplefin", "ACT-2"));
        assert!(
            matches!(r.account_id, AccountIdCheck::Mismatch { .. }),
            "{r:?}"
        );
        let error = r.error.as_deref().unwrap();
        assert!(
            error.contains("ACT-2")
                && error.contains("ACT-1")
                && error.contains("Liabilities:Card")
        );
        assert!(r.matched.is_empty() && !r.would_settle);

        // A non-SimpleFIN statement is compared with `rledger-statement-id:`, which
        // this account lacks: skipped, and the statement still verifies.
        let r = run(&ledger, &with("pdf", "4421"));
        assert!(matches!(r.account_id, AccountIdCheck::Skipped { .. }));
        assert!(r.would_settle);

        // No id on the statement: skipped.
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert!(matches!(r.account_id, AccountIdCheck::Skipped { .. }));
    }

    #[test]
    fn test_chain_issues_compare_each_commodity() {
        let doc = |link: &str, start: &str, end: &str| StatementDoc {
            index: 0,
            account: "A".into(),
            link: link.into(),
            start: date(start),
            end: date(end),
            path: String::new(),
        };
        let (a, b) = (
            doc("a", "2026-10-01", "2026-10-31"),
            doc("b", "2026-11-01", "2026-11-30"),
        );
        let bal = |v: &[(&str, &str)]| {
            v.iter()
                .map(|(n, c)| (dec(n), (*c).to_string()))
                .collect::<Vec<_>>()
        };
        let issues = chain_issues(
            &[&a, &b],
            &[bal(&[]), bal(&[("10", "USD"), ("3", "AAPL"), ("1", "VTI")])],
            &[bal(&[("10", "USD"), ("5", "AAPL")]), bal(&[])],
        );
        assert_eq!(issues.len(), 1, "{issues:?}");
        assert!(
            matches!(&issues[0], ChainIssue::OpeningMismatch { commodity, .. } if commodity == "AAPL")
        );
    }

    #[test]
    fn test_verify_statement_reports_near_misses() {
        let a = "Liabilities:Card";
        let ledger = vec![
            txn("2026-11-15", a, "-64.00", &[]),
            txn("2026-11-20", a, "-9.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-73.00", "stmt-11"),
        ];
        // The -64.00 line is 5 days before its entry: past a tolerance of 3,
        // within 6. The -9.00 line is 8 days off: no hint.
        let r = run(
            &ledger,
            &evidence(
                &[("2026-11-10", "-64.00"), ("2026-11-28", "-9.00")],
                "0",
                "-73.00",
            ),
        );
        assert_eq!(r.missing.len(), 2);
        assert_eq!(r.extra.len(), 2);
        assert_eq!(r.near_misses.len(), 1, "{:?}", r.near_misses);
        assert_eq!(r.near_misses[0].days_apart, 5);
        assert_eq!(r.near_misses[0].line.amount, dec("-64.00"));
        assert!(!r.would_settle, "a near miss never settles");
    }

    #[test]
    fn test_verify_feed_window_is_per_account() {
        let mut open = rustledger_core::Open::new(date("2026-01-01"), "Liabilities:Card");
        open.meta.insert(
            SIMPLEFIN_ID_KEY.to_string(),
            MetaValue::String("ACT-1".into()),
        );
        let ledger = vec![
            Directive::Open(open),
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let ev = vec![Ok(evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"))];
        let window = |d: &str| FeedWindowStart {
            start: date(d),
            source: WindowSource::EarliestTransaction,
        };
        let feed = |windows: &[(&str, &str)]| FeedCoverage {
            // Another account reaches back further; it is never borrowed.
            start: Some(date("2026-11-01")),
            account_ids: ["ACT-1", "ACT-2"].iter().map(ToString::to_string).collect(),
            windows: windows
                .iter()
                .map(|(id, d)| ((*id).to_string(), window(d)))
                .collect(),
        };
        let check = |f: &FeedCoverage| {
            verify(
                &refs,
                &ledger,
                &index,
                &ev,
                Some(f),
                &VerifyOptions::default(),
            )
            .accounts[0]
                .feed
                .clone()
        };
        assert_eq!(
            check(&feed(&[("ACT-1", "2026-12-05"), ("ACT-2", "2026-11-01")])),
            Some(FeedCheck::Gap {
                from: date("2026-12-01"),
                to: date("2026-12-04"),
                window: window("2026-12-05"),
            })
        );
        assert_eq!(
            check(&feed(&[("ACT-1", "2026-11-20")])),
            Some(FeedCheck::Covered {
                window: window("2026-11-20")
            })
        );
        assert_eq!(
            check(&feed(&[("ACT-2", "2026-11-01")])),
            Some(FeedCheck::NoTransactions)
        );
        // Decision 26: reported, but the account still verifies; a real gap
        // fails it.
        let ok = |f: &FeedCoverage| {
            verify(
                &refs,
                &ledger,
                &index,
                &ev,
                Some(f),
                &VerifyOptions::default(),
            )
            .ok
        };
        assert!(ok(&feed(&[("ACT-2", "2026-11-01")])));
        // A gap from an inferred window (the account's earliest transaction)
        // is a warning: a quiet account is normal (decision 26).
        assert!(ok(&feed(&[("ACT-1", "2026-12-05")])));
        // A gap from the recorded request window fails.
        let mut recorded = feed(&[("ACT-1", "2026-12-05")]);
        for w in recorded.windows.values_mut() {
            w.source = WindowSource::RequestWindow;
        }
        assert!(!ok(&recorded));
        assert!(check(&recorded).is_some_and(|c| c.fails()));
        assert!(!check(&feed(&[("ACT-1", "2026-12-05")])).is_some_and(|c| c.fails()));
    }

    fn custom_statement(d: &str, values: Vec<MetaValue>, start: Option<&str>) -> Directive {
        let mut c = rustledger_core::Custom::new(date(d), CUSTOM_STATEMENT_TYPE);
        c.values = values;
        if let Some(start) = start {
            c.meta.insert(
                STATEMENT_START_KEY.to_string(),
                MetaValue::Date(date(start)),
            );
        }
        c.meta.insert(
            STATEMENT_RECORD_KEY.to_string(),
            MetaValue::String("s.json".into()),
        );
        c.meta.insert(
            STATEMENT_PDF_KEY.to_string(),
            MetaValue::String("s.pdf".into()),
        );
        Directive::Custom(c)
    }

    fn link_and_account(link: &str) -> Vec<MetaValue> {
        vec![
            MetaValue::String(link.into()),
            MetaValue::Account("Liabilities:Card".into()),
        ]
    }

    #[test]
    fn test_find_statements_custom_form() {
        let ledger = [custom_statement(
            "2026-11-30",
            link_and_account("^stmt-11"),
            Some("2026-11-01"),
        )];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert!(index.problems.is_empty(), "{:?}", index.problems);
        let stmt = &index.statements[0];
        assert_eq!(
            (
                stmt.link.as_str(),
                stmt.account.as_str(),
                stmt.path.as_str()
            ),
            ("stmt-11", "Liabilities:Card", "s.json")
        );
        assert_eq!(index.form(stmt), StatementForm::Custom);
        assert_eq!(index.pdf(stmt), Some("s.pdf"));
    }

    #[test]
    fn test_find_statements_custom_form_problems() {
        let ledger = [
            custom_statement("2026-11-30", link_and_account("a"), None),
            custom_statement(
                "2026-11-30",
                vec![MetaValue::String("b".into())],
                Some("2026-11-01"),
            ),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert!(index.statements.is_empty());
        assert_eq!(index.problems.len(), 2, "{:?}", index.problems);
    }

    #[test]
    fn test_verify_statement_custom_form_settles_like_a_document() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &["stmt-11"]),
            custom_statement(
                "2026-11-30",
                link_and_account("stmt-11"),
                Some("2026-11-01"),
            ),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert_eq!(r.declared_by, StatementForm::Custom);
        assert_eq!(r.already_linked, 1);
        assert!(r.would_settle, "{r:?}");
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let counts = status_counts(&refs, &index, "Liabilities:Card", None);
        assert_eq!(counts.settled, 1);
    }

    #[test]
    fn test_count_statement_declarations() {
        let ledger = [
            statement_doc("2026-11-30", "2026-11-01", "a"),
            custom_statement("2026-11-30", link_and_account("b"), None),
            Directive::Document(Document::new(
                date("2026-11-30"),
                "Liabilities:Card",
                "x.pdf",
            )),
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
        ];
        assert_eq!(count_statement_declarations(&ledger), 2);
        assert_eq!(count_statement_declarations(&ledger[2..]), 0);
    }

    /// `n` consecutive days from 2026-11-01, one key of `amount` per day.
    fn daily(n: i64, amount: &str) -> Vec<(NaiveDate, Decimal)> {
        (0..n)
            .map(|d| {
                (
                    date("2026-11-01")
                        .checked_add(jiff::Span::new().days(d))
                        .unwrap(),
                    dec(amount),
                )
            })
            .collect()
    }

    #[test]
    fn test_match_lines_daily_same_amount_lines_settle() {
        // A daily fare: same-amount lines whose date windows chain into one
        // group spanning the month. Each line has its own same-day entry,
        // so every line matches its own day (13 used to be over the cap and
        // reported ambiguous).
        for n in [13, 30] {
            let keys = daily(n, "-2.90");
            let m = match_lines(&keys, &keys, 3);
            let n = usize::try_from(n).unwrap();
            assert_eq!(m.matched, (0..n).map(|i| (i, i)).collect::<Vec<_>>());
            assert!(m.ambiguous.is_empty() && m.missing.is_empty() && m.extra.is_empty());
            // Days differ, so nothing is called identical.
            assert!(m.interchangeable.is_empty());
        }
    }

    #[test]
    fn test_match_lines_one_duplicate_among_thirty_is_the_only_ambiguous_line() {
        let lines = daily(30, "-2.90");
        let mut entries = lines.clone();
        // A second entry on day 15 (index 14): only that day's line and its
        // two entries are ambiguous.
        entries.push(lines[14]);
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.ambiguous, vec![(vec![14], vec![14, 30])]);
        assert_eq!(m.matched.len(), 29);
        assert!(m.matched.iter().all(|&(l, e)| l == e && l != 14));
        assert!(m.missing.is_empty() && m.extra.is_empty());
    }

    #[test]
    fn test_match_lines_forty_identical_lines_finish_quickly() {
        let keys = vec![key("2026-11-18", "-5.00"); 40];
        let started = std::time::Instant::now();
        let m = match_lines(&keys, &keys, 3);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(1),
            "{:?}",
            started.elapsed()
        );
        assert_eq!(m.matched.len(), 40);
        assert_eq!(m.interchangeable.len(), 40);
        assert!(m.ambiguous.is_empty());
        // One entry more than lines: every entry could be the one left
        // over, so all are ambiguous, still quickly.
        let more = vec![key("2026-11-18", "-5.00"); 41];
        let started = std::time::Instant::now();
        let m = match_lines(&keys, &more, 3);
        assert!(started.elapsed() < std::time::Duration::from_secs(1));
        assert_eq!(m.ambiguous.len(), 1);
        assert_eq!((m.ambiguous[0].0.len(), m.ambiguous[0].1.len()), (40, 41));
        assert!(m.matched.is_empty());
    }

    #[test]
    fn test_match_lines_newest_first_statement_pairs_same_day() {
        // Banks often list newest first; entries are oldest first. Each line
        // still takes its same-day entry, not the first in file order.
        let entries = daily(6, "-2.90");
        let lines: Vec<_> = entries.iter().rev().copied().collect();
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(
            m.matched,
            (0..6).map(|i| (i, 5 - i)).collect::<Vec<_>>(),
            "{m:?}"
        );
    }

    #[test]
    fn test_match_lines_nearest_entry_wins_and_the_other_is_extra() {
        // One line, a same-day entry and one a day later: the same-day
        // entry matches; the later one is extra (the statement fails either
        // way, and the report points at the likely duplicate).
        let lines = [key("2026-11-10", "-2.90")];
        let entries = [key("2026-11-11", "-2.90"), key("2026-11-10", "-2.90")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.matched, vec![(0, 1)]);
        assert_eq!(m.extra, vec![0]);
        assert!(m.ambiguous.is_empty());
    }

    #[test]
    fn test_match_lines_interchangeable_only_for_identical_items() {
        // Lines on the 10th and 12th, two identical entries on the 11th:
        // either pairing is as good, but the lines differ, so neither pair
        // is called identical.
        let lines = [key("2026-11-10", "-2.90"), key("2026-11-12", "-2.90")];
        let entries = [key("2026-11-11", "-2.90"), key("2026-11-11", "-2.90")];
        let m = match_lines(&lines, &entries, 3);
        assert_eq!(m.matched.len(), 2);
        assert!(m.ambiguous.is_empty() && m.interchangeable.is_empty());
    }

    #[test]
    fn test_match_lines_dated_uses_purchase_dates_on_both_sides() {
        // Decision 27: a receipt entered on Dec 1 (no `transacted:`), the
        // statement line posted Dec 5 with a purchase date of Dec 1. By
        // posting date alone they were missing + extra; with both dates they
        // match.
        let receipt = (vec![date("2026-12-01")], dec("-25.00"));
        let posted_only = (vec![date("2026-12-05")], dec("-25.00"));
        let m = match_lines_dated(
            std::slice::from_ref(&posted_only),
            std::slice::from_ref(&receipt),
            3,
        );
        assert_eq!((m.missing, m.extra), (vec![0], vec![0]));
        let with_purchase = (vec![date("2026-12-05"), date("2026-12-01")], dec("-25.00"));
        let m = match_lines_dated(
            std::slice::from_ref(&with_purchase),
            std::slice::from_ref(&receipt),
            3,
        );
        assert_eq!(m.matched, vec![(0, 0)]);
        // An entry's own `transacted:` counts the same way.
        let entry = (vec![date("2026-12-09"), date("2026-12-01")], dec("-25.00"));
        let line = (vec![date("2026-12-02")], dec("-25.00"));
        assert_eq!(
            match_lines_dated(&[line], &[entry], 3).matched,
            vec![(0, 0)]
        );
    }

    #[test]
    fn test_match_lines_dated_extra_dates_making_two_candidates_is_ambiguous() {
        // The line's posting date reaches one entry and its purchase date
        // another: two different pairings, so nothing is guessed.
        let line = (vec![date("2026-12-10"), date("2026-12-01")], dec("-25.00"));
        let entries = [
            (vec![date("2026-12-01")], dec("-25.00")),
            (vec![date("2026-12-10")], dec("-25.00")),
        ];
        let m = match_lines_dated(&[line], &entries, 3);
        assert!(m.matched.is_empty(), "{m:?}");
        assert_eq!(m.ambiguous, vec![(vec![0], vec![0, 1])]);
    }

    #[test]
    fn test_verify_statement_line_transacted_date_matches() {
        // A receipt entered on its purchase date; the statement line is
        // posted four days later and gives the purchase date.
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-25.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-25.00", "stmt-11"),
        ];
        let mut ev = evidence(&[("2026-11-07", "-25.00")], "0", "-25.00");
        let r = run(&ledger, &ev);
        assert!(!r.would_settle && r.missing.len() == 1, "{r:?}");
        ev.lines[0].transacted = Some(date("2026-11-03"));
        let r = run(&ledger, &ev);
        assert!(r.would_settle, "{r:?}");
        assert_eq!(r.matched[0].days_apart, 0);
    }

    fn broker_evidence(lines: &[(&str, &str)], closing: &str) -> StatementEvidence {
        evidence(lines, "0", closing)
    }

    /// The statement-doc and closing helpers, for an account other than the
    /// card.
    fn on_account(mut d: Directive, account: &str) -> Directive {
        match &mut d {
            Directive::Document(doc) => doc.account = account.into(),
            Directive::Balance(b) => b.account = account.into(),
            _ => {}
        }
        d
    }

    #[test]
    fn test_verify_statement_sub_account_deposit_matches() {
        // The statement is on the parent; the deposit is posted to a
        // sub-account. It moves the balance, so it is matched like any
        // other entry.
        let ledger = vec![
            txn("2026-11-03", "Assets:Broker:Cash", "100.00", &[]),
            on_account(
                statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
                "Assets:Broker",
            ),
            on_account(closing("2026-12-01", "100.00", "stmt-11"), "Assets:Broker"),
        ];
        let r = run(
            &ledger,
            &broker_evidence(&[("2026-11-03", "100.00")], "100.00"),
        );
        assert!(r.would_settle, "{r:?}");
        assert_eq!(r.matched[0].entry.amount, dec("100.00"));
        // Balance only: the period's entries move the balance by 100.
        let r = run(&ledger, &broker_evidence(&[], "100.00"));
        assert!(r.would_settle, "{r:?}");
    }

    #[test]
    fn test_verify_statement_sub_account_transfer_is_not_an_entry() {
        // Moving cash from the parent to its sub-account changes nothing a
        // statement on the parent lists: not extra, not counted.
        let move_within = legs(
            "2026-11-04",
            &[
                ("Assets:Broker", "-40.00", "USD"),
                ("Assets:Broker:Cash", "40.00", "USD"),
            ],
        );
        let ledger = vec![
            txn("2026-11-03", "Assets:Broker", "100.00", &[]),
            move_within,
            on_account(
                statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
                "Assets:Broker",
            ),
            on_account(closing("2026-12-01", "100.00", "stmt-11"), "Assets:Broker"),
        ];
        let r = run(
            &ledger,
            &broker_evidence(&[("2026-11-03", "100.00")], "100.00"),
        );
        assert!(r.would_settle, "{r:?}");
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let counts = status_counts(&refs, &index, "Assets:Broker", None);
        assert_eq!(counts.unaccounted, 1);
    }

    #[test]
    fn test_status_counts_counts_sub_account_entries() {
        let ledger = [
            txn("2026-11-03", "Liabilities:Card:Fees", "-1.00", &["stmt-11"]),
            txn("2026-11-04", "Liabilities:Card:Fees", "-2.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let counts = status_counts(&refs, &index, "Liabilities:Card", None);
        assert_eq!((counts.settled, counts.unaccounted), (1, 1));
    }

    #[test]
    fn test_verify_statement_sub_account_uncovered_commodity_is_reported() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            legs("2026-11-04", &[("Liabilities:Card:Points", "50", "PTS")]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        let r = run(
            &ledger,
            &evidence(&[("2026-11-03", "-10.00")], "0", "-10.00"),
        );
        assert_eq!(r.not_covered.len(), 1, "{r:?}");
        assert_eq!(r.not_covered[0].commodity, "PTS");
        assert!(!r.would_settle);
    }

    #[test]
    fn test_entry_ref_description_is_the_canonical_join() {
        let t = Transaction::new(date("2026-11-03"), "")
            .with_payee("SHOP")
            .with_synthesized_posting(Posting::new(
                "Liabilities:Card",
                Amount::new(dec("-1"), "USD"),
            ));
        assert_eq!(entry_ref(0, &t, dec("-1"), "USD").description, "SHOP");
        let t = Transaction::new(date("2026-11-03"), "coffee").with_payee("SHOP");
        assert_eq!(
            entry_ref(0, &t, dec("-1"), "USD").description,
            "SHOP | coffee"
        );
        assert_eq!(
            entry_ref(0, &t, dec("-1"), "USD").description,
            t.description()
        );
    }

    #[test]
    fn test_chain_issues_short_slices_do_not_panic() {
        let ledger = [
            statement_doc("2026-10-31", "2026-10-01", "stmt-10"),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let stmts: Vec<&StatementDoc> = index.statements.iter().collect();
        assert!(chain_issues(&stmts, &[], &[]).is_empty());
    }

    #[test]
    fn test_verify_short_evidence_reports_unread() {
        let ledger = vec![
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "0", "stmt-11"),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        let report = verify(&refs, &ledger, &index, &[], None, &VerifyOptions::default());
        let s = &report.accounts[0].statements[0];
        assert!(s.error.is_some() && !s.would_settle && !report.ok);
    }

    #[test]
    fn test_find_statements_malformed_custom_keeps_its_account() {
        let ledger = [custom_statement(
            "2026-11-30",
            vec![MetaValue::Account("Liabilities:Card".into())],
            Some("2026-11-01"),
        )];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert_eq!(index.problems[0].account, "Liabilities:Card");
        // Shown under `--account`, and so is one naming no account at all.
        let options = VerifyOptions {
            account: Some("Liabilities:Card".into()),
            ..VerifyOptions::default()
        };
        assert_eq!(
            verify(&refs, &[], &index, &[], None, &options)
                .problems
                .len(),
            1
        );
        let ledger = [custom_statement(
            "2026-11-30",
            vec![MetaValue::String("x".into())],
            Some("2026-11-01"),
        )];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert_eq!(
            verify(&refs, &[], &index, &[], None, &options)
                .problems
                .len(),
            1
        );
    }

    #[test]
    fn test_verify_statement_line_near_period_end_matches_entry_booked_after() {
        // The line is on the 29th; its entry is booked on December 1st,
        // after the period. It matches (with an issue, as the closing
        // balance cannot count it), so the report names the cause instead
        // of a missing line.
        let ledger = vec![
            txn("2026-11-10", "Liabilities:Card", "-10.00", &[]),
            txn("2026-12-01", "Liabilities:Card", "-20.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-30.00", "stmt-11"),
        ];
        let ev = evidence(
            &[("2026-11-10", "-10.00"), ("2026-11-29", "-20.00")],
            "0",
            "-30.00",
        );
        let r = run(&ledger, &ev);
        assert!(r.missing.is_empty() && r.extra.is_empty(), "{r:?}");
        assert_eq!(r.matched.len(), 2);
        assert_eq!(r.matched[1].entry.date, date("2026-12-01"));
        assert_eq!(r.matched[1].days_apart, 2);
        assert!(
            r.issues
                .iter()
                .any(|i| i.contains("statement line 2") && i.contains("dated outside the period")),
            "{:?}",
            r.issues
        );
        assert!(!r.would_settle);
        assert!(r.settles().is_empty());

        // Booked on the 5th, outside the tolerance, but bought on the 29th
        // (`rledger-transacted:`): either date counts (decision 27).
        let mut ledger = ledger;
        let Directive::Transaction(t) = &mut ledger[1] else {
            unreachable!()
        };
        t.date = date("2026-12-05");
        t.meta.insert(
            TRANSACTED_KEY.to_string(),
            MetaValue::Date(date("2026-11-29")),
        );
        let r = run(&ledger, &ev);
        assert!(r.missing.is_empty(), "{r:?}");
        assert_eq!(r.matched[1].entry.date, date("2026-12-05"));
        assert_eq!(r.matched[1].days_apart, 0);
    }

    #[test]
    fn test_verify_statement_period_entry_beats_entry_outside_the_period() {
        // Two candidates for the line on the 30th: the period's entry on the
        // 29th wins over the closer one on December 1st, which is then
        // neither matched nor extra, and the statement settles.
        let ledger = vec![
            txn("2026-11-29", "Liabilities:Card", "-20.00", &[]),
            txn("2026-12-01", "Liabilities:Card", "-20.00", &[]),
            txn("2026-10-30", "Liabilities:Card", "-7.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-27.00", "stmt-11"),
        ];
        let mut ev = evidence(&[("2026-11-30", "-20.00")], "-7.00", "-27.00");
        ev.balances[0].opening = dec("-7.00");
        let r = run(&ledger, &ev);
        assert!(r.would_settle, "{r:?}");
        assert_eq!(r.matched.len(), 1);
        assert_eq!(r.matched[0].entry.date, date("2026-11-29"));
        assert!(r.extra.is_empty() && r.issues.is_empty(), "{r:?}");
    }

    #[test]
    fn test_verify_two_statements_claiming_the_same_entries_settle_neither() {
        // The same month declared twice: each would settle on its own, and
        // both would link the same entries, which the second link breaks.
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            txn("2026-11-05", "Liabilities:Card", "-20.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-a"),
            statement_doc("2026-11-30", "2026-11-01", "stmt-b"),
            closing("2026-12-01", "-30.00", "stmt-a"),
        ];
        let mut ledger = ledger;
        let Directive::Balance(b) = &ledger[4] else {
            unreachable!()
        };
        let mut b2 = b.clone();
        b2.meta.insert(
            STATEMENT_BALANCE_KEY.to_string(),
            MetaValue::String("stmt-b".into()),
        );
        ledger.push(Directive::Balance(b2));
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert!(index.problems.is_empty(), "{:?}", index.problems);
        let ev = evidence(
            &[("2026-11-03", "-10.00"), ("2026-11-05", "-20.00")],
            "0",
            "-30.00",
        );
        // Each alone would settle.
        for stmt in &index.statements {
            let alone = verify_statement(
                &refs,
                &ledger,
                &index,
                stmt,
                Ok(&ev),
                &VerifyOptions::default(),
            );
            assert!(alone.would_settle, "{alone:?}");
        }
        let report = verify(
            &refs,
            &ledger,
            &index,
            &[Ok(ev.clone()), Ok(ev)],
            None,
            &VerifyOptions::default(),
        );
        let statements = &report.accounts[0].statements;
        assert_eq!(statements.len(), 2);
        for (s, other) in statements.iter().zip(["stmt-b", "stmt-a"]) {
            assert!(!s.would_settle, "{s:?}");
            assert!(s.settles().is_empty());
            assert!(
                s.issues.iter().any(|i| i.starts_with("2 of its entries")
                    && i.contains(&format!("^{other}"))
                    && i.contains("resolve the overlap")),
                "{:?}",
                s.issues
            );
        }
        assert!(!report.ok);
    }

    #[test]
    fn test_feed_accounts_lists_accounts_with_a_simplefin_id() {
        let mut open = rustledger_core::Open::new(date("2026-01-01"), "Liabilities:Card");
        open.meta.insert(
            SIMPLEFIN_ID_KEY.to_string(),
            MetaValue::String("ACT-1".into()),
        );
        let ledger = [
            Directive::Open(open),
            Directive::Open(rustledger_core::Open::new(
                date("2026-01-01"),
                "Assets:Cash",
            )),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        assert_eq!(
            feed_accounts(&refs).into_iter().collect::<Vec<_>>(),
            vec!["Liabilities:Card".to_string()]
        );
    }

    #[test]
    fn test_statement_index_settling_finds_the_accounts_statement() {
        let ledger = [
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            txn("2026-11-03", "Liabilities:Card", "-1.00", &[]),
        ];
        let refs: Vec<&Directive> = ledger.iter().collect();
        let index = find_statements(&refs);
        assert_eq!(
            index
                .settling(["simplefin-x", "stmt-11"], "Liabilities:Card")
                .map(|s| s.link.as_str()),
            Some("stmt-11")
        );
        assert!(index.settling(["stmt-11"], "Assets:Cash").is_none());
        assert!(index.settling(["other"], "Liabilities:Card").is_none());
    }
}
