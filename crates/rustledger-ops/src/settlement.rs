//! Statement verification: does a ledger period agree with the bank's
//! statement for it? (**Experimental**, the read-only first step of #3399.)
//!
//! The model (#3399, and the ingestion decisions behind it):
//!
//! - A **statement** is a `document` directive with a `statement-start:`
//!   date. Its period runs from `statement-start` to the document's date,
//!   both inclusive, and it carries exactly one link, the statement's link.
//! - The statement's **closing balance** is a `balance` assertion dated the
//!   day after the period ends. Beancount does not allow links on `balance`,
//!   so the assertion names its statement with `statement: "<link>"`
//!   metadata ([`STATEMENT_BALANCE_KEY`]).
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
//! is written; adding statement links (`settle`) is a later step.

use std::collections::{BTreeMap, BTreeSet};

use rust_decimal::Decimal;
use rustledger_core::{Directive, MetaValue, NaiveDate, Transaction};

use crate::reconcile::{account_tree_total, transaction_total};

/// The default date tolerance, in days, between a statement line and the
/// entry it matches.
pub const DEFAULT_DATE_TOLERANCE_DAYS: u32 = 3;

/// The metadata key that marks a `document` as a statement, holding the
/// first day of its period.
pub const STATEMENT_START_KEY: &str = "statement-start";

/// The metadata key on a closing `balance` assertion naming the statement it
/// belongs to (the statement's link, with or without the leading `^`).
pub const STATEMENT_BALANCE_KEY: &str = "statement";

/// The metadata key holding a feed entry's customer-action (purchase) date.
pub const TRANSACTED_KEY: &str = "transacted";

/// The `open` metadata key that maps a ledger account to a `SimpleFIN`
/// account id (#3397).
pub const SIMPLEFIN_ID_KEY: &str = "simplefin-id";

/// Link prefixes that mark a feed link. A link with one of these prefixes
/// makes an entry provisional unless a statement link settles it.
pub const FEED_LINK_PREFIXES: &[&str] = &["simplefin-"];

/// Components of the line/entry graph with more statement lines than this
/// are reported as ambiguous without trying every matching.
const MAX_COMPONENT_LINES: usize = 12;

/// A statement `document` found in the ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementDoc {
    /// Index of the `document` directive in the entries given to
    /// [`find_statements`].
    pub index: usize,
    /// The account the statement is for.
    pub account: String,
    /// The statement's link (without `^`).
    pub link: String,
    /// First day of the period (`statement-start:`).
    pub start: NaiveDate,
    /// Last day of the period (the document's date).
    pub end: NaiveDate,
    /// The document's path, as written in the ledger.
    pub path: String,
}

/// A `document` with `statement-start:` that is not a usable statement.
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
}

impl StatementIndex {
    /// The statement whose link is `link`, if any.
    #[must_use]
    pub fn by_link(&self, link: &str) -> Option<&StatementDoc> {
        self.by_link.get(link).map(|&i| &self.statements[i])
    }

    /// The statement of `account` that one of `links` names, if any.
    fn settling<'a>(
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

/// Find the statement documents among `entries`.
///
/// A `document` with `statement-start:` is a statement when the value is a
/// date no later than the document's date and the document carries exactly
/// one link that no earlier statement document already uses. Any other is
/// reported in [`StatementIndex::problems`].
#[must_use]
pub fn find_statements(entries: &[&Directive]) -> StatementIndex {
    let mut index = StatementIndex::default();
    let mut found = Vec::new();
    let mut seen_links = BTreeSet::new();
    for (i, d) in entries.iter().enumerate() {
        let Directive::Document(doc) = d else {
            continue;
        };
        let Some(start) = doc.meta.get(STATEMENT_START_KEY) else {
            continue;
        };
        let account = doc.account.as_str().to_string();
        let mut problem = |message: String| {
            index.problems.push(DocumentProblem {
                index: i,
                location: None,
                account: account.clone(),
                message,
            });
        };
        let MetaValue::Date(start) = start else {
            problem(format!(
                "`{STATEMENT_START_KEY}:` must be a date, found {start}"
            ));
            continue;
        };
        if *start > doc.date {
            problem(format!(
                "`{STATEMENT_START_KEY}: {start}` is after the document's date {}",
                doc.date
            ));
            continue;
        }
        let links: Vec<&str> = doc
            .links
            .iter()
            .map(rustledger_core::Link::as_str)
            .collect();
        let [link] = links.as_slice() else {
            problem(format!(
                "a statement document carries exactly one link, found {}",
                links.len()
            ));
            continue;
        };
        if !seen_links.insert((*link).to_string()) {
            problem(format!(
                "^{link} is already the link of another statement document"
            ));
            continue;
        }
        found.push(StatementDoc {
            index: i,
            account: account.clone(),
            link: (*link).to_string(),
            start: *start,
            end: doc.date,
            path: doc.path.clone(),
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
    /// Signed amount: positive is money into the account.
    pub amount: Decimal,
    /// The bank's description.
    pub description: String,
    /// The bank's id for the line, when it gives one.
    pub id: Option<String>,
}

/// What a statement's evidence file says, in the statement's one currency.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementEvidence {
    /// First day of the period, as the file states it.
    pub start: NaiveDate,
    /// Last day of the period, as the file states it.
    pub end: NaiveDate,
    /// The statement's currency.
    pub currency: String,
    /// Balance at the start of the period.
    pub opening: Decimal,
    /// Balance at the end of the period.
    pub closing: Decimal,
    /// The statement's lines; empty for a balance-only statement.
    pub lines: Vec<StatementLine>,
}

/// The feed's coverage, for the feed-gap check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedCoverage {
    /// First day the feed covers (its earliest posted date).
    pub start: NaiveDate,
    /// The feed's account ids (matched against `simplefin-id:` on `open`).
    pub account_ids: BTreeSet<String>,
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
    /// Net amount it posts to the statement's account, in the statement's
    /// currency.
    pub amount: Decimal,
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
    /// Entry date minus line date, in days.
    pub days_apart: i64,
    /// Whether the line is one of a group of identical lines paired, in
    /// order, with identical entries: any pairing links the same entries.
    #[cfg_attr(feature = "serde", serde(skip_serializing_if = "std::ops::Not::not"))]
    pub interchangeable: bool,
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

/// The balance check of one statement.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
pub struct BalanceResult {
    /// The statement's currency.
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
    /// The document's path, as written in the ledger.
    pub document: String,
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
    /// Lines and entries that could not be paired without guessing.
    pub ambiguous: Vec<AmbiguousGroup>,
    /// The balance check (`None` without evidence).
    pub balance: Option<BalanceResult>,
    /// Anything else that stops the statement from settling.
    pub issues: Vec<String>,
    /// Whether settling would link the statement now: every line matched
    /// exactly one entry, no entry is left over, the balance holds, and
    /// nothing in `issues`.
    pub would_settle: bool,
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
    /// The feed starts no later than the day after the last statement.
    Covered,
    /// Days after the last statement that the feed does not cover.
    Gap {
        /// First uncovered day.
        from: NaiveDate,
        /// Last uncovered day.
        to: NaiveDate,
    },
    /// The account has no `simplefin-id:` naming an account of the feed.
    NotInFeed,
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
    /// settle, no chain break, no feed gap, no unusable statement document.
    pub ok: bool,
    /// The date tolerance used, in days.
    pub date_tolerance_days: u32,
    /// The first day the feed covers, when a feed was given.
    pub feed_start: Option<NaiveDate>,
    /// Statement documents that could not be used.
    pub problems: Vec<DocumentProblem>,
    /// One report per account with statements.
    pub accounts: Vec<AccountReport>,
}

/// The outcome of [`match_lines`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LineMatching {
    /// `(line, entry)` index pairs that matched.
    pub matched: Vec<(usize, usize)>,
    /// The pairs of `matched` from groups of identical lines: every largest
    /// pairing of the group links the same entries, so the pairing within
    /// it (made in order) changes nothing that settling would do.
    pub interchangeable: Vec<(usize, usize)>,
    /// Lines with no entry.
    pub missing: Vec<usize>,
    /// Entries with no line.
    pub extra: Vec<usize>,
    /// Groups of `(lines, entries)` that pair up in more than one way.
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

/// Days from `a` to `b` (`b - a`).
fn days_between(a: NaiveDate, b: NaiveDate) -> i64 {
    // Civil dates span at most ~20 000 years, far inside i64 even in days.
    i64::from((b - a).get_days())
}

/// Match statement lines to candidate entries, each given as
/// `(date, amount)`.
///
/// A line and an entry can pair when their amounts are equal and their
/// dates at most `tolerance_days` apart. The possible pairs split into
/// independent groups; within each group:
///
/// - if every largest set of pairs links the same entries, the group
///   matches: its lines pair with those entries (in order when several
///   pairings exist, as for two identical same-day lines and two identical
///   entries; those pairs are also listed in
///   [`LineMatching::interchangeable`]), its other lines are missing and its
///   other entries extra;
/// - otherwise the group is ambiguous (for instance one line and two
///   same-day, same-amount entries), and nothing in it matches: which entry
///   is right is never guessed.
///
/// A line with no possible entry is missing; an entry with no possible line
/// is extra.
#[must_use]
pub fn match_lines(
    lines: &[(NaiveDate, Decimal)],
    entries: &[(NaiveDate, Decimal)],
    tolerance_days: u32,
) -> LineMatching {
    let tolerance = i64::from(tolerance_days);
    let edges: Vec<Vec<usize>> = lines
        .iter()
        .map(|(ld, la)| {
            entries
                .iter()
                .enumerate()
                .filter(|(_, (ed, ea))| ea == la && days_between(*ld, *ed).abs() <= tolerance)
                .map(|(j, _)| j)
                .collect()
        })
        .collect();

    // Connected components over lines (0..n) and entries (n..n+m).
    let n = lines.len();
    let mut parent: Vec<usize> = (0..n + entries.len()).collect();
    for (i, js) in edges.iter().enumerate() {
        for &j in js {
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
    for (comp_lines, comp_entries) in components.into_values() {
        match (comp_lines.as_slice(), comp_entries.as_slice()) {
            ([], es) => out.extra.extend_from_slice(es),
            (ls, []) => out.missing.extend_from_slice(ls),
            ([l], [e]) => out.matched.push((*l, *e)),
            _ => match settled_maximum_matching(&comp_lines, &edges) {
                Some((pairs, interchangeable)) => {
                    if interchangeable {
                        out.interchangeable.extend(pairs.iter().copied());
                    }
                    let used_lines: BTreeSet<usize> = pairs.iter().map(|p| p.0).collect();
                    let used_entries: BTreeSet<usize> = pairs.iter().map(|p| p.1).collect();
                    out.missing
                        .extend(comp_lines.iter().filter(|l| !used_lines.contains(l)));
                    out.extra
                        .extend(comp_entries.iter().filter(|e| !used_entries.contains(e)));
                    out.matched.extend(pairs);
                }
                None => out.ambiguous.push((comp_lines, comp_entries)),
            },
        }
    }
    out.matched.sort_unstable();
    out.interchangeable.sort_unstable();
    out.missing.sort_unstable();
    out.extra.sort_unstable();
    out
}

/// A largest matching of `lines` over `edges` (the first found, lines
/// taking entries in order), and whether there are several, when every
/// largest matching links the same entries. `None` when two largest
/// matchings link different entries (or the group is too large to search).
fn settled_maximum_matching(
    lines: &[usize],
    edges: &[Vec<usize>],
) -> Option<(Vec<(usize, usize)>, bool)> {
    struct Search<'a> {
        lines: &'a [usize],
        edges: &'a [Vec<usize>],
        used: BTreeSet<usize>,
        current: Vec<(usize, usize)>,
        best: Vec<(usize, usize)>,
        best_entries: BTreeSet<usize>,
        best_count: usize,
        same_entries: bool,
    }
    impl Search<'_> {
        fn run(&mut self, k: usize) {
            if k == self.lines.len() {
                match self.current.len().cmp(&self.best.len()) {
                    std::cmp::Ordering::Greater => {
                        self.best = self.current.clone();
                        self.best_entries = self.used.clone();
                        self.best_count = 1;
                        self.same_entries = true;
                    }
                    std::cmp::Ordering::Equal => {
                        self.best_count += 1;
                        if self.used != self.best_entries {
                            self.same_entries = false;
                        }
                    }
                    std::cmp::Ordering::Less => {}
                }
                return;
            }
            let line = self.lines[k];
            for &e in &self.edges[line] {
                if self.used.insert(e) {
                    self.current.push((line, e));
                    self.run(k + 1);
                    self.current.pop();
                    self.used.remove(&e);
                }
            }
            // Leaving the line unmatched is only worth exploring if a
            // matching that size could still tie or beat the best.
            if self.current.len() + (self.lines.len() - k - 1) >= self.best.len() {
                self.run(k + 1);
            }
        }
    }
    if lines.len() > MAX_COMPONENT_LINES {
        return None;
    }
    let mut search = Search {
        lines,
        edges,
        used: BTreeSet::new(),
        current: Vec::new(),
        best: Vec::new(),
        best_entries: BTreeSet::new(),
        best_count: 0,
        same_entries: true,
    };
    search.run(0);
    search
        .same_entries
        .then_some((search.best, search.best_count > 1))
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

fn posts_to(txn: &Transaction, account: &str) -> bool {
    txn.postings.iter().any(|p| p.account.as_str() == account)
}

fn describe(txn: &Transaction) -> String {
    let narration = txn.narration.as_str();
    match txn.payee.as_ref().map(rustledger_core::InternedStr::as_str) {
        Some(payee) if !payee.is_empty() && !narration.is_empty() => {
            format!("{payee} | {narration}")
        }
        Some(payee) if !payee.is_empty() => payee.to_string(),
        _ => narration.to_string(),
    }
}

fn entry_ref(index: usize, txn: &Transaction, amount: Decimal) -> EntryRef {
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
        description: describe(txn),
        links,
    }
}

fn line_ref(i: usize, line: &StatementLine) -> LineRef {
    LineRef {
        line: i + 1,
        date: line.date,
        amount: line.amount,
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
/// explicit tolerance)`, plus an issue when it is missing or does not name
/// the statement.
type Assertion = (Decimal, String, Option<Decimal>);

fn closing_assertion(
    entries: &[&Directive],
    stmt: &StatementDoc,
    currency: Option<&str>,
) -> (Option<Assertion>, Option<String>) {
    let Ok(day_after) = stmt.end.tomorrow() else {
        return (
            None,
            Some("the period ends on the last representable day".into()),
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
    (None, Some(issue))
}

/// Verify one statement against the ledger.
///
/// `entries` are the ledger's directives (statement documents, `balance`
/// assertions and the entries to match); `balance_view` is what balances
/// are computed from (the entries plus any padding, see
/// `Ledger::balance_view`). `evidence` is what the statement's file says,
/// or why it could not be read.
///
/// The closing balance holds as `rledger check` would hold the statement's
/// closing `balance` assertion: the account's balance, sub-accounts
/// included, within [`rustledger_booking::balance_tolerance`] of the
/// assertion's amount (its explicit `~ tolerance` when it has one; the
/// statement's closing balance when there is no assertion).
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
        start: stmt.start,
        end: stmt.end,
        error: None,
        lines: None,
        already_linked: 0,
        matched: Vec::new(),
        missing: Vec::new(),
        extra: Vec::new(),
        ambiguous: Vec::new(),
        balance: None,
        issues: Vec::new(),
        would_settle: false,
    };
    let evidence = match evidence {
        Ok(e) => e,
        Err(reason) => {
            report.error = Some(reason.to_string());
            let (_, issue) = closing_assertion(entries, stmt, None);
            report.issues.extend(issue);
            return report;
        }
    };
    let currency = evidence.currency.as_str();
    let account = stmt.account.as_str();
    report.lines = Some(evidence.lines.len());

    // The file must describe the document's period, and its lines must lie
    // in it and add up from the opening to the closing balance.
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
    let movement = evidence.closing - evidence.opening;
    if !evidence.lines.is_empty() {
        let lines_sum: Decimal = evidence.lines.iter().map(|l| l.amount).sum();
        if lines_sum != movement {
            report.issues.push(format!(
                "the statement's lines sum to {lines_sum} {currency}, but its balances move by {movement} {currency}"
            ));
        }
    }
    let (assertion, issue) = closing_assertion(entries, stmt, Some(currency));
    report.issues.extend(issue);
    if let Some((amount, _, _)) = &assertion
        && *amount != evidence.closing
    {
        report.issues.push(format!(
            "the closing `balance` assertion says {amount} {currency}, the statement {} {currency}",
            evidence.closing
        ));
    }
    // The tolerance `rledger check` gives the closing assertion, from the
    // one function its balance check calls, so the two cannot disagree.
    let tolerance = match &assertion {
        Some((amount, _, explicit)) => {
            rustledger_booking::balance_tolerance(*amount, *explicit, options.tolerance_multiplier)
        }
        None => rustledger_booking::balance_tolerance(
            evidence.closing,
            None,
            options.tolerance_multiplier,
        ),
    };

    // The pool: the period's entries on this account in this currency that
    // no other statement of this account settles.
    let mut pool: Vec<EntryRef> = Vec::new();
    for (i, d) in entries.iter().enumerate() {
        let Some(txn) = real_transaction(d) else {
            continue;
        };
        if txn.date < stmt.start || txn.date > stmt.end || !posts_to(txn, account) {
            continue;
        }
        if !txn.postings.iter().any(|p| {
            p.account.as_str() == account
                && p.amount().is_some_and(|a| a.currency.as_str() == currency)
        }) {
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
        pool.push(entry_ref(i, txn, transaction_total(txn, account, currency)));
    }

    // Sub-accounts included, as a `balance` assertion counts them.
    let ledger_opening = account_tree_total(balance_view, account, currency, |d| d < stmt.start);
    let actual = account_tree_total(balance_view, account, currency, |d| d <= stmt.end);
    let difference = actual - evidence.closing;
    report.balance = Some(BalanceResult {
        currency: currency.to_string(),
        statement_opening: evidence.opening,
        ledger_opening,
        expected: evidence.closing,
        actual,
        difference,
        tolerance,
        holds: difference.abs() <= tolerance,
    });

    if evidence.lines.is_empty() {
        // Balance-only: the period's entries must move the opening balance
        // to the closing one.
        let pool_sum: Decimal = pool.iter().map(|e| e.amount).sum();
        if (pool_sum - movement).abs() > tolerance {
            report.issues.push(format!(
                "the period's entries move the balance by {pool_sum} {currency}, the statement by {movement} {currency}"
            ));
        }
    } else {
        let line_keys: Vec<_> = evidence.lines.iter().map(|l| (l.date, l.amount)).collect();
        let entry_keys: Vec<_> = pool.iter().map(|e| (e.date, e.amount)).collect();
        let m = match_lines(&line_keys, &entry_keys, options.date_tolerance_days);
        let line = |i: usize| line_ref(i, &evidence.lines[i]);
        report.matched = m
            .matched
            .iter()
            .map(|&(l, e)| MatchedPair {
                line: line(l),
                entry: pool[e].clone(),
                days_apart: days_between(evidence.lines[l].date, pool[e].date),
                interchangeable: m.interchangeable.contains(&(l, e)),
            })
            .collect();
        report.missing = m.missing.iter().map(|&l| line(l)).collect();
        report.extra = m.extra.iter().map(|&e| pool[e].clone()).collect();
        report.ambiguous = m
            .ambiguous
            .iter()
            .map(|(ls, es)| AmbiguousGroup {
                lines: ls.iter().map(|&l| line(l)).collect(),
                entries: es.iter().map(|&e| pool[e].clone()).collect(),
            })
            .collect();
    }

    report.would_settle = report.missing.is_empty()
        && report.extra.is_empty()
        && report.ambiguous.is_empty()
        && report.issues.is_empty()
        && report.balance.as_ref().is_some_and(|b| b.holds);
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
        if !posts_to(txn, account) {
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
/// contiguity, and each opening balance against the previous closing.
///
/// `closings[i]` and `openings[i]` are statement `i`'s closing and opening
/// balances with their currency, where known.
#[must_use]
pub fn chain_issues(
    statements: &[&StatementDoc],
    openings: &[Option<(Decimal, String)>],
    closings: &[Option<(Decimal, String)>],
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
        if let (Some((expected, ec)), Some((actual, ac))) = (&closings[k], &openings[k + 1])
            && ec == ac
            && expected != actual
        {
            issues.push(ChainIssue::OpeningMismatch {
                statement: next.link.clone(),
                previous: prev.link.clone(),
                expected: *expected,
                actual: *actual,
                difference: *actual - *expected,
            });
        }
    }
    issues
}

/// Verify every statement of the ledger (or of
/// [`VerifyOptions::account`]).
///
/// `evidence[i]` is what the file of `index.statements[i]` says, or why it
/// could not be read. `feed` enables the feed-gap check.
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
        let statements: Vec<StatementReport> = stmt_ids
            .iter()
            .map(|&i| {
                verify_statement(
                    entries,
                    balance_view,
                    index,
                    &index.statements[i],
                    evidence[i].as_ref().map_err(String::as_str),
                    options,
                )
            })
            .collect();
        let openings: Vec<_> = stmt_ids
            .iter()
            .map(|&i| {
                evidence[i]
                    .as_ref()
                    .ok()
                    .map(|e| (e.opening, e.currency.clone()))
            })
            .collect();
        let closings: Vec<_> = stmt_ids
            .iter()
            .map(|&i| match &evidence[i] {
                Ok(e) => Some((e.closing, e.currency.clone())),
                Err(_) => closing_assertion(entries, &index.statements[i], None)
                    .0
                    .map(|(amount, currency, _)| (amount, currency)),
            })
            .collect();
        let chain = chain_issues(&stmts, &openings, &closings);
        let feed_check = feed.zip(feed_ids.as_ref()).map(|(feed, ids)| {
            let mapped = ids
                .get(account)
                .is_some_and(|id| feed.account_ids.contains(id));
            let last_end = stmts.iter().map(|s| s.end).max();
            match (mapped, last_end.and_then(|e| e.tomorrow().ok())) {
                (false, _) => FeedCheck::NotInFeed,
                (true, Some(next)) if feed.start > next => FeedCheck::Gap {
                    from: next,
                    to: feed.start.yesterday().unwrap_or(feed.start),
                },
                (true, _) => FeedCheck::Covered,
            }
        });
        let ok = !statements.is_empty()
            && statements.iter().all(|s| s.would_settle)
            && chain.is_empty()
            && !matches!(feed_check, Some(FeedCheck::Gap { .. }));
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
        .filter(|p| options.account.as_ref().is_none_or(|a| *a == p.account))
        .cloned()
        .collect();
    VerifyReport {
        ok: !reports.is_empty() && reports.iter().all(|a| a.ok) && problems.is_empty(),
        date_tolerance_days: options.date_tolerance_days,
        feed_start: feed.map(|f| f.start),
        problems,
        accounts: reports,
    }
}

/// Each account's `simplefin-id:` from its `open` directive.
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
            currency: "USD".into(),
            opening: dec(opening),
            closing: dec(closing),
            lines: lines
                .iter()
                .map(|(d, a)| StatementLine {
                    date: date(d),
                    amount: dec(a),
                    description: String::new(),
                    id: None,
                })
                .collect(),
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
        assert_eq!(r.balance.as_ref().unwrap().difference, dec("-200.00"));
        assert!(!r.would_settle);
    }

    #[test]
    fn test_verify_statement_balance_only_by_sum() {
        let ledger = vec![
            txn("2026-11-03", "Liabilities:Card", "-10.00", &[]),
            statement_doc("2026-11-30", "2026-11-01", "stmt-11"),
            closing("2026-12-01", "-10.00", "stmt-11"),
        ];
        assert!(run(&ledger, &evidence(&[], "0", "-10.00")).would_settle);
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
        let usd = |s: &str| Some((dec(s), "USD".to_string()));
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
        let b = r.balance.as_ref().unwrap();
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
        assert!(!r.balance.as_ref().unwrap().holds);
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
        assert_eq!(r.balance.as_ref().unwrap().actual, dec("-11.00"));
    }
}
