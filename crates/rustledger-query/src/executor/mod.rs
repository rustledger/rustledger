//! BQL Query Executor.
//!
//! Executes parsed BQL queries against a set of Beancount directives.

mod functions;
mod summarize;
mod types;

pub use summarize::SummaryAccounts;
pub use system_tables::system_table_columns;
use types::AccountInfo;
use types::EntryRef;
pub(crate) use types::python_ymd;
pub use types::{
    CreatedTables, Interval, IntervalUnit, PostingContext, QueryResult, Row, SourceLocation, Table,
    TransactionRef, Value, WindowContext, is_hidden_meta_key,
};

use parking_lot::RwLock;

use rustc_hash::FxHashMap;

use rust_decimal::Decimal;
use rustledger_core::py_regex::{self, PyRegex, PyRegexError, WordBoundaryError};
use rustledger_core::{Amount, Directive, Inventory, NaiveDate, Position};
#[cfg(test)]
use rustledger_core::{MetaValue, Transaction};
use rustledger_loader::SourceMap;
use rustledger_parser::Spanned;
use std::sync::Arc;

use crate::ast::{Expr, FromClause, FunctionCall, Query, SelectQuery, Target};
use crate::error::QueryError;

/// Compute a posting's `weight` — the cost-converted amount used for
/// transaction balancing.
///
/// Both the arithmetic and the cost-beats-price ladder come from
/// [`rustledger_booking::posting_weight`], shared with the budget report's
/// actual-spend accrual, so those two cannot drift from each other.
///
/// It is NOT the balance validator's rule and must not be described as one.
/// `posting_weight`'s own docs spell out where it diverges from
/// `calculate_residual`'s `residual_weight` (a cost number carrying no
/// currency, and a bare `{}` refusing to fall through to a price). Claiming
/// the two cannot drift would send someone chasing a `weight`-vs-`rledger
/// check` disagreement into "aligning" the residual — which is issue #1026
/// re-introduced, flipping E3001 for every ledger holding a bare-cost-plus-
/// price posting. `currency_accounts` re-derives the ladder on the DTO types
/// and differs deliberately as well; see its own comments.
/// Notably `{{total}}`/`PerUnitFromTotal` specs take the preserved total
/// (sign following units) rather than recomputing `units × per_unit`, which
/// for a non-terminating per-unit division would be off in the last of
/// `rust_decimal`'s 28 digits (#1106/#1113), and `@@` credit-side postings
/// flip sign (issue #1052).
///
/// Returns `Value::Null` for postings without resolved units. Used by
/// both [`Executor::build_postings_table`] (the `#postings` table
/// builder) and [`Executor::evaluate_column`] (the default-FROM column
/// accessor) so the two paths can't drift again.
/// The BQL-facing rendering of a `Decimal` overflow (#1863).
///
/// A query cell has no error code, so this carries the currency in the message
/// instead — the same information `E4004` puts in its context field.
fn overflow_err(currency: &rustledger_core::Currency) -> QueryError {
    QueryError::Evaluation(format!(
        "{currency} amount exceeds the representable range (±7.9e28); \
         split the transaction, or denominate it in larger units \
         (thousands, millions) so the number is smaller"
    ))
}

/// `units x per-unit cost`, with the scale the multiplication invents stripped
/// (#1963).
///
/// ONE implementation, because `WEIGHT()` reaches this arithmetic down two
/// paths — a bare `Position` and every position inside an `Inventory` — and the
/// first fix for #1963 patched only the first. The two then disagreed with each
/// other as well as with the column: `WEIGHT(position)` gave `100` where
/// `WEIGHT(SUM(position))` still gave `100.00000000000000000000000000`.
///
/// Why the arithmetic is re-derived here at all, why the strip is conditional,
/// and what it still does not recover are documented at the `WEIGHT` arm.
fn position_cost_total(units: &Amount, cost: &rustledger_core::Cost) -> Result<Amount, QueryError> {
    /// Past any scale a cost is plausibly WRITTEN with. A heuristic, not an
    /// invariant - see the `WEIGHT` arm.
    const ARTIFACT_SCALE: u32 = 12;

    // `checked_mul`, matching the `COST` arm. A saturating or wrapping product
    // would certify a weight that never existed - the unsoundness #1863
    // removed from the residual path.
    let raw = units
        .number
        .checked_mul(cost.number)
        .ok_or_else(|| overflow_err(&cost.currency))?;
    let total = if raw.scale() > ARTIFACT_SCALE {
        raw.normalize()
    } else {
        raw
    };
    Ok(Amount::new(total, cost.currency.clone()))
}

/// `weight(position)` or `cost(position)` of `posting`, as the default FROM
/// computes it, or `None` to take the value path, as it does then: for a cost
/// not booked to a number and a currency, and for every other function.
///
/// ONE route for every row source (#2442). The default FROM calls it with the
/// row's posting, and a table row (`#postings`, a subquery, a created table)
/// with the posting it was read from (see `RowOrigin`), so no source keeps a
/// parallel computation that has to keep agreeing with it.
pub(super) fn posting_function(
    name_upper: &str,
    posting: &rustledger_core::Posting,
) -> Option<Result<Value, QueryError>> {
    match name_upper {
        "WEIGHT" => Some(Ok(compute_posting_weight(posting))),
        "COST" => compute_posting_cost(posting),
        _ => None,
    }
}

pub(super) fn compute_posting_weight(posting: &rustledger_core::Posting) -> Value {
    rustledger_booking::posting_weight(posting).map_or(Value::Null, Value::Amount)
}

/// `COST(position)` over the posting column, from the posting's booked cost
/// (#2425): signed like the units, as the value path's `units × per-unit` is.
///
/// Through the canonical `cost_number_weight`, which for a per-unit cost is
/// that same product and for a total-carrying one (`PerUnitFromTotal`, a
/// `{{T}}` buy or the sale that empties such a lot) is the total. A
/// `Value::Position` holds only the resolved per-unit cost, so the value path
/// gave `3 × 166.66…67` = 500.00…01 for a lot that cost 500, where `weight`
/// gives 500, and an account's `sum(cost(position))` missed zero by 1E-26.
///
/// `None` when the posting's cost is not booked to a number and a currency;
/// the value path answers then, as it always did.
pub(super) fn compute_posting_cost(
    posting: &rustledger_core::Posting,
) -> Option<Result<Value, QueryError>> {
    let units = posting.amount()?;
    let Some(cost) = posting.cost.as_deref() else {
        return Some(Ok(Value::Amount(units.clone())));
    };
    let (number, currency) = (cost.number.as_ref()?, cost.currency.as_ref()?);
    Some(
        rustledger_booking::cost_number_weight(units.number, number)
            .map(|total| Value::Amount(Amount::new(total, currency.clone())))
            .ok_or_else(|| overflow_err(currency)),
    )
}

/// The former `#balances.discrepancy` key, retained when an assertion has no
/// source identity or multiple assertions share one source location.
type DiscrepancyValueKey = (
    rustledger_core::NaiveDate,
    String,
    String,
    rustledger_core::Decimal,
);

/// A directive's source identity for `#balances.discrepancy`: its file and the
/// start of its span. Both sides of the lookup (the loader's discrepancies and
/// the `#balances` rows) key through this one function, so they cannot drift.
pub(super) const fn source_key(file_id: u16, span: rustledger_core::Span) -> SourceKey {
    (file_id, span.start())
}

/// See [`source_key`].
pub(super) type SourceKey = (u16, usize);

/// The lookup for `#balances.discrepancy`: a unique source location wins;
/// the former value key covers unspanned or ambiguous assertions.
#[derive(Default)]
struct DiscrepancyMap {
    by_source: FxHashMap<SourceKey, Option<Amount>>,
    by_value: FxHashMap<DiscrepancyValueKey, Amount>,
}

/// A deferred computation of a ledger's balance discrepancies.
type LazyDiscrepancies<'a> =
    Box<dyn Fn() -> Vec<rustledger_loader::BalanceDiscrepancy> + Send + Sync + 'a>;

/// Where a query's `#balances.discrepancy` values come from.
///
/// The balance checker computes them, so they exist only for a load that
/// validated (#2180). A host that loaded without validation can defer the
/// work with [`Self::Lazy`]: it runs only when a query reads the column
/// (#2823).
pub enum BalanceDiscrepancies<'a> {
    /// Nothing can supply them: the column reports NULL.
    Unavailable,
    /// The list a validating load returned
    /// ([`rustledger_loader::Ledger::balance_discrepancies`]).
    Known(Vec<rustledger_loader::BalanceDiscrepancy>),
    /// Computed at most once, and only when a query reads the column, from
    /// its compiled form (a `SELECT *`, a subquery, or a `CREATE TABLE AS`
    /// over `#balances` counts). Typically
    /// [`rustledger_loader::recompute_balance_discrepancies`].
    Lazy(LazyDiscrepancies<'a>),
}

impl<'a> BalanceDiscrepancies<'a> {
    /// Deferred discrepancies for a ledger loaded WITHOUT validation: on the
    /// first query that reads the column they are recomputed from the files
    /// in `source_map` by the loader's own validating pipeline
    /// ([`rustledger_loader::recompute_balance_discrepancies`]), and kept in
    /// `memo`, so a session or batch that builds an executor per query
    /// computes them once (#2823). [`Self::Unavailable`] when `source_map`
    /// holds no file (directives an embedder handed in, with no source).
    ///
    /// `options` are the ones the ledger was loaded with, including any
    /// plugins a host ran on top of the file's own (`extra_plugins`), so the
    /// rerun validates the same data the queries see.
    #[must_use]
    pub fn recomputed_from(
        source_map: &'a SourceMap,
        options: rustledger_loader::LoadOptions,
        memo: &'a std::sync::OnceLock<Vec<rustledger_loader::BalanceDiscrepancy>>,
    ) -> Self {
        if source_map.files().is_empty() {
            return Self::Unavailable;
        }
        Self::Lazy(Box::new(move || {
            memo.get_or_init(|| {
                rustledger_loader::recompute_balance_discrepancies(source_map, &options)
            })
            .clone()
        }))
    }
}

/// What a loaded ledger tells the query engine besides its directives.
///
/// Built by every host that runs user queries (the CLI, the WASM API, the
/// FFI component) and handed to [`Executor::for_ledger`], so they configure
/// an executor the same way rather than each copying the setup (#2825).
pub struct LedgerContext<'a> {
    /// Config-aware account classification (`name_*` options).
    pub account_types: rustledger_core::AccountTypes,
    /// The ledger's effective booking method.
    pub booking_method: rustledger_core::BookingMethod,
    /// The `CLOSE` / `CLEAR` summary accounts from the options.
    pub summary_accounts: SummaryAccounts,
    /// Where `#balances.discrepancy` comes from.
    pub balance_discrepancies: BalanceDiscrepancies<'a>,
}

impl LedgerContext<'_> {
    /// The context of a ledger the loader produced, with the discrepancies
    /// its load computed ([`BalanceDiscrepancies::Known`]; empty, and so
    /// NULL, when the load did not validate).
    #[must_use]
    pub fn from_ledger(ledger: &rustledger_loader::Ledger) -> Self {
        Self {
            account_types: ledger.options.to_account_types(),
            booking_method: ledger.booking_method,
            summary_accounts: SummaryAccounts::from_options(&ledger.options),
            balance_discrepancies: BalanceDiscrepancies::Known(
                ledger.balance_discrepancies.clone(),
            ),
        }
    }
}

/// Pair plain `directives` with the `(span, file_id)` an embedder kept beside
/// each one, for [`Executor::for_ledger`] (#2825).
///
/// The WASM and FFI ledgers hold plain directives for everything else they
/// do and keep the spans in a side vector; this is the one place they are
/// put back together. When there is no kept span per directive (the vectors
/// differ in length, as for a ledger restored from a cache that carries
/// none), every directive is [`Spanned::synthesized`], so the source columns
/// read NULL rather than another directive's line.
#[must_use]
pub fn spanned_from_parts(
    directives: &[Directive],
    spans: &[(rustledger_core::Span, u16)],
) -> Vec<Spanned<Directive>> {
    if spans.len() != directives.len() {
        return directives
            .iter()
            .cloned()
            .map(Spanned::synthesized)
            .collect();
    }
    directives
        .iter()
        .zip(spans)
        .map(|(d, &(span, file_id))| Spanned {
            value: d.clone(),
            span,
            file_id,
        })
        .collect()
}

/// The source location of a span in `file_id`, as bean-query reports it.
///
/// A source file gives its path and the span's line. A placeholder id, which
/// the loader gives a directive a plugin created with a location of its own
/// (`<auto_accounts>`, line 0, 1, ...), gives that name and line, as
/// beancount's plugin metadata does (#2825). A synthesized id, or one the map
/// does not know (an entry an embedder handed in), has no location: its
/// source columns read NULL.
///
/// `file_names` is [`file_names_of`] for `source_map`: a source file's name
/// is shared by every location in it rather than built per lookup (#3548).
fn location_in(
    source_map: &SourceMap,
    file_names: &[Arc<str>],
    file_id: u16,
    span_start: usize,
) -> Option<SourceLocation> {
    if file_id == rustledger_core::SYNTHESIZED_FILE_ID {
        return None;
    }
    if let Some(file) = source_map.get(file_id as usize) {
        let (line, _) = file.line_col(span_start);
        return Some(SourceLocation {
            filename: Arc::clone(file_names.get(file_id as usize)?),
            lineno: line,
        });
    }
    let (name, line) = source_map.placeholder(file_id)?;
    Some(SourceLocation {
        filename: name.display().to_string().into(),
        lineno: line as usize,
    })
}

/// The displayed name of every file in `source_map`, indexed by file id:
/// the `filename` of a location in that file ([`location_in`]).
fn file_names_of(source_map: &SourceMap) -> Vec<Arc<str>> {
    source_map
        .files()
        .iter()
        .map(|file| file.display_path().display().to_string().into())
        .collect()
}

/// Key discrepancies by source where unambiguous and retain the former
/// value-based lookup for unspanned or colliding source locations.
fn discrepancy_map(
    discrepancies: impl IntoIterator<Item = rustledger_loader::BalanceDiscrepancy>,
) -> DiscrepancyMap {
    let mut result = DiscrepancyMap::default();
    for discrepancy in discrepancies {
        let amount = discrepancy.amount;
        result.by_value.insert(
            (
                discrepancy.date,
                discrepancy.account.to_string(),
                amount.currency.to_string(),
                discrepancy.asserted,
            ),
            amount.clone(),
        );
        if let Some(source) = discrepancy.source {
            match result.by_source.entry(source_key(source.0, source.1)) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(Some(amount));
                }
                std::collections::hash_map::Entry::Occupied(mut slot) => {
                    slot.insert(None);
                }
            }
        }
    }
    result
}

/// Query executor.
pub struct Executor<'a> {
    /// All directives to query over.
    directives: &'a [Directive],
    /// Spanned directives (optional, for source location support).
    spanned_directives: Option<&'a [Spanned<Directive>]>,
    /// Price database for `VALUE()` conversions, built from the directives
    /// the first time a query reads a price ([`Self::price_db`]). Most
    /// queries never do, so they skip collecting and sorting the Price
    /// directives.
    price_db: std::sync::OnceLock<crate::price::PriceDatabase>,
    /// Target currency for `VALUE()` conversions.
    target_currency: Option<String>,
    /// Config-aware account-type classifier (honors `name_*` renames).
    /// `POSSIGN` and `ACCOUNT_SORTKEY` must classify against this — hardcoded
    /// roots diverge from beanquery on renamed ledgers (L5). Defaults to
    /// the standard five; hosts with a loaded `Ledger` set it via
    /// [`Executor::set_account_types`].
    account_types: rustledger_core::AccountTypes,
    /// The ledger's effective booking method, the default `BALANCES` and
    /// `account_balance` realize with; see [`Executor::set_booking_method`].
    booking_method: rustledger_core::BookingMethod,
    /// The equity accounts `FROM ... OPEN ON` summarizes into; see
    /// [`Executor::set_summary_accounts`].
    summary_accounts: SummaryAccounts,
    /// Cache for compiled regex patterns (`RwLock` for thread-safe parallel execution).
    // `Arc<PyRegex>`, not `PyRegex`: the `~`/`!~` operators look the regex up per
    // row, and cloning a `Regex` gives the clone a fresh, empty lazy-DFA cache
    // pool — so every row rebuilt the DFA from scratch (`Lazy::init_cache` was
    // ~18% of a regex-filter query). Cloning the `Arc` shares the one regex (and
    // its cache), so the DFA is built once per query, not once per row.
    //
    // One map per [`RegexMode`]: the same pattern compiles differently for
    // `~` (case-insensitive search) and `findfirst` (case-sensitive match).
    // A pattern rledger refuses is cached as its error, so a bad pattern is
    // read once per query rather than once per row.
    regex_cache: [RwLock<FxHashMap<String, Result<Arc<PyRegex>, PyRegexError>>>; RegexMode::COUNT],
    /// `subst()`'s compiled patterns and their translated replacements, keyed
    /// by pattern and replacement (see [`Executor::python_sub`]).
    sub_cache: SubCache,
    /// Account info cache from Open/Close directives.
    account_info: FxHashMap<String, AccountInfo>,
    /// Metadata of each `commodity` directive, keyed by currency.
    /// Backs `COMMODITY_META` / `CURRENCY_META`, which beanquery answers from
    /// the commodity directive rather than from any posting (#2153).
    commodity_meta: FxHashMap<String, rustledger_core::Metadata>,
    /// Source locations for directives (indexed by directive index); `None`
    /// for a directive with no file in the source map (a synthesized pad
    /// transaction, an entry an embedder handed in), whose source columns
    /// then read NULL rather than an empty name and line 0 (#2825).
    ///
    /// Resolved from [`Self::spanned_directives`] and [`Self::source_map`] the
    /// first time a query reads one ([`Self::get_source_location`]): a line
    /// lookup per directive, which a query that reads no location paid for
    /// nothing. Never filled without a source map.
    source_locations: std::sync::OnceLock<Vec<Option<SourceLocation>>>,
    /// The displayed name of each source file, by file id, built on first use
    /// ([`Self::file_names`]); every [`SourceLocation`] in a file shares it.
    file_names: std::sync::OnceLock<Vec<Arc<str>>>,
    /// The source map, kept so per-posting source locations (the `lineno` /
    /// `filename` / `location` columns on posting rows) can be resolved from
    /// each posting's own span, not just the enclosing directive's.
    source_map: Option<&'a SourceMap>,
    /// In-memory tables created by CREATE TABLE.
    tables: CreatedTables,
    /// The difference the balance checker computed for each FAILING assertion,
    /// keyed by a unique source identity with a value-key fallback. Backs
    /// `#balances.discrepancy`.
    ///
    /// Supplied by the host rather than computed here: the value belongs to
    /// the checker, and re-deriving it in the query layer would be a second
    /// implementation of balance accumulation AND of the tolerance rule that
    /// decides whether an assertion failed at all. A host that did not
    /// validate supplies nothing, and the column reports NULL rather than a
    /// wrong number (#2180, #3433).
    balance_discrepancies: DiscrepancyMap,
    /// Computes [`Self::balance_discrepancies`] on demand, for a host that
    /// loaded without validation: called at most once, and only when a query
    /// reads `#balances.discrepancy`, so a query that does not pays nothing
    /// (#2823). See [`BalanceDiscrepancies::Lazy`].
    lazy_balance_discrepancies: Option<LazyDiscrepancies<'a>>,
    /// What [`Self::lazy_balance_discrepancies`] returned, keyed as
    /// [`Self::balance_discrepancies`] is.
    lazy_discrepancy_cache: std::sync::OnceLock<DiscrepancyMap>,
}

// Sub-modules for focused functionality
mod aggregation;
mod evaluation;
mod execution;
mod operators;
mod quoted_columns;
mod running_balance;
mod signatures;
mod sort;
mod system_tables;
mod window;

/// A BQL function name in upper case, as `str::to_uppercase` gives it,
/// without allocating for a name that fits [`UpperName::INLINE`] ASCII bytes:
/// every built-in does. A function call upper-cases its name on each row it
/// is evaluated for, and as a `String` that was an allocation and a free per
/// call, twice for a function taking the value path.
pub(super) enum UpperName {
    /// An ASCII name, upper-cased in place.
    Inline { buf: [u8; Self::INLINE], len: usize },
    /// Anything else, through `to_uppercase`.
    Heap(String),
}

impl UpperName {
    /// Longest name kept inline.
    const INLINE: usize = 32;

    pub(super) fn new(name: &str) -> Self {
        if name.len() <= Self::INLINE && name.is_ascii() {
            let mut buf = [0u8; Self::INLINE];
            buf[..name.len()].copy_from_slice(name.as_bytes());
            buf[..name.len()].make_ascii_uppercase();
            Self::Inline {
                buf,
                len: name.len(),
            }
        } else {
            Self::Heap(name.to_uppercase())
        }
    }

    pub(super) fn as_str(&self) -> &str {
        match self {
            // ASCII in, ASCII out: upper-casing keeps it valid UTF-8.
            Self::Inline { buf, len } => {
                std::str::from_utf8(&buf[..*len]).expect("an upper-cased ASCII name is UTF-8")
            }
            Self::Heap(name) => name,
        }
    }
}

/// Position count from which a row's retained `account_balance` is replaced
/// by [`Inventory::detached_snapshot`] (#2383). Below it there is nothing to
/// shed, and a detached copy of every one-position cash balance measured
/// about 260 bytes per row larger (+11% on the 20k multicurrency ledger).
/// Thresholds 2 to 4 measured alike: the multicurrency, simple and tagged
/// ledgers flat, `money` and `erc20` about 20% smaller, a FIFO ledger holding
/// hundreds of lots 2.35x smaller. 4 is the most conservative of them.
const DETACH_ACCOUNT_BALANCE_AT: usize = 4;

/// The columns `SELECT *` expands to over the postings.
///
/// They are bean-query's `PostingsTable.wildcard_columns`, for the default
/// FROM and `FROM #postings` alike (#2829). rledger's default list also had `account`, and `#postings`
/// gave every visible column, so a positional consumer of `SELECT *` saw a
/// different shape. Every other column is still selectable by name.
///
/// This must match the order of values pushed in `evaluate_row()`.
pub const WILDCARD_COLUMNS: &[&str] = &["date", "flag", "payee", "narration", "position"];

/// One column of a table: its name, its value type, and a one-line description.
///
/// The table is the default posting row source (a `SELECT` with no `FROM`
/// table, [`POSTING_COLUMNS`]) or a system table ([`system_table_columns`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct ColumnInfo {
    /// The column's name, as a query writes it.
    pub name: &'static str,
    /// The column's value type, as bean-query's `.describe` names it (`str`,
    /// `set`, `amount`, ...), except `id`, which is an `int` here where
    /// bean-query's is a `str` hash. Most columns can be NULL.
    pub type_name: &'static str,
    /// What the column holds.
    pub description: &'static str,
}

/// Every column of the default posting row source, in `.describe postings`
/// order.
///
/// This is not the `FROM postings` / `#postings` table: that one
/// (`POSTINGS_TABLE_COLUMNS`) has these columns minus `units`, `cost` and
/// `has_cost`, and orders its tail `accounts, entry` where this list's is
/// `entry, accounts`. `postings_column_lists_agree` pins the relationship.
///
/// The one list of them: query completion and the REPL's `.describe` read
/// it, and a test checks it against the row evaluator's arms in both
/// directions, so a column added to one cannot go missing from the other.
/// Completion offered a hand-written subset that lacked `accounts`,
/// `other_accounts`, `description`, `price`, `filename` and others (#2505).
pub const POSTING_COLUMNS: &[ColumnInfo] = &[
    ColumnInfo {
        name: "type",
        type_name: "str",
        description: "Directive type (always `transaction`)",
    },
    ColumnInfo {
        name: "id",
        type_name: "int",
        description: "Directive index",
    },
    ColumnInfo {
        name: "date",
        type_name: "date",
        description: "Transaction date",
    },
    ColumnInfo {
        name: "year",
        type_name: "int",
        description: "Transaction year",
    },
    ColumnInfo {
        name: "month",
        type_name: "int",
        description: "Transaction month",
    },
    ColumnInfo {
        name: "day",
        type_name: "int",
        description: "Transaction day",
    },
    ColumnInfo {
        name: "filename",
        type_name: "str",
        description: "Source file of the posting",
    },
    ColumnInfo {
        name: "lineno",
        type_name: "int",
        description: "Source line of the posting",
    },
    ColumnInfo {
        name: "location",
        type_name: "str",
        description: "Source location as filename:lineno:",
    },
    ColumnInfo {
        name: "flag",
        type_name: "str",
        description: "Transaction flag",
    },
    ColumnInfo {
        name: "payee",
        type_name: "str",
        description: "Transaction payee",
    },
    ColumnInfo {
        name: "narration",
        type_name: "str",
        description: "Transaction narration",
    },
    ColumnInfo {
        name: "description",
        type_name: "str",
        description: "Payee and narration joined by ` | `",
    },
    ColumnInfo {
        name: "tags",
        type_name: "set",
        description: "Transaction tags",
    },
    ColumnInfo {
        name: "links",
        type_name: "set",
        description: "Transaction links",
    },
    ColumnInfo {
        name: "posting_flag",
        type_name: "str",
        description: "Posting flag",
    },
    ColumnInfo {
        name: "account",
        type_name: "str",
        description: "Posting account",
    },
    ColumnInfo {
        name: "other_accounts",
        type_name: "set",
        description: "Accounts of the transaction's other postings",
    },
    ColumnInfo {
        name: "number",
        type_name: "decimal",
        description: "Number of the posting's units",
    },
    ColumnInfo {
        name: "currency",
        type_name: "str",
        description: "Currency of the posting's units",
    },
    ColumnInfo {
        name: "cost_number",
        type_name: "decimal",
        description: "Per-unit cost number",
    },
    ColumnInfo {
        name: "cost_currency",
        type_name: "str",
        description: "Cost currency",
    },
    ColumnInfo {
        name: "cost_date",
        type_name: "date",
        description: "Cost lot date",
    },
    ColumnInfo {
        name: "cost_label",
        type_name: "str",
        description: "Cost lot label",
    },
    ColumnInfo {
        name: "position",
        type_name: "position",
        description: "Posting units and cost",
    },
    ColumnInfo {
        name: "units",
        type_name: "amount",
        description: "Posting units",
    },
    ColumnInfo {
        name: "cost",
        type_name: "amount",
        description: "Total cost of the posting",
    },
    ColumnInfo {
        name: "has_cost",
        type_name: "bool",
        description: "Whether the posting has a cost",
    },
    ColumnInfo {
        name: "price",
        type_name: "amount",
        description: "Posting price annotation",
    },
    ColumnInfo {
        name: "weight",
        type_name: "amount",
        description: "Balancing weight",
    },
    ColumnInfo {
        name: "balance",
        type_name: "inventory",
        description: "Running balance across WHERE-filtered postings",
    },
    ColumnInfo {
        name: "account_balance",
        type_name: "inventory",
        description: "Per-account running balance",
    },
    ColumnInfo {
        name: "meta",
        type_name: "dict",
        description: "Posting metadata",
    },
    ColumnInfo {
        name: "entry",
        type_name: "transaction",
        description: "Parent transaction",
    },
    ColumnInfo {
        name: "accounts",
        type_name: "set[str]",
        description: "Accounts of all the transaction's postings",
    },
];

/// Result of [`Executor::scan_postings`]: the per-posting contexts plus the
/// final per-account running balances. `account_balances` is only meaningful
/// when the scan was asked for it (`needs_account_balance`); it honors the same
/// `FROM` window (`open_on`/`close_on`) as the rest of the scan, so consumers
/// like `BALANCES` get the windowed per-account totals for free.
/// One account's rows under a filter, in a `BALANCES` scan (#2414, #2630):
/// whether any of its postings was selected, whether any was not, the plain
/// sum of the selected ones and, for an AVERAGE account, the selected
/// postings themselves, each transaction's as one transaction, to realize
/// as `SUM(position)` does.
#[derive(Default)]
struct RowSelection {
    selected: bool,
    rejected: bool,
    sum: Inventory,
    average_subsets: Vec<rustledger_core::Transaction>,
    /// The scan's index of the transaction the last subset came from.
    last_txn: Option<usize>,
}

/// How bean-query applies a BQL regular expression, which decides how
/// [`Executor::python_regex`] compiles it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RegexMode {
    /// `re.search(pattern, s, re.IGNORECASE)`: `~`, `!~`, `has_account()` and
    /// `JOURNAL`'s account pattern.
    SearchIgnoreCase,
    /// `re.search(pattern, s)`: `grep()` and `grepn()`.
    Search,
    /// `re.match(pattern, s)`, anchored at the start: `findfirst()`.
    Match,
}

impl RegexMode {
    const COUNT: usize = 3;
}

/// A compiled `subst()` pattern with its replacement in `regex` syntax, or
/// why it cannot be used.
type SubEntry = Result<Arc<(PyRegex, String)>, String>;
/// [`SubEntry`]s by pattern, then replacement.
type SubCache = RwLock<FxHashMap<String, FxHashMap<String, SubEntry>>>;

/// A pattern rledger cannot use, as a query error naming it.
pub(super) fn regex_error(pattern: &str, error: &PyRegexError) -> QueryError {
    QueryError::Type(format!("invalid regex '{pattern}': {error}"))
}

/// A match on text a pattern's word boundary cannot be answered exactly on
/// (#2656), as a query error naming the pattern.
pub(super) fn word_boundary_error(pattern: &str, error: &WordBoundaryError) -> QueryError {
    QueryError::Evaluation(format!("regex '{pattern}': {error}"))
}

pub(crate) struct PostingScan<'a> {
    pub(crate) postings: Vec<PostingContext<'a>>,
    pub(crate) account_balances: FxHashMap<rustledger_core::Account, Inventory>,
}

impl<'a> Executor<'a> {
    /// Create a new executor with the given directives.
    ///
    /// Two settings default to what a ledger with no options would have, and
    /// a host with a loaded `rustledger_loader::Ledger` should pass its own:
    /// [`Self::set_account_types`] (`name_*` renames) and
    /// [`Self::set_booking_method`] (`Ledger::booking_method`, STRICT when
    /// unset). Without the second, `BALANCES` and `account_balance` refuse a
    /// ledger booked under a global NONE or AVERAGE method (#2386).
    pub fn new(directives: &'a [Directive]) -> Self {
        // Build account info cache from Open/Close directives
        let mut account_info: FxHashMap<String, AccountInfo> = FxHashMap::default();
        let mut commodity_meta: FxHashMap<String, rustledger_core::Metadata> = FxHashMap::default();
        for directive in directives {
            match directive {
                Directive::Open(open) => {
                    let account = open.account.to_string();
                    let info = account_info.entry(account).or_default();
                    info.open_date = Some(open.date);
                    info.open_meta.clone_from(&open.meta);
                    info.booking = open.booking.as_deref().map(String::from);
                }
                Directive::Close(close) => {
                    let account = close.account.to_string();
                    let info = account_info.entry(account).or_default();
                    info.close_date = Some(close.date);
                }
                Directive::Commodity(commodity) => {
                    // Last declaration wins, matching bean-query: a ledger
                    // that declares `commodity USD` twice resolves to the
                    // later directive's metadata. `or_insert_with` here kept
                    // the FIRST and disagreed.
                    commodity_meta.insert(
                        commodity.currency.to_string(),
                        commodity.meta.clone().into_inner(),
                    );
                }
                _ => {}
            }
        }

        Self {
            directives,
            spanned_directives: None,
            price_db: std::sync::OnceLock::new(),
            target_currency: None,
            account_types: rustledger_core::AccountTypes::default(),
            booking_method: rustledger_core::BookingMethod::Strict,
            summary_accounts: SummaryAccounts::default(),
            regex_cache: Default::default(),
            sub_cache: RwLock::default(),
            account_info,
            commodity_meta,
            source_locations: std::sync::OnceLock::new(),
            file_names: std::sync::OnceLock::new(),
            source_map: None,
            tables: CreatedTables::default(),
            balance_discrepancies: DiscrepancyMap::default(),
            lazy_balance_discrepancies: None,
            lazy_discrepancy_cache: std::sync::OnceLock::new(),
        }
    }

    /// The tables `CREATE TABLE` has made in this executor (#2579).
    #[must_use]
    pub const fn created_tables(&self) -> &CreatedTables {
        &self.tables
    }

    /// Take the tables `CREATE TABLE` made, leaving none, to hand them to
    /// the next executor over the same ledger with
    /// [`Self::set_created_tables`]. A session that builds an executor per
    /// query keeps them this way (#2579).
    pub fn take_created_tables(&mut self) -> CreatedTables {
        std::mem::take(&mut self.tables)
    }

    /// Give this executor the tables an earlier one made (see
    /// [`Self::take_created_tables`]), replacing any it has.
    pub fn set_created_tables(&mut self, tables: CreatedTables) {
        self.tables = tables;
    }

    /// Set the config-aware account types (from the loaded ledger's
    /// `name_*` options) so `POSSIGN` / `ACCOUNT_SORTKEY` classify renamed
    /// roots the way beanquery does.
    pub fn set_account_types(&mut self, account_types: rustledger_core::AccountTypes) {
        self.account_types = account_types;
    }

    /// Set the ledger's effective booking method (the loader's
    /// `Ledger::booking_method`), the default for accounts that declare none.
    ///
    /// `BALANCES` and `account_balance` realize the booked ledger through a
    /// booking engine, which needs the same default booking used. Unset, it
    /// is STRICT, the loader's own default, and a ledger booked under
    /// `option "booking_method" "NONE"` fails: a sale at a cost no lot has was
    /// booked as an augmentation, and a STRICT replay reads it as a reduction
    /// (#2386).
    pub const fn set_booking_method(&mut self, booking_method: rustledger_core::BookingMethod) {
        self.booking_method = booking_method;
    }

    /// Set the equity accounts `FROM ... OPEN ON` summarizes into, from the
    /// ledger's `account_previous_*` options (see [`SummaryAccounts`]).
    /// Defaults to beancount's names.
    pub fn set_summary_accounts(&mut self, summary_accounts: SummaryAccounts) {
        self.summary_accounts = summary_accounts;
    }

    /// Supply the balance checker's computed differences, one per FAILING
    /// assertion. A unique source identity is preferred; unspanned or
    /// colliding locations use the former value-based key.
    ///
    /// Backs `#balances.discrepancy`. Pass only failures: a passing assertion
    /// has no discrepancy, and beancount likewise leaves `diff_amount` unset
    /// there rather than reporting zero. Without this the column is still
    /// present and reports NULL, so a host that skips validation gets a
    /// schema matching bean-query's rather than a missing column (#2180).
    pub fn set_balance_discrepancies(
        &mut self,
        discrepancies: impl IntoIterator<Item = rustledger_loader::BalanceDiscrepancy>,
    ) {
        self.balance_discrepancies = discrepancy_map(discrepancies);
    }

    /// Create a new executor with source location support.
    ///
    /// This constructor accepts spanned directives and a source map, enabling
    /// the `filename`, `lineno`, and `location` columns in queries.
    pub fn new_with_sources(
        spanned_directives: &'a [Spanned<Directive>],
        source_map: &'a SourceMap,
    ) -> Self {
        // Build account info cache from Open/Close directives
        let mut account_info: FxHashMap<String, AccountInfo> = FxHashMap::default();
        let mut commodity_meta: FxHashMap<String, rustledger_core::Metadata> = FxHashMap::default();
        for spanned in spanned_directives {
            match &spanned.value {
                Directive::Open(open) => {
                    let account = open.account.to_string();
                    let info = account_info.entry(account).or_default();
                    info.open_date = Some(open.date);
                    info.open_meta.clone_from(&open.meta);
                    info.booking = open.booking.as_deref().map(String::from);
                }
                Directive::Close(close) => {
                    let account = close.account.to_string();
                    let info = account_info.entry(account).or_default();
                    info.close_date = Some(close.date);
                }
                Directive::Commodity(commodity) => {
                    // Last declaration wins, matching bean-query: a ledger
                    // that declares `commodity USD` twice resolves to the
                    // later directive's metadata. `or_insert_with` here kept
                    // the FIRST and disagreed.
                    commodity_meta.insert(
                        commodity.currency.to_string(),
                        commodity.meta.clone().into_inner(),
                    );
                }
                _ => {}
            }
        }

        Self {
            directives: &[], // Empty - we use spanned_directives instead
            spanned_directives: Some(spanned_directives),
            price_db: std::sync::OnceLock::new(),
            target_currency: None,
            account_types: rustledger_core::AccountTypes::default(),
            booking_method: rustledger_core::BookingMethod::Strict,
            summary_accounts: SummaryAccounts::default(),
            regex_cache: Default::default(),
            sub_cache: RwLock::default(),
            account_info,
            commodity_meta,
            source_locations: std::sync::OnceLock::new(),
            file_names: std::sync::OnceLock::new(),
            source_map: Some(source_map),
            tables: CreatedTables::default(),
            balance_discrepancies: DiscrepancyMap::default(),
            lazy_balance_discrepancies: None,
            lazy_discrepancy_cache: std::sync::OnceLock::new(),
        }
    }

    /// The executor a user's query runs on, configured from the loaded ledger.
    ///
    /// The one constructor every host that runs user queries goes through:
    /// the CLI, every WASM query entry point and every FFI query entry point
    /// (#2823, #2825). It resolves the `filename` / `lineno` / `location`
    /// columns and the metadata accessors from `source_map` (#2825), and
    /// takes the account types, booking method, summary accounts and
    /// `#balances.discrepancy` source from `context`. A host that set the
    /// executor up by hand drifted from the others: the WASM and FFI paths
    /// passed no source map and no discrepancies, so those columns read NULL
    /// there while the CLI filled them.
    ///
    /// `directives` are the pad-expanded, spanned directives
    /// (`merge_with_padding_spanned`). A host with no source for some or all
    /// of them (entries handed in by an embedder) passes them
    /// [`Spanned::synthesized`] and an empty [`SourceMap`]; their source
    /// columns read NULL.
    #[must_use]
    pub fn for_ledger(
        directives: &'a [Spanned<Directive>],
        source_map: &'a SourceMap,
        context: LedgerContext<'a>,
    ) -> Self {
        let mut executor = Self::new_with_sources(directives, source_map);
        executor.set_account_types(context.account_types);
        executor.set_booking_method(context.booking_method);
        executor.set_summary_accounts(context.summary_accounts);
        match context.balance_discrepancies {
            BalanceDiscrepancies::Unavailable => {}
            BalanceDiscrepancies::Known(list) => {
                executor.balance_discrepancies = discrepancy_map(list);
            }
            BalanceDiscrepancies::Lazy(compute) => {
                executor.lazy_balance_discrepancies = Some(compute);
            }
        }
        executor
    }

    /// The `#balances.discrepancy` values for a query; `reads` says whether
    /// the query observes the column at all. A deferred source runs only
    /// when it does, and at most once per executor.
    fn balance_discrepancies_for(&self, reads: bool) -> &DiscrepancyMap {
        match &self.lazy_balance_discrepancies {
            Some(compute) if reads => self
                .lazy_discrepancy_cache
                .get_or_init(|| discrepancy_map(compute())),
            _ => &self.balance_discrepancies,
        }
    }

    /// Get the source location for a directive by index.
    fn get_source_location(&self, directive_index: usize) -> Option<&SourceLocation> {
        let (Some(spanned), Some(source_map)) = (self.spanned_directives, self.source_map) else {
            return None;
        };
        self.source_locations
            .get_or_init(|| {
                let file_names = self.file_names(source_map);
                spanned
                    .iter()
                    .map(|spanned| {
                        location_in(
                            source_map,
                            file_names,
                            spanned.file_id,
                            spanned.span.start(),
                        )
                    })
                    .collect()
            })
            .get(directive_index)
            .and_then(Option::as_ref)
    }

    /// The price database, built on first use (see the field).
    pub(super) fn price_db(&self) -> &crate::price::PriceDatabase {
        self.price_db.get_or_init(|| {
            // Price directives only, as beancount's price map: a
            // posting's `@` price counts only once the `implicit_prices`
            // plugin has turned it into a Price directive (#3393).
            match self.spanned_directives {
                Some(spanned) => crate::price::PriceDatabase::from_prices(
                    spanned.iter().map(|spanned| &spanned.value),
                ),
                None => crate::price::PriceDatabase::from_directives(self.directives),
            }
        })
    }

    /// Resolve a (file + line) source location from a span's start offset; see
    /// [`location_in`]. `None` when no source map is available.
    pub(super) fn span_source_location(
        &self,
        file_id: u16,
        span_start: usize,
    ) -> Option<SourceLocation> {
        let source_map = self.source_map?;
        location_in(source_map, self.file_names(source_map), file_id, span_start)
    }

    /// [`file_names_of`] the source map, built once per executor.
    fn file_names(&self, source_map: &SourceMap) -> &[Arc<str>] {
        self.file_names.get_or_init(|| file_names_of(source_map))
    }

    /// Resolve a posting's OWN source location from its span, rather than the
    /// enclosing transaction's. Matches beanquery, which reports each posting's
    /// own line; callers fall back to the directive location when this is
    /// `None` (synthesized posting / no source map).
    fn posting_source_location(&self, ctx: &PostingContext) -> Option<SourceLocation> {
        let posting = ctx.transaction.postings.get(ctx.posting_index)?;
        self.span_source_location(posting.file_id, posting.span.start())
    }

    /// Resolve the source location for a posting row's `filename`/`lineno`/
    /// `location` columns: prefer the posting's own location, falling back to
    /// the enclosing directive's (for synthesized postings or when no source
    /// map is present).
    ///
    /// Deliberate difference from bean-query (#3495): for a posting a plugin
    /// created (`currency_accounts`' neutralizing legs, say), bean-query reads
    /// the metadata the plugin left on the posting, usually none, so its
    /// `lineno`, `filename`, `location`, `meta('lineno')` and even
    /// `any_meta('lineno')` are NULL. rledger gives such a posting the
    /// transaction's location (#1510), which says where the row came from.
    /// Registered in `KNOWN_RUST_DIVERGENCES` in `scripts/compat-bql-test.py`
    /// (#3489) and listed as Q-26 in `docs/reference/compatibility.md`; pinned
    /// by `crates/rustledger-query/tests/plugin_posting_location.rs`. The
    /// `#postings` table calls this too, so both sources answer alike; the
    /// test covers both.
    pub(super) fn resolved_source_location(&self, ctx: &PostingContext) -> Option<SourceLocation> {
        self.posting_source_location(ctx).or_else(|| {
            ctx.directive_index
                .and_then(|idx| self.get_source_location(idx).cloned())
        })
    }

    /// The directives to iterate over, regardless of which constructor built
    /// the `Executor`.
    ///
    /// The source-location-aware constructor ([`Self::new_with_sources`], used
    /// by the CLI and LSP) stores directives in `spanned_directives` and leaves
    /// `directives` **empty**. Any command that walks directives MUST go through
    /// here — iterating `self.directives` directly silently yields an empty
    /// result under that constructor. That exact omission regressed `JOURNAL`
    /// (issue: BQL compat 93%→77%), after `SELECT`, `PRINT`, and `BALANCES` each
    /// had to be fixed the same way. Routing every generic walk through one
    /// accessor keeps the next command from re-introducing the bug.
    pub(super) fn resolved_directives(&self) -> impl Iterator<Item = &'a Directive> {
        // The two sources are mutually exclusive (see the constructors):
        // `new_with_sources` leaves `directives` empty and fills
        // `spanned_directives`; `new` leaves `spanned_directives` None. Chaining
        // them therefore yields exactly the populated source — with no
        // allocation, unlike collecting into a `Vec`.
        self.spanned_directives
            .unwrap_or(&[])
            .iter()
            .map(|s| &s.value)
            .chain(self.directives.iter())
    }

    /// The directive at `index` of [`Self::resolved_directives`].
    fn resolved_directive(&self, index: usize) -> Option<&'a Directive> {
        let spanned = self.spanned_directives.unwrap_or(&[]);
        match spanned.get(index) {
            Some(spanned) => Some(&spanned.value),
            None => self.directives.get(index - spanned.len()),
        }
    }

    /// The posting a [`types::PostingSource`] names.
    pub(super) fn source_posting<'s>(
        &'s self,
        source: &'s types::PostingSource,
    ) -> Option<&'s rustledger_core::Posting> {
        match source {
            types::PostingSource::Ledger { directive, posting } => {
                match self.resolved_directive(*directive)? {
                    Directive::Transaction(txn) => txn.postings.get(*posting).map(|p| &**p),
                    _ => None,
                }
            }
            types::PostingSource::Shared {
                transaction,
                posting,
            } => transaction.postings.get(*posting).map(|p| &**p),
            types::PostingSource::Detached(posting) => Some(posting),
        }
    }

    /// The posting `row` was read from, when its column named `column` holds
    /// that posting's `position` (see `RowOrigin`), else `None`, and the
    /// value path answers.
    ///
    /// The column resolves as the value path resolves it
    /// (`evaluate_subquery_expr`), so the posting answers only for the cell
    /// the value path would read. An already lower-case name, which the
    /// table's keys all are, is looked up without allocating.
    pub(super) fn row_posting<'s>(
        &'s self,
        row: types::TableRow<'s>,
        column_map: &FxHashMap<String, usize>,
        column: &str,
    ) -> Option<&'s rustledger_core::Posting> {
        let origin = row.origin?;
        let index = column_map
            .get(column)
            .or_else(|| column_map.get(&column.to_lowercase()))?;
        if !origin.holds_position(*index) {
            return None;
        }
        self.source_posting(&origin.posting)
    }

    /// `source` as a table that outlives this executor keeps it (see
    /// `CreatedTables`): a ledger posting becomes a
    /// [`types::PostingSource::Detached`] copy, not an index into this executor's
    /// ledger. The copy drops the posting's metadata and comments, which
    /// [`posting_function`] and `posting_lot_total` never read, so a stored
    /// table holds about what the values it answers would.
    pub(super) fn detach_source(
        &self,
        source: types::PostingSource,
    ) -> Option<types::PostingSource> {
        match source {
            types::PostingSource::Ledger { .. } => {
                let mut posting = self.source_posting(&source)?.clone();
                posting.meta = Default::default();
                posting.comments = Default::default();
                Some(types::PostingSource::Detached(Arc::new(posting)))
            }
            kept @ (types::PostingSource::Shared { .. } | types::PostingSource::Detached(_)) => {
                Some(kept)
            }
        }
    }

    /// `pattern`, a Python regular expression, compiled as bean-query's
    /// `mode` reads it, from the cache (#2656). bean-query matches with
    /// Python's `re`, so the pattern is read with Python's grammar
    /// ([`py_regex`]): it means what it means there, or is refused, naming
    /// the construct rledger cannot express (lookaround, backreferences,
    /// `\b`, ...).
    ///
    /// # Errors
    ///
    /// A pattern Python's `re` rejects, or one rledger cannot express.
    pub(super) fn python_regex(
        &self,
        pattern: &str,
        mode: RegexMode,
    ) -> Result<Arc<PyRegex>, QueryError> {
        let cache = &self.regex_cache[mode as usize];
        // parking_lot's RwLock does not poison, so the read guard is
        // returned directly.
        let cached = cache.read().get(pattern).cloned();
        let compiled = cached.unwrap_or_else(|| {
            let compiled = match mode {
                RegexMode::SearchIgnoreCase => py_regex::compile_search_ignore_case(pattern),
                RegexMode::Search => py_regex::compile_search(pattern),
                RegexMode::Match => py_regex::compile_match(pattern),
            }
            .map(Arc::new);
            cache
                .write()
                .entry(pattern.to_string())
                .or_insert(compiled)
                .clone()
        });
        compiled.map_err(|e| regex_error(pattern, &e))
    }

    /// `subst(pattern, replacement, s)`'s compiled pattern and replacement, as
    /// Python's `re.sub` reads them (#2656), from the cache.
    ///
    /// # Errors
    ///
    /// A pattern or replacement Python's `re` rejects, or one rledger cannot
    /// express, which includes a pattern that can match the empty string
    /// (`re.sub` replaces empty matches differently, see
    /// [`py_regex::compile_sub`]).
    fn python_sub(
        &self,
        pattern: &str,
        replacement: &str,
    ) -> Result<Arc<(PyRegex, String)>, QueryError> {
        if let Some(cached) = self
            .sub_cache
            .read()
            .get(pattern)
            .and_then(|by_replacement| by_replacement.get(replacement))
        {
            return cached.clone().map_err(QueryError::Type);
        }
        let compiled: SubEntry = py_regex::compile_sub(pattern)
            .map_err(|e| format!("invalid regex '{pattern}': {e}"))
            .and_then(|sub| {
                let template = py_regex::translate_replacement(replacement, &sub).map_err(|e| {
                    let why = match e {
                        PyRegexError::Invalid(why) => {
                            format!("it is not a valid replacement: {why}")
                        }
                        other @ PyRegexError::Unsupported(_) => other.to_string(),
                    };
                    format!("invalid replacement '{replacement}': {why}")
                })?;
                Ok(Arc::new((sub.regex, template)))
            });
        self.sub_cache
            .write()
            .entry(pattern.to_string())
            .or_default()
            .insert(replacement.to_string(), compiled.clone());
        compiled.map_err(QueryError::Type)
    }

    /// Does any posting on this entry have an account matching `pattern`?
    ///
    /// ONE implementation for both spellings of `HAS_ACCOUNT`: the FROM
    /// predicate in `evaluate_from_filter` and the projection arm in
    /// `evaluate_function`. They answer the same question about the same
    /// entry, so a second copy is a divergence waiting to happen -- the
    /// two already differed in their error text before this was extracted.
    fn entry_has_account(
        &self,
        txn: &rustledger_core::Transaction,
        pattern: &str,
    ) -> Result<bool, QueryError> {
        // beanquery: `('(?i)' + regex) ?~ any(accounts)`, a case-insensitive
        // `re.search` (`compiler.py`, `has_account`).
        let regex = self.python_regex(pattern, RegexMode::SearchIgnoreCase)?;
        regex
            .is_match_any(txn.postings.iter().map(|p| p.account.as_str()))
            .map_err(|e| word_boundary_error(pattern, &e))
    }

    /// Set the target currency for `VALUE()` conversions.
    pub fn set_target_currency(&mut self, currency: impl Into<String>) {
        self.target_currency = Some(currency.into());
    }

    /// Execute a query and return the results.
    ///
    /// # Errors
    ///
    /// Returns [`QueryError`] in the following cases:
    ///
    /// - [`QueryError::UnknownColumn`] - A referenced column name doesn't exist
    /// - [`QueryError::UnknownFunction`] - A function call matches no signature: an
    ///   unknown name, or arguments of a number or types the function does not take
    /// - [`QueryError::InvalidArguments`] - Function called with arguments it cannot use
    /// - [`QueryError::Type`] - Type mismatch in expression (e.g., comparing string to number)
    /// - [`QueryError::Aggregation`] - Error in aggregate function (SUM, COUNT, etc.)
    /// - [`QueryError::Evaluation`] - General expression evaluation error
    pub fn execute(&mut self, query: &Query) -> Result<QueryResult, QueryError> {
        match query {
            Query::Select(select) => {
                let mut result = self.execute_select(select)?;
                if let Some(types) = evaluation::target_types(select)
                    && types.len() == result.columns.len()
                {
                    result.column_types = types;
                }
                Ok(result)
            }
            Query::Journal(journal) => self.execute_journal(journal),
            Query::Balances(balances) => self.execute_balances(balances),
            Query::Print(print) => self.execute_print(print),
            Query::CreateTable(create) => self.execute_create_table(create),
            Query::Insert(insert) => self.execute_insert(insert),
        }
    }

    /// Compute per-account inventories for a `BALANCES` query.
    ///
    /// Returns a fresh map rather than mutating shared state on `self` so that
    /// sequential queries on the same `Executor` produce independent results.
    /// See issue #958 for the bug that motivated this signature: a previous
    /// implementation accumulated into `self.balances` without clearing,
    /// causing a second `BALANCES` call to double-count and a `BALANCES FROM
    /// year=2024` followed by `BALANCES FROM year=2025` to return a confused
    /// union of both filters.
    fn build_balances_with_filter(
        &self,
        from: Option<&FromClause>,
    ) -> Result<FxHashMap<rustledger_core::Account, Inventory>, QueryError> {
        // Delegate to the shared posting scan so BALANCES uses the SAME cost
        // resolution AND the SAME `FROM` window (`open_on` / `close_on`) as the
        // default SELECT path. `scan_postings`' per-account `account_balances`
        // (requested via `needs_account_balance = true`) is exactly the windowed
        // per-account total BALANCES wants. Previously this re-iterated postings
        // and applied only `from.filter`, silently ignoring `OPEN ON`/`CLOSE ON`.
        //
        // `needs_balance = false` (no cumulative needed); `where_clause = None`
        // — `BALANCES` has folded its `WHERE` into the `FROM` filter
        // (`fold_balances_where`, #2630).
        Ok(self
            .scan_postings(
                from,
                None,
                ScanNeeds {
                    balance: false,
                    account_balance: true,
                    where_reads_balance: false,
                    where_reads_account_balance: false,
                    output_reads_account_balance: true,
                    txn_accounts: false,
                },
                false,
            )?
            .account_balances)
    }

    /// Collect postings matching the FROM and WHERE clauses.
    fn collect_postings(&self, query: &SelectQuery) -> Result<Vec<PostingContext<'a>>, QueryError> {
        let from = query.from.as_ref();
        let where_clause = query.where_clause.as_ref();

        // Both `balance` (cumulative, WHERE-filtered) and `account_balance`
        // (per-account, raw) are running-state columns. Each PostingContext
        // built below carries snapshots — and `cumulative_balance` grows
        // monotonically across the iteration, so cloning it per posting on
        // a 100k-posting ledger was the runaway-allocation regression in
        // issue #1080.
        //
        // Gate the clones on whether the query actually references the
        // columns anywhere (SELECT / WHERE / ORDER BY / HAVING / GROUP BY /
        // FROM filter). Queries that don't touch them (the common case —
        // `SELECT account WHERE account ~ "^Assets"` references neither)
        // skip the entire state-tracking + clone path. Pre-fix, the only
        // gate was `where_clause.is_some()` for the pre-WHERE snapshot,
        // which fired even when the WHERE didn't read balance.
        let needs_balance = query_references_column(query, "balance");
        let needs_account_balance = query_references_column(query, "account_balance");

        // Tighter gate for the *pre-WHERE* `balance` clone — only
        // required when the WHERE clause itself reads `balance`. For
        // queries like `SELECT balance FROM #postings` (`balance` in
        // SELECT, no WHERE-time read), the pre-snapshot is never
        // observed; we skip the extra clone and let the post-WHERE
        // refresh fill `ctx.balance`. Caught by Copilot review on
        // PR #1085. `account_balance` now gets the same treatment, for the
        // same reason but with a different mechanism: it is not REFRESHED
        // post-WHERE (the eager update above already made it the running
        // total), so instead of a late refresh it is simply filled late —
        // after the filter, for rows that survive. See #2086.
        let where_reads_balance =
            where_clause.is_some_and(|w| expr_references_column(w, "balance"));
        // Same distinction for `account_balance`: referenced ANYWHERE decides
        // whether the column is materialized at all, referenced by the WHERE
        // decides whether it has to exist before the filter runs.
        let where_reads_account_balance =
            where_clause.is_some_and(|w| expr_references_column(w, "account_balance"));
        // And whether anything AFTER the filter reads it. A snapshot the WHERE
        // needed but nothing else does must be released once the filter is
        // done, or it keeps the engine's `Arc` shared and forces that account
        // to copy on its next mutation — the copy this exists to avoid.
        let output_reads_account_balance = output_references_column(query, "account_balance");

        Ok(self
            .scan_postings(
                from,
                where_clause,
                ScanNeeds {
                    balance: needs_balance,
                    account_balance: needs_account_balance,
                    where_reads_balance,
                    where_reads_account_balance,
                    output_reads_account_balance,
                    txn_accounts: query_references_column(query, "accounts")
                        || query_references_column(query, "other_accounts"),
                },
                true,
            )?
            .postings)
    }

    /// The single posting-source scan, shared by the default `SELECT` path
    /// ([`Self::collect_postings`]) and the `#postings` table
    /// ([`Self::build_postings_table`]).
    ///
    /// The transactions a `FROM` clause's date window admits, in order: the
    /// one definition of `OPEN ON` / `CLOSE ON` that every posting source
    /// iterates, so `SELECT`, `BALANCES` and `JOURNAL` cannot disagree on it.
    /// The `FROM` filter expression is the caller's to apply.
    ///
    /// - `OPEN ON`: beanquery replaces every transaction before the date with
    ///   opening-balance summaries dated the day before (beancount's
    ///   `summarize.open`), so the period starts from what the ledger held
    ///   (#2401). The summaries come first, then the transactions on or after
    ///   the date.
    /// - `CLOSE ON` is exclusive, as in bean-query: the books close AT the
    ///   date, so the range is `[open, close)`. Any `CLOSE`, dated or bare,
    ///   then appends beancount's conversions entry (#2406).
    /// - `CLEAR` appends beancount's income-statement transfers, last.
    ///
    /// # Errors
    ///
    /// A `CLOSE ON` before the `OPEN ON`, which beanquery refuses ("CLOSE date
    /// must follow OPEN date") and would otherwise yield an empty result, and
    /// anything [`Self::open_summaries`] refuses.
    pub(super) fn window_transactions<I>(
        &self,
        from: Option<&FromClause>,
        directives: I,
    ) -> Result<Box<dyn Iterator<Item = (Option<usize>, TransactionRef<'a>)> + 'a>, QueryError>
    where
        I: IntoIterator<Item = (usize, &'a Directive)>,
        I::IntoIter: 'a,
    {
        Ok(Box::new(self.window_entries(from, directives)?.filter_map(
            |(index, entry)| entry.transaction().map(|txn| (index, txn)),
        )))
    }

    /// The entries a `FROM` clause's `OPEN ON` / `CLOSE` / `CLEAR` leave, in
    /// order: beanquery's `prepare`, which is beancount's `summarize.open_opt`,
    /// `close_opt` and `clear_opt`. [`Self::window_transactions`] is its
    /// transactions; `PRINT` prints all of it (#2411).
    ///
    /// - `OPEN ON`: the entries before the date are replaced by the `open`
    ///   directives still active at it, the last `price` of each currency
    ///   pair before it, and the opening-balance summaries, in beancount's
    ///   entry order (`summarize.summarize`). Every entry on or after the
    ///   date follows, except a `balance` on an income or expense account
    ///   the summary cleared: beancount's `transfer_balances` drops those,
    ///   since they would no longer hold.
    /// - `CLOSE ON` truncates at the date, then `CLOSE` appends the
    ///   conversions entry; `CLEAR` appends the transfers, last.
    ///
    /// # Errors
    ///
    /// As [`Self::window_transactions`].
    fn window_entries<I>(
        &self,
        from: Option<&FromClause>,
        directives: I,
    ) -> Result<Box<dyn Iterator<Item = (Option<usize>, EntryRef<'a>)> + 'a>, QueryError>
    where
        I: IntoIterator<Item = (usize, &'a Directive)>,
        I::IntoIter: 'a,
    {
        let open_on = from.and_then(|f| f.open_on);
        let close_on = from.and_then(|f| f.close_on);
        let close = from.is_some_and(|f| f.close || f.close_on.is_some());
        let clear = from.is_some_and(|f| f.clear);
        if let (Some(open), Some(close)) = (open_on, close_on)
            && open > close
        {
            return Err(QueryError::Evaluation(
                "CLOSE date must follow OPEN date".to_string(),
            ));
        }
        let in_window = move |date: NaiveDate| {
            open_on.is_none_or(|open| date >= open) && close_on.is_none_or(|close| date < close)
        };
        let (head, cleared) = match open_on {
            Some(open) => self.open_head(open)?,
            None => (Vec::new(), rustc_hash::FxHashSet::default()),
        };
        let entries = move |(index, directive): (usize, &'a Directive)| {
            let kept = in_window(directive.date())
                && !matches!(directive, Directive::Balance(b) if cleared.contains(b.account.as_str()));
            kept.then_some((Some(index), EntryRef::Ledger(directive)))
        };
        if !close && !clear {
            return Ok(Box::new(
                head.into_iter()
                    .chain(directives.into_iter().filter_map(entries)),
            ));
        }

        // CLOSE and CLEAR append entries computed from the whole window, so it
        // is materialized; every other query stays lazy.
        let mut stream: Vec<(Option<usize>, EntryRef<'a>)> = head;
        // beancount dates a bare CLOSE's conversions entry, and CLEAR's
        // transfers, at `entries[-1].date`: the last entry of ANY type left
        // after OPEN and CLOSE, which can be a price or a balance dated after
        // the last transaction.
        //
        // Only the window's own directives can be that entry whenever it
        // matters. A conversions entry or a transfer exists only for a balance
        // the window's transactions produced: `OPEN ON`'s summaries sum to
        // zero at cost and hold no income-statement account. So when one is
        // booked there is a transaction in the window, dated on or after the
        // open date, and the entries beancount keeps from before it (the
        // summaries, active Opens, last Prices) are all earlier.
        let mut last_date: Option<NaiveDate> = None;
        for (index, directive) in directives {
            let date = directive.date();
            if in_window(date) {
                last_date = last_date.max(Some(date));
            }
            if let Some(entry) = entries((index, directive)) {
                stream.push(entry);
            }
        }
        if close {
            let date = match close_on {
                Some(close) => Some(
                    close
                        .yesterday()
                        .map_err(|e| QueryError::Evaluation(format!("CLOSE ON {close}: {e}")))?,
                ),
                None => last_date,
            };
            if let Some(date) = date
                && let Some(conversions) = self.close_conversions(&stream, date)?
            {
                last_date = last_date.max(Some(date));
                stream.push((None, EntryRef::Synthesized(conversions)));
            }
        }
        if clear && let Some(date) = last_date {
            let transfers = self.clear_transfers(&stream, date)?;
            stream.extend(
                transfers
                    .into_iter()
                    .map(|txn| (None, EntryRef::Synthesized(txn))),
            );
        }
        Ok(Box::new(stream.into_iter()))
    }

    /// Iterates the resolved directives in order, applies the optional `FROM` and
    /// posting-level `WHERE` filters, accumulates the running cumulative `balance`
    /// (over `WHERE`-passed postings) and the per-account `account_balance`, and
    /// yields one [`PostingContext`] per surviving posting. The `needs_*` flags
    /// gate the per-posting Inventory clones (issue #1080); pass them all `true`
    /// with no filter to materialize the full unfiltered table.
    ///
    /// `collect_contexts` controls whether the per-posting [`PostingContext`]
    /// stream is built at all. Callers that only consume `account_balances` (the
    /// `BALANCES` command) pass `false` to skip materializing — and immediately
    /// discarding — a context per posting; the returned `postings` is then empty.
    // Four independent, individually-documented scan toggles on one internal hot
    // path; a flags struct would add per-call construction churn here without
    // changing the boolean nature of the configuration.
    #[allow(clippy::fn_params_excessive_bools)]
    fn scan_postings(
        &self,
        from: Option<&FromClause>,
        where_clause: Option<&Expr>,
        needs: ScanNeeds,
        collect_contexts: bool,
    ) -> Result<PostingScan<'a>, QueryError> {
        let ScanNeeds {
            balance: needs_balance,
            account_balance: needs_account_balance,
            where_reads_balance,
            where_reads_account_balance,
            output_reads_account_balance,
            txn_accounts: needs_txn_accounts,
        } = needs;
        let mut postings = Vec::new();
        // Per-account running balance — accumulates every posting the FROM clause
        // keeps (plus the pre-`open_on` carry-in below), independent of the WHERE
        // filter, so `account_balance` always reflects the account's true ledger
        // balance at the point of the posting.
        // Realize through the BOOKING ENGINE, not a bare inventory map.
        //
        // This used to be `FxHashMap<Account, Inventory>` accumulated with
        // `Inventory::add` — unconditionally, with no reduction branch at all.
        // For FIFO/LIFO that looks right by coincidence: booking has already
        // resolved a reduction's cost, so its lot key matches an existing lot
        // and `add` nets it. Under AVERAGE it does not, because the reduction
        // is booked at the MERGED average cost — a key belonging to no
        // augmentation — so it survived as a dangling negative position and
        // BALANCES reported `10 {200}  10 {150}  -5 {175}` for an account
        // holding 15 (#1985).
        //
        // `replay_posting` is the same decision `report balances` realizes
        // through, which is the point: two realizations of one ledger is the
        // duplication registry's realization family, and this was the drift.
        // Single cumulative running balance across WHERE-filtered postings in
        // iteration order. This is the bean-query `balance` semantic: a snapshot
        // of "everything selected so far" rather than a per-account view.
        // SHARED backing: cloned once per output row below. A contiguous
        // copy per row is what #1086 is about — 2000 lots x 2000 rows holds
        // ~2M positions at once (measured 395 MB vs 31 MB).
        // AVERAGE accounts presented as their pools (#2543), see
        // `RunningBalance`.
        let mut cumulative_balance = running_balance::RunningBalance::new();

        // Create an iterator over (directive_index, directive) pairs
        // Handle both spanned and unspanned directives
        let directive_iter: Vec<(usize, &Directive)> =
            self.resolved_directives().enumerate().collect();
        // Register from the vec just built rather than walking the directive
        // stream a second time — Copilot's catch. `register_account_methods`
        // only reads `Open` directives, so the order is irrelevant and this is
        // the same registration, one pass earlier.
        // The default is the ledger's effective booking method, the one the
        // loader booked with (#2386), not `BookingEngine::new()`'s FIFO.
        let mut engine = rustledger_booking::BookingEngine::for_ledger(
            self.booking_method,
            directive_iter.iter().map(|(_, d)| *d),
        );

        // Resolve a posting to a Position that preserves cost basis when present.
        // The single cost-resolve lives in `Position::from_posting`, shared with
        // every other balance accumulator in this crate so lot details can't be
        // dropped by a divergent copy.
        let resolve_position = |posting: &rustledger_core::Posting, txn_date: NaiveDate| {
            posting
                .amount()
                .map(|units| Position::from_posting(units, posting.cost.as_deref(), txn_date))
        };

        // The FROM filter expression; the date window is the stream's
        // (`window_transactions`). An entry-level filter keeps or drops a
        // transaction whole. A posting-level one is a ROW filter, joined to
        // WHERE with AND, as beanquery compiles it (#2414): a transaction is replayed
        // whole when any of its postings passes, so `account_balance` stays
        // the account's own running balance, but only the passing postings
        // become rows.
        let from_filter = from.and_then(|f| f.filter.as_ref());
        let row_filter = from_filter.filter(|f| evaluation::from_filter_reads_postings(f));
        // A row filter reading `accounts` / `other_accounts` is evaluated per
        // posting, so it reads the transaction's set once per posting: built
        // per evaluation, that was a sort of every account for every posting,
        // quadratic in a large transaction (#2580).
        let filter_reads_accounts = row_filter.is_some_and(filter_reads_txn_accounts);
        // BALANCES' per-account totals under a filter, where the engine's
        // replay is not the answer for every account. Under any filter,
        // entry-level or posting-level, BALANCES replays EVERY transaction of
        // the window, so booking reads each sale against the lots it sold
        // from, and records which postings the filter selected. Replaying
        // only the selected transactions booked a sale without its lots:
        // `BALANCES FROM year = 2024` failed with "No matching lot" on a
        // ledger that sells in 2024 what it bought in 2023, where bean-query
        // sums the selected postings (#2630).
        let balances_selection = !collect_contexts && from_filter.is_some();
        let mut selection: FxHashMap<rustledger_core::Account, RowSelection> = FxHashMap::default();
        // Per posting, whether the filter selected it; empty when no filter
        // decides per posting (no filter, or an entry-level one outside
        // BALANCES, which keeps or drops the transaction whole).
        let mut passes: Vec<bool> = Vec::new();
        // Whether this scan replays the booked ledger itself: every
        // transaction from the first, in booking order. Then each posting's
        // reduction-or-augmentation is the one booking recorded (#2390),
        // as `apply` realizes it, rather than asked again of the booked
        // posting (the disagreement behind #2380). Not under `OPEN ON`,
        // which starts from summaries booking never saw, nor under a filter
        // that drops transactions from the replay: that is a different
        // ledger, and the replay asks it its own question (#1985). `CLOSE`
        // only cuts the tail, and what `CLOSE`/`CLEAR` append carries no
        // decision.
        let replays_as_booked =
            from.and_then(|f| f.open_on).is_none() && (from_filter.is_none() || balances_selection);

        for (txn_number, (directive_index, txn)) in
            self.window_transactions(from, directive_iter)?.enumerate()
        {
            passes.clear();
            // One account set per transaction, shared by the row filter and
            // the rows (#2504, #2580). Built before the filter only when the
            // filter reads it; otherwise only for a transaction that passes.
            let account_set =
                || std::sync::Arc::new(system_tables::TxnAccounts::of(&txn).into_owned());
            let mut txn_accounts = filter_reads_accounts.then(account_set);
            if let Some(filter) = row_filter {
                for i in 0..txn.postings.len() {
                    passes.push(self.evaluate_from_filter(
                        filter,
                        &txn,
                        i,
                        directive_index,
                        txn_accounts.as_ref(),
                    )?);
                }
                if !passes.contains(&true) && !balances_selection {
                    continue;
                }
            } else if let Some(filter) = from_filter {
                // A transaction without postings has no row for the filter
                // to keep, and no posting for a column to read.
                let keep = !txn.postings.is_empty()
                    && self.evaluate_from_filter(filter, &txn, 0, directive_index, None)?;
                if balances_selection {
                    passes.resize(txn.postings.len(), keep);
                } else if !keep {
                    continue;
                }
            }
            if txn_accounts.is_none() && needs_txn_accounts && collect_contexts {
                txn_accounts = Some(account_set());
            }

            // Replayed in the order `book` read the transaction, not one
            // posting at a time against live state: a transaction that
            // sells past a lot it touches reads differently the second way,
            // and `BALANCES` then failed on ledgers `check` accepts
            // (#2380). A posting's `account_balance` is the state the walk
            // reaches over the postings up to and including it.
            let mut replay = needs_account_balance.then(|| {
                if replays_as_booked {
                    engine.begin_replay_as_booked(&txn)
                } else {
                    engine.begin_replay(&txn)
                }
            });
            // An AVERAGE account's running balance is presented as its pools,
            // as `BALANCES` presents it (#2543). Anything else shares the
            // engine's copy (#2086).
            let snapshot = |replay: &Option<rustledger_booking::TransactionReplay<'_, '_>>,
                            account: &rustledger_core::Account|
             -> Result<Option<std::sync::Arc<Inventory>>, QueryError> {
                let eval = |e: String| QueryError::Evaluation(e);
                let Some(shared) = replay
                    .as_ref()
                    .map_or(Ok(None), |r| r.account_snapshot(account))
                    .map_err(|e| eval(e.to_string()))?
                else {
                    return Ok(None);
                };
                if !self.account_is_average(account) {
                    return Ok(Some(shared));
                }
                let mut pooled = (*shared).clone();
                rustledger_booking::present_inventory(
                    rustledger_core::BookingMethod::Average,
                    &mut pooled,
                )
                .map_err(|e| eval(e.to_string()))?;
                Ok(Some(std::sync::Arc::new(pooled)))
            };
            for (i, posting) in txn.postings.iter().enumerate() {
                // Update the account-level running balance regardless of
                // whether this posting passes WHERE — `account_balance`
                // should always reflect the underlying ledger truth.
                // Skip the update entirely when the query doesn't read
                // account_balance (saves the `.clone()` + map probe per
                // posting; `Inventory::add` allocates internally so the
                // saving compounds across a long run).
                // Only `needs_balance` reads this now. Before #1985 the
                // per-account accumulation used it too, so it was
                // unconditional; `replay_posting` resolves the position
                // itself, so computing it here for a query that reads
                // neither column was a `Position::from_posting` per
                // posting for nothing. Copilot's catch.
                let resolved = needs_balance
                    .then(|| resolve_position(posting, txn.date))
                    .flatten();
                if let Some(replay) = replay.as_mut() {
                    replay
                        .advance()
                        .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                }

                // The row half of a filter decided per posting: the posting
                // was replayed above, since the account's running balance is
                // the ledger's, but it is no row.
                // The per-account record is BALANCES' (`collect_contexts`
                // false), the only reader of `account_balances`.
                if !passes.is_empty() {
                    if balances_selection {
                        let chosen = selection.entry(posting.account.clone()).or_default();
                        if passes[i] {
                            chosen.selected = true;
                            if self.account_is_average(&posting.account) {
                                if chosen.last_txn != Some(txn_number) {
                                    chosen.last_txn = Some(txn_number);
                                    chosen
                                        .average_subsets
                                        .push(rustledger_core::Transaction::new(
                                            txn.date,
                                            txn.narration.clone(),
                                        ));
                                }
                                if let Some(subset) = chosen.average_subsets.last_mut() {
                                    subset.postings.push(posting.clone());
                                }
                            }
                            if let Some(units) = posting.amount() {
                                chosen
                                    .sum
                                    .add_with_total(
                                        Position::from_posting(
                                            units,
                                            posting.cost.as_deref(),
                                            txn.date,
                                        ),
                                        rustledger_booking::posting_lot_total(posting, units),
                                    )
                                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                            }
                        } else {
                            chosen.rejected = true;
                        }
                    }
                    if !passes[i] {
                        continue;
                    }
                }

                // Callers that only want the per-account totals (BALANCES, via
                // `build_balances_with_filter`) pass `collect_contexts = false`:
                // `account_balances` is already updated above, so skip building
                // and pushing a `PostingContext` (and its per-posting Inventory
                // clone) for every posting — a large-ledger CPU/memory win that
                // avoids materializing a stream BALANCES would just discard.
                if !collect_contexts {
                    continue;
                }

                // Build the context with both balance views. The cumulative
                // snapshot is the running total *before* this posting; we
                // update it after WHERE passes so postings rejected by WHERE
                // don't pollute the cumulative. Cloning the cumulative
                // `Inventory` is the hot allocation — it grows monotonically
                // across the iteration, so a 22k-posting WHERE-filtered
                // query was producing ~3 clones × thousands of positions per
                // posting (issue #1080 — multi-GB WASM heap growth).
                //
                // `balance` and `account_balance` have asymmetric pre/post
                // semantics so they gate differently:
                //
                // * `balance` is refreshed post-WHERE below — its pre-WHERE
                //   slot only matters when the WHERE clause itself reads
                //   the column. For `SELECT balance FROM #postings` (no
                //   WHERE-time read), we skip the pre-WHERE clone entirely
                //   and let the post-WHERE refresh fill it. Saves one
                //   clone-per-posting versus the gating logic
                //   in the first cut of this fix (Copilot review on PR #1085).
                //
                // * `account_balance` is NOT refreshed post-WHERE —
                //   account_balances is updated *before* this block, so
                //   the value here is already the post-update running
                //   total. We populate it eagerly when `needs_account_balance`
                //   so SELECT / ORDER BY / HAVING / etc. can read it.
                let mut ctx = PostingContext {
                    transaction: txn.clone(),
                    posting_index: i,
                    balance: if where_reads_balance {
                        Some(cumulative_balance.snapshot()?)
                    } else {
                        None
                    },
                    // Snapshotting the account's inventory used to copy
                    // every lot, for EVERY posting the FROM clause kept,
                    // including the ones WHERE was about to reject. That is
                    // O(rows x lots) — 0.11s / 0.39s / 3.31s for 1k / 2k /
                    // 6k transactions, quadratic (#2086).
                    //
                    // Same treatment `balance` got in #1085: the pre-WHERE
                    // copy is only observable when the WHERE clause itself
                    // reads the column. Otherwise it is filled in below,
                    // for surviving rows only. Nothing mutates the engine
                    // between here and there, so the deferred value is the
                    // same one.
                    account_balance: if needs_account_balance && where_reads_account_balance {
                        snapshot(&replay, &posting.account)?
                    } else {
                        None
                    },
                    directive_index,
                    txn_accounts: txn_accounts.clone(),
                };

                // Check WHERE clause (posting-level filter)
                if let Some(where_expr) = where_clause
                    && !self.evaluate_predicate(where_expr, &ctx)?
                {
                    continue;
                }

                // WHERE passed: contribute this posting to the cumulative
                // balance and refresh the snapshot in ctx so SELECT sees
                // the post-update value. Both steps are no-ops when the
                // query doesn't read `balance`.
                if needs_balance {
                    if let Some(pos) = resolved {
                        cumulative_balance.add(
                            posting,
                            txn.date,
                            pos,
                            self.account_is_average(&posting.account),
                        )?;
                    }
                    ctx.balance = Some(cumulative_balance.snapshot()?);
                }
                // The deferred half of the gate above: this row survived, so
                // it is one of the few that will actually be read.
                if output_reads_account_balance {
                    if ctx.account_balance.is_none() {
                        ctx.account_balance = snapshot(&replay, &posting.account)?;
                    }
                    // Kept for output, so detach a large one: a compact,
                    // indexless copy of its positions rather than the
                    // engine's own `Arc`. Holding the engine's made its next
                    // change to this account deep-copy the whole booking
                    // inventory, tombstones and lot index included, once
                    // per row: about 430 bytes per lot, 28 GB on a
                    // 20k-transaction FIFO ledger (#2383). Dropping the
                    // `Arc` also returns the engine's copy to unique
                    // ownership. A small inventory has nothing to shed and
                    // measured slightly larger detached, so it keeps the
                    // shared `Arc` as before.
                    if ctx
                        .account_balance
                        .as_ref()
                        .is_some_and(|inv| inv.len() >= DETACH_ACCOUNT_BALANCE_AT)
                    {
                        ctx.account_balance = ctx
                            .account_balance
                            .take()
                            .map(|inv| std::sync::Arc::new(inv.detached_snapshot()));
                    }
                } else {
                    // The filter has had its look. Dropping the snapshot
                    // here returns the engine's `Arc` to unique ownership,
                    // so the next posting on this account mutates in place
                    // instead of copying every lot (#2086).
                    ctx.account_balance = None;
                }
                postings.push(ctx);
            }
            cumulative_balance.end_transaction();
            if let Some(replay) = replay {
                replay
                    .finish()
                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
            }
        }

        // As each account is presented: an AVERAGE account as its pools,
        // before a sale as after one (#2543).
        let mut account_balances = engine
            .into_presented_inventories()
            .map_err(|e| QueryError::Evaluation(e.to_string()))?;
        if balances_selection {
            // Under a filter an account's total is the sum of its selected
            // postings (beanquery's BALANCES is `SUM(position)` over the
            // rows). Where every posting of the account in the window was
            // selected, the engine's booked inventory is that sum, realized
            // as booking realizes it (#1985); where some were not, it is the
            // sum of the selected ones as `SUM(position)` computes it (an
            // AVERAGE account's realized on their own, below); an account
            // with none is no row.
            account_balances
                .retain(|account, _| selection.get(account).is_some_and(|s| s.selected));
            for (account, mut chosen) in selection {
                if chosen.selected && chosen.rejected {
                    // As `SUM(position)` realizes an AVERAGE account's
                    // selected postings: replayed through booking on their
                    // own, so a sale in the subset reduces its pool rather
                    // than standing beside it as a short; the plain sum,
                    // unmerged, when booking cannot realize them.
                    if self.account_is_average(&account)
                        && let Some(realized) =
                            aggregation::realize_average_subsets(&chosen.average_subsets)?
                    {
                        chosen.sum = realized;
                    }
                    account_balances.insert(account, chosen.sum);
                }
            }
        }
        Ok(PostingScan {
            postings,
            account_balances,
        })
    }
    /// Is this call `WEIGHT(position)` over the posting COLUMN?
    ///
    /// Deliberately narrow. `WEIGHT(<anything else>)` — a literal, an
    /// expression, `SUM(position)` — keeps going to the shared value registry,
    /// so this reintroduces exactly one lazy-path arm rather than un-collapsing
    /// the dual dispatch the registry exists to prevent.
    fn is_position_column(func: &FunctionCall) -> bool {
        matches!(
            func.args.as_slice(),
            [Expr::Column(c)] if c.eq_ignore_ascii_case("position")
        )
    }

    fn evaluate_function(
        &self,
        func: &FunctionCall,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        let upper = UpperName::new(&func.name);
        let name = upper.as_str();
        match name {
            // Metadata functions read the row's `PostingContext`, so they stay
            // on the lazy path rather than routing through the value registry.
            "META" | "ENTRY_META" | "ANY_META" | "POSTING_META" => self
                .eval_meta_function(name, func, ctx)
                .map_err(|error| self.signature_refusal_on_row(func, ctx, error)),
            // COALESCE short-circuits on its raw argument expressions and must
            // NOT pre-evaluate every argument, so it stays on the lazy path.
            "COALESCE" => self.eval_coalesce(func, ctx),
            // `WEIGHT(position)` needs the POSTING, not the evaluated argument,
            // for the same reason the META family does: the value registry has
            // already lost what the answer depends on.
            //
            // The canonical weight ladder in `rustledger_booking::posting_weight`
            // is cost, then PRICE, then units. A `Value::Position` carries units
            // and cost and no price at all, so the eager path could implement
            // only two of the three rungs and silently returned the units for a
            // priced posting — `10 EUR @ 1.10 USD` gave `10 EUR` where the
            // `weight` column gives `11.00 USD`. A different number in a
            // different currency, so summing WEIGHT() over a ledger with priced
            // postings produced a currency-mixed total (#1966).
            //
            // Routing to the same helper the `weight` COLUMN uses makes the two
            // spellings one computation rather than two implementations that
            // agree by inspection. It also closes the residual scale gap from
            // #1963 — the column's exact `100.00` instead of a re-derived `100`.
            //
            // `COST(position)` for the same reason (#2425): the posting still
            // carries a `{{T}}` lot's exact total, which the `Position` value
            // has already resolved away. Any other argument, or a posting
            // whose cost is not booked, falls to the value path below.
            //
            // A table row read from a posting answers through the same
            // `posting_function` (#2442, `RowOrigin`).
            "WEIGHT" | "COST" if Self::is_position_column(func) => {
                match posting_function(name, &ctx.transaction.postings[ctx.posting_index]) {
                    Some(value) => value,
                    None => self.evaluate_on_argument_values(name, func, ctx),
                }
            }
            // `HAS_ACCOUNT(regex)` asks about the whole ENTRY, so like the META
            // family it needs the row's transaction rather than the evaluated
            // argument list. It was already implemented for the FROM clause in
            // `evaluate_from_filter`; without this arm the same name resolved
            // there and raised `UnknownFunction` in a projection (#2153).
            "HAS_ACCOUNT" => {
                let args = func
                    .args
                    .iter()
                    .map(|a| self.evaluate_expr(a, ctx))
                    .collect::<Result<Vec<_>, _>>()?;
                let [arg] = args.as_slice() else {
                    return Err(Self::no_function_matches(name, &args));
                };
                let Value::String(pattern) = arg else {
                    return match arg {
                        Value::Null => Ok(Value::Null),
                        _ => Err(Self::signature_refusal(
                            name,
                            &args,
                            QueryError::Type("HAS_ACCOUNT expects a string pattern".to_string()),
                        )),
                    };
                };
                Ok(Value::Boolean(
                    self.entry_has_account(&ctx.transaction, pattern)?,
                ))
            }
            // Aggregates evaluate to Null per row; real aggregation happens in
            // the aggregation pass.
            "SUM" | "COUNT" | "MIN" | "MAX" | "FIRST" | "LAST" | "AVG" => Ok(Value::Null),
            // Every other function: evaluate the arguments, then dispatch through
            // the single value-based registry shared with `#postings`, aggregates,
            // and subqueries. Unknown names fall through to its `UnknownFunction`
            // arm. This is the collapse of the formerly-duplicated lazy dispatch
            // onto `evaluate_function_on_values` (dual-eval-path unification).
            _ => self.evaluate_on_argument_values(name, func, ctx),
        }
    }

    /// The value path: evaluate `func`'s arguments on this row, then the
    /// function on those values. What every function without a lazy-path arm
    /// takes, and what `COST(position)` falls back to when the posting's cost
    /// is not booked.
    ///
    /// `name` is already upper-cased ([`evaluate_function`](Self::evaluate_function)
    /// matched on it), so this enters the dispatch past its own upper-casing:
    /// [`Self::evaluate_function_on_values`] with the name it would compute.
    /// Inlined into its per-row caller, as the whole call path was in
    /// v0.25.0: each extra frame on it cost more than the dispatch (#3631).
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn evaluate_on_argument_values(
        &self,
        name: &str,
        func: &FunctionCall,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        // On the stack for the usual one to three arguments: this runs once
        // per call per row, and a `Vec` was an allocation each time. A loop,
        // not `collect` over `Result`s: that left an out-of-line
        // `try_process` frame per call.
        let mut args = smallvec::SmallVec::<[Value; 3]>::new();
        for arg in &func.args {
            args.push(self.evaluate_expr(arg, ctx)?);
        }
        self.dispatch_function_on_upper(name, name, &args)
            .map_err(|error| Self::signature_refusal(name, &args, error))
    }

    /// Evaluate a function with pre-evaluated arguments (for subquery context).
    ///
    /// # Errors
    ///
    /// A call the function refuses ([`QueryError::UnknownFunction`],
    /// [`QueryError::InvalidArguments`] or [`QueryError::Type`]) whose
    /// arguments' types match none of its signatures
    /// ([`signatures::has_signature`]) is refused as bean-query refuses it,
    /// `no function matches "length(int)" name and argument types`
    /// ([`signatures::no_function_matches`]): an unknown name, a wrong
    /// argument count, an argument of a type the function does not take.
    /// bean-query refuses these before any row is read, and so does the
    /// static check ([`evaluation::check_static_types`]) wherever every
    /// argument's type is known there; a call it cannot type (a metadata
    /// value, a `NULL`, a created table's column) is refused here, naming
    /// each argument's type as its value gives it ([`Value::type_name`],
    /// `nonetype` for NULL), so a metadata value is named by what it holds,
    /// where bean-query says `object`. A refusal of a call whose types do
    /// match (`interval(1, 'fortnight')`, `date_add(date, 0.5)`), or a type
    /// error on a NULL argument, keeps its own message.
    fn evaluate_function_on_values(&self, name: &str, args: &[Value]) -> Result<Value, QueryError> {
        self.dispatch_function_on_values(name, args)
            .map_err(|error| Self::signature_refusal(name, args, error))
    }

    /// `error`, a function's refusal of a call to `name` on `args`, as
    /// bean-query words it when the arguments' types match none of the
    /// function's signatures ([`Self::no_function_matches`]); any other
    /// error as it is. See [`Self::evaluate_function_on_values`].
    ///
    /// A type error on a NULL argument keeps its own words (`CONVERT: second
    /// argument evaluated to NULL`): the NULL's type is not known here, so
    /// naming it `nonetype` would be a guess where bean-query names the type
    /// of the column or expression it came from.
    fn signature_refusal(name: &str, args: &[Value], error: QueryError) -> QueryError {
        let refusal = match error {
            QueryError::UnknownFunction(_) | QueryError::InvalidArguments(..) => true,
            QueryError::Type(_) => !args.iter().any(|arg| matches!(arg, Value::Null)),
            _ => false,
        };
        if refusal && !signatures::has_signature(name, &Self::argument_types(args)) {
            Self::no_function_matches(name, args)
        } else {
            error
        }
    }

    /// [`Self::signature_refusal`] of `error`, a refusal of `func` on a row
    /// by a function that reads its arguments itself (`meta`,
    /// `has_account`): its arguments are evaluated on `ctx` to name their
    /// types, and the error is kept as it is if one of them fails.
    fn signature_refusal_on_row(
        &self,
        func: &FunctionCall,
        ctx: &PostingContext,
        error: QueryError,
    ) -> QueryError {
        match func
            .args
            .iter()
            .map(|arg| self.evaluate_expr(arg, ctx))
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(args) => Self::signature_refusal(&func.name, &args, error),
            Err(_) => error,
        }
    }

    /// The types of `args` as [`signatures`] names them: each value's
    /// [`Value::type_name`], and `NULL` for a NULL.
    fn argument_types(args: &[Value]) -> smallvec::SmallVec<[&'static str; 3]> {
        args.iter()
            .map(|arg| match arg {
                Value::Null => "NULL",
                arg => arg.type_name(),
            })
            .collect()
    }

    /// bean-query's refusal of a call to `name` on `args`, which matches no
    /// signature of it: `no function matches "has_account(int, int)" name
    /// and argument types`, each argument named as
    /// [`Self::evaluate_function_on_values`] names it.
    fn no_function_matches(name: &str, args: &[Value]) -> QueryError {
        signatures::no_function_matches(name, Self::argument_types(args))
    }

    /// [`Self::evaluate_function_on_values`], each function's own refusals
    /// as it words them.
    fn dispatch_function_on_values(&self, name: &str, args: &[Value]) -> Result<Value, QueryError> {
        let upper = UpperName::new(name);
        self.dispatch_function_on_upper(name, upper.as_str(), args)
    }

    /// [`Self::dispatch_function_on_values`] of `name`, given it upper-cased
    /// as `name_upper` (the name an unknown function is refused with stays
    /// `name`, as the caller spelled it).
    fn dispatch_function_on_upper(
        &self,
        name: &str,
        name_upper: &str,
        args: &[Value],
    ) -> Result<Value, QueryError> {
        // The NULL test first: nearly every call has no NULL argument, and
        // it is a few compares where the name test is a string match.
        if args.iter().any(|a| matches!(a, Value::Null))
            && Self::is_null_in_null_out(name_upper, args.len())
        {
            return Ok(Value::Null);
        }
        match name_upper {
            // Date functions
            "TODAY" => {
                // Takes no arguments; reject extras to match the lazy path.
                Self::require_args_count(name_upper, args, 0)?;
                Ok(Value::Date(jiff::ZonedDateTime::now().date()))
            }
            "YEAR" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Date(d) => Ok(Value::Integer(d.year().into())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("YEAR expects a date".to_string())),
                }
            }
            "MONTH" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Date(d) => Ok(Value::Integer(d.month().into())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("MONTH expects a date".to_string())),
                }
            }
            "DAY" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Date(d) => Ok(Value::Integer(d.day().into())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("DAY expects a date".to_string())),
                }
            }
            // String functions
            "LENGTH" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    // Count Unicode characters, not UTF-8 bytes (matches beanquery).
                    Value::String(s) => Ok(Value::Integer(s.chars().count() as i64)),
                    Value::StringSet(s) | Value::StringList(s) | Value::List(s) => {
                        Ok(Value::Integer(s.len() as i64))
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "LENGTH expects a string or set".to_string(),
                    )),
                }
            }
            "UPPER" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => Ok(Value::String(s.to_uppercase())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("UPPER expects a string".to_string())),
                }
            }
            "LOWER" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => Ok(Value::String(s.to_lowercase())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("LOWER expects a string".to_string())),
                }
            }
            "TRIM" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => Ok(Value::String(s.trim().to_string())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("TRIM expects a string".to_string())),
                }
            }
            // Math functions
            // bean-query's `abs` takes a number, a position and an inventory
            // (not an amount). A position keeps its cost, as beancount's
            // `abs(Position)` does, and an inventory takes each position's.
            "ABS" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Number(n) => Ok(Value::Number(n.abs())),
                    Value::Integer(i) => Ok(Value::Integer(i.abs())),
                    Value::Position(p) => Ok(Value::Position(Box::new(Self::position_abs(p)))),
                    Value::Inventory(inv) => Self::map_inventory(inv, Self::position_abs),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "ABS expects a number, position or inventory".to_string(),
                    )),
                }
            }
            "ROUND" => Self::round_on_values(args),
            // Utility functions
            "COALESCE" => {
                for arg in args {
                    if !matches!(arg, Value::Null) {
                        return Ok(arg.clone());
                    }
                }
                Ok(Value::Null)
            }
            // Position/Amount functions
            "NUMBER" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Amount(a) => Ok(Value::Number(a.number)),
                    // A position and an inventory are rledger's own
                    // (compatibility.md Q-38). A bare number is refused, as
                    // bean-query refuses `number(int)` and `number(decimal)`:
                    // it was its own number, which hid a type mistake (#3606).
                    Value::Position(p) => Ok(Value::Number(p.units.number)),
                    Value::Inventory(inv) => {
                        // For inventory, only return a number if all positions share the same
                        // currency. Summing across different currencies is not meaningful.
                        // Single pass: track the first currency and running total, bail out
                        // to Null on any currency mismatch.
                        //
                        // An inventory that holds nothing (no positions, or only
                        // zero ones, as a balance back at zero keeps) is NULL, as
                        // `get` and `only` read it: a `0` could not be told from a
                        // real zero holding (#2821).
                        let mut iter = Self::held_positions(inv);
                        let Some(first) = iter.next() else {
                            return Ok(Value::Null);
                        };
                        let first_currency = &first.units.currency;
                        let mut total = first.units.number;
                        for pos in iter {
                            if &pos.units.currency != first_currency {
                                return Ok(Value::Null);
                            }
                            // Python scale rule, same as SUM — see
                            // `rustledger_core::add_python_scale`. This walks
                            // a multi-lot inventory (cost-bearing lots are not
                            // coalesced), so it is a real accumulation and
                            // gets the same rule rather than a second
                            // convention.
                            //
                            // Scope note, so this is not mistaken for a fix of
                            // the visible symptom: no ledger is known that
                            // makes THIS loop's own zero-crossing observable —
                            // booking rejects the reductions that would build
                            // one. The `0` vs `0.00` that `NUMBER(SUM(position))`
                            // does show on a single-currency ledger comes from
                            // further upstream, where `Inventory::add`
                            // coalesces same-key lots with a plain
                            // `checked_add` and drops the scale there. Fixing
                            // that is a `rustledger-core` change read by every
                            // balance surface (reports, FFI, BQL) and wants its
                            // own compat sweep.
                            total = rustledger_core::add_python_scale(total, pos.units.number);
                        }
                        Ok(Value::Number(total))
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "NUMBER expects an amount, position, or inventory".to_string(),
                    )),
                }
            }
            "CURRENCY" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Amount(a) => Ok(Value::String(a.currency.to_string())),
                    Value::Position(p) => Ok(Value::String(p.units.currency.to_string())),
                    Value::Inventory(inv) => {
                        // The currency of the first position held, or NULL when it
                        // holds nothing: a zero position left by a balance back at
                        // zero names no currency (#2821), as for `NUMBER`.
                        if let Some(pos) = Self::held_positions(inv).next() {
                            Ok(Value::String(pos.units.currency.to_string()))
                        } else {
                            Ok(Value::Null)
                        }
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "CURRENCY expects an amount or position".to_string(),
                    )),
                }
            }
            "UNITS" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Position(p) => Ok(Value::Amount(p.units.clone())),
                    Value::Amount(a) => Ok(Value::Amount(a.clone())),
                    Value::Inventory(inv) => {
                        // Return inventory with just units (no cost info)
                        let mut units_inv = Inventory::new();
                        for pos in inv.positions() {
                            units_inv
                                .add(Position::simple(pos.units.clone()))
                                .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                        }
                        Ok(Value::Inventory(std::sync::Arc::new(units_inv)))
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "UNITS expects a position or inventory".to_string(),
                    )),
                }
            }
            "COST" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Position(p) => {
                        if let Some(cost) = &p.cost {
                            // Preserve sign: buys give positive cost, sells give negative
                            let total = p
                                .units
                                .number
                                .checked_mul(cost.number)
                                .ok_or_else(|| overflow_err(&cost.currency))?;
                            Ok(Value::Amount(Amount::new(total, cost.currency.clone())))
                        } else {
                            Ok(Value::Amount(p.units.clone()))
                        }
                    }
                    Value::Amount(a) => Ok(Value::Amount(a.clone())),
                    // What each lot cost, per currency, as bean-query's
                    // `cost(inventory)` gives it (#2430). This summed every
                    // lot's cost into ONE number, in whichever currency came
                    // first: 30 USD and 207 EUR of cost came out `237 USD`.
                    // `at_cost` also values a lot at the exact total its
                    // inventory keeps, which `sum(position)` now records, so a
                    // `{{500 USD}}` lot is 500 and not `3 × 166.66…67`.
                    Value::Inventory(inv) => inv
                        .at_cost()
                        .map(|cost| Value::Inventory(std::sync::Arc::new(cost)))
                        .map_err(|e| overflow_err(&e.currency)),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "COST expects a position or inventory".to_string(),
                    )),
                }
            }
            "VALUE" => {
                // Use shared VALUE implementation for consistent behavior.
                // See `eval_value` on PositionFunctions for the full signature
                // contract (DATE vs. currency-string dispatch).
                if args.is_empty() || args.len() > 2 {
                    return Err(QueryError::InvalidArguments(
                        "VALUE".to_string(),
                        "expected 1-2 arguments".to_string(),
                    ));
                }
                let (explicit_currency, at_date) = if args.len() == 2 {
                    match &args[1] {
                        Value::Date(d) => (None, Some(*d)),
                        Value::String(s) => (Some(s.as_str()), None),
                        Value::Null => {
                            return Err(QueryError::Type(
                                concat!(
                                    "VALUE: second argument evaluated to NULL; ",
                                    "expected a date or currency string ",
                                    "(this often means an aggregate expression couldn't ",
                                    "evaluate against an empty group — see issue #902)",
                                )
                                .to_string(),
                            ));
                        }
                        _ => {
                            return Err(QueryError::Type(
                                "VALUE second argument must be a date or currency string"
                                    .to_string(),
                            ));
                        }
                    }
                } else {
                    (None, None)
                };
                // An amount has no cost to value it at, and bean-query has no
                // `value(amount, ...)`: refused, where it was the amount
                // itself, or with a currency converted as `convert(amount,
                // str)` converts it (#3606).
                if matches!(args[0], Value::Amount(_)) {
                    return Err(QueryError::Type(
                        "VALUE expects a position or inventory".to_string(),
                    ));
                }
                self.convert_to_market_value(&args[0], explicit_currency, at_date)
            }
            // Math functions
            "SAFEDIV" => {
                Self::require_args_count(name_upper, args, 2)?;
                let (dividend, divisor) = (&args[0], &args[1]);
                match (dividend, divisor) {
                    // NULL propagates.
                    (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
                    // Any numeric pair: coerce to Decimal and divide. A zero
                    // divisor yields 0 (the "safe" in SAFEDIV) — matching
                    // beanquery and the per-row `eval_safediv` path, which used to
                    // disagree (this path returned NULL on a zero divisor).
                    _ => {
                        let to_dec = |v: &Value| match v {
                            Value::Number(n) => Some(*n),
                            Value::Integer(i) => Some(Decimal::from(*i)),
                            _ => None,
                        };
                        match (to_dec(dividend), to_dec(divisor)) {
                            (Some(a), Some(b)) => Ok(Value::Number(if b.is_zero() {
                                Decimal::ZERO
                            } else {
                                a / b
                            })),
                            _ => Err(QueryError::Type(
                                "SAFEDIV expects numeric arguments".to_string(),
                            )),
                        }
                    }
                }
            }
            // bean-query's `neg` takes a number, an amount, a position and an
            // inventory (#2703). A position keeps its cost, as beancount's
            // `-Position` does, and an inventory negates each position.
            "NEG" => {
                Self::require_args_count(name_upper, args, 1)?;
                // Python's sign rule for a zero (`negate_python`):
                // `neg(0.00)` is `0.00`, as `-Decimal('0.00')` is (#3626).
                match &args[0] {
                    Value::Number(n) => Ok(Value::Number(rustledger_core::negate_python(*n))),
                    Value::Integer(i) => Ok(Value::Integer(-i)),
                    Value::Amount(a) => Ok(Value::Amount(Amount::new(
                        rustledger_core::negate_python(a.number),
                        a.currency.clone(),
                    ))),
                    Value::Position(p) => Ok(Value::Position(Box::new(Self::neg_position(p)))),
                    Value::Inventory(inv) => Self::map_inventory(inv, Self::neg_position),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "NEG expects a number, amount, position or inventory".to_string(),
                    )),
                }
            }
            // Account functions
            "ACCOUNT_SORTKEY" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => {
                        let type_index = self.account_type_index(s);
                        Ok(Value::String(format!("{type_index}-{s}")))
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "ACCOUNT_SORTKEY expects an account string".to_string(),
                    )),
                }
            }
            "PARENT" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => {
                        if let Some(idx) = s.rfind(':') {
                            Ok(Value::String(s[..idx].to_string()))
                        } else {
                            Ok(Value::Null)
                        }
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "PARENT expects an account string".to_string(),
                    )),
                }
            }
            "LEAF" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => {
                        if let Some(idx) = s.rfind(':') {
                            Ok(Value::String(s[idx + 1..].to_string()))
                        } else {
                            Ok(Value::String(s.clone()))
                        }
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "LEAF expects an account string".to_string(),
                    )),
                }
            }
            "ROOT" => {
                if args.is_empty() || args.len() > 2 {
                    return Err(QueryError::InvalidArguments(
                        "ROOT".to_string(),
                        "expected 1 or 2 arguments".to_string(),
                    ));
                }
                let n = if args.len() == 2 {
                    let raw = match &args[1] {
                        Value::Integer(i) => *i,
                        _ => {
                            return Err(QueryError::Type(
                                "ROOT second arg must be integer".to_string(),
                            ));
                        }
                    };
                    // Reject negatives explicitly — `i as usize` would silently
                    // turn -1 into `usize::MAX` and return the whole account.
                    // Mirrors the lazy `eval_root` guard so both paths agree.
                    usize::try_from(raw).map_err(|_| {
                        QueryError::Type(format!(
                            "ROOT second arg must be a non-negative integer, got {raw}"
                        ))
                    })?
                } else {
                    1
                };
                match &args[0] {
                    Value::String(s) => {
                        let parts: Vec<&str> = s.split(':').collect();
                        if n >= parts.len() {
                            Ok(Value::String(s.clone()))
                        } else {
                            Ok(Value::String(parts[..n].join(":")))
                        }
                    }
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "ROOT expects an account string".to_string(),
                    )),
                }
            }
            // ONLY function: extract single-currency amount from inventory
            "ONLY" => {
                Self::require_args_count(name_upper, args, 2)?;
                let currency = match &args[0] {
                    Value::String(s) => s.clone(),
                    // NULL propagates (beanquery parity): `first(cost_currency)`
                    // is NULL for groups without costs, and fava's Holdings
                    // by_currency query feeds exactly that into only() — see
                    // #1699. The second-argument match below already
                    // propagates; the asymmetry was the bug.
                    Value::Null => return Ok(Value::Null),
                    _ => {
                        return Err(QueryError::Type(
                            "ONLY: first argument must be a currency string".to_string(),
                        ));
                    }
                };
                match &args[1] {
                    // bean-query's `Inventory.get_currency_units`: the sum of
                    // the currency's units from `Decimal()`, so `0 USD` for an
                    // inventory with none of it. This was NULL, which
                    // `number(only(...))` and `currency(only(...))` could not
                    // tell from a NULL input.
                    //
                    // Summed over the positions, not read from
                    // `Inventory::units`: its per-currency total outlives the
                    // positions, so an account whose USD nets away answered
                    // `0.00` where bean-query, holding no position, says `0`.
                    // A zero position is skipped for the same reason: an
                    // inventory here can keep one that beancount's drops.
                    Value::Inventory(inv) => {
                        let total = inv
                            .positions()
                            .filter(|p| p.units.currency == currency && !p.units.number.is_zero())
                            .try_fold(Decimal::ZERO, |sum, p| sum.checked_add(p.units.number))
                            .ok_or_else(|| {
                                QueryError::Evaluation("ONLY: total out of range".to_string())
                            })?;
                        Ok(Value::Amount(Amount::new(total, &currency)))
                    }
                    // `only` reads an inventory, as bean-query's does: a
                    // position or an amount is refused, where it was its own
                    // units in that currency (#3606).
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "ONLY: second argument must be an inventory".to_string(),
                    )),
                }
            }
            // GETPRICE function - needs price database
            "GETPRICE" => {
                if args.len() < 2 || args.len() > 3 {
                    return Err(QueryError::InvalidArguments(
                        "GETPRICE".to_string(),
                        "expected 2 or 3 arguments".to_string(),
                    ));
                }
                // Handle NULL arguments gracefully. Currencies are upper case,
                // and bean-query's `getprice` upper-cases both arguments; a
                // lower-case one matched no price and gave NULL.
                let base = match &args[0] {
                    Value::String(s) => s.to_uppercase(),
                    Value::Null => return Ok(Value::Null),
                    _ => {
                        return Err(QueryError::Type(
                            "GETPRICE: first argument must be a currency string".to_string(),
                        ));
                    }
                };
                let quote = match &args[1] {
                    Value::String(s) => s.to_uppercase(),
                    Value::Null => return Ok(Value::Null),
                    _ => {
                        return Err(QueryError::Type(
                            "GETPRICE: second argument must be a currency string".to_string(),
                        ));
                    }
                };
                // No date is bean-query's `date=None`: the pair's latest rate,
                // even one dated after today (it was today's rate, #3453). A
                // NULL date means the same, deliberately (see `bql.md`). Any
                // other value is refused, as bean-query refuses
                // `getprice(str, str, str)`: it was dropped, so
                // `'2023-01-01'` read the latest price (#3606).
                let date = match args.get(2) {
                    Some(Value::Date(d)) => Some(*d),
                    None | Some(Value::Null) => None,
                    Some(_) => {
                        return Err(QueryError::Type(
                            "GETPRICE: third argument must be a date".to_string(),
                        ));
                    }
                };
                let price = match date {
                    Some(d) => self.price_db().get_price(&base, &quote, d),
                    None => self.price_db().get_latest_price(&base, &quote),
                };
                Ok(price.map_or(Value::Null, Value::Number))
            }
            // Inventory functions
            "EMPTY" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Inventory(inv) => Ok(Value::Boolean(inv.is_empty())),
                    // NULL in, NULL out, as bean-query's function wrapper
                    // returns None for a None argument: a missing inventory
                    // is not known to be empty. This was TRUE (Q-12).
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("EMPTY expects an inventory".to_string())),
                }
            }
            "FILTER_CURRENCY" => {
                Self::require_args_count(name_upper, args, 2)?;
                let currency = match &args[1] {
                    Value::String(s) => s.clone(),
                    Value::Null => return Ok(Value::Null),
                    _ => {
                        return Err(QueryError::Type(
                            "FILTER_CURRENCY expects (position or inventory, string)".to_string(),
                        ));
                    }
                };
                match &args[0] {
                    Value::Inventory(inv) => {
                        let filtered: Vec<Position> = inv
                            .positions()
                            .filter(|p| p.units.currency.as_str() == currency)
                            .cloned()
                            .collect();
                        let mut new_inv = Inventory::new();
                        for pos in filtered {
                            new_inv
                                .add(pos)
                                .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                        }
                        Ok(Value::Inventory(std::sync::Arc::new(new_inv)))
                    }
                    // bean-query's `filter_currency_position`: the position
                    // itself when its units are in `currency`, else NULL.
                    Value::Position(p) => Ok(if p.units.currency.as_str() == currency {
                        Value::Position(p.clone())
                    } else {
                        Value::Null
                    }),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "FILTER_CURRENCY expects (position or inventory, string)".to_string(),
                    )),
                }
            }
            "POSSIGN" => {
                Self::require_args_count(name_upper, args, 2)?;
                let account_str = match &args[1] {
                    Value::String(s) => s.clone(),
                    Value::Null => return Ok(Value::Null),
                    _ => {
                        return Err(QueryError::Type(
                            "POSSIGN expects (number, amount, position or inventory, account_string)"
                                .to_string(),
                        ));
                    }
                };
                // Configured credit-normal set (honors `name_*` renames) —
                // beanquery flips for a renamed Income root too (L5).
                let is_credit_normal = self.account_types.is_credit_normal(&account_str);
                match &args[0] {
                    Value::Amount(a) => {
                        let mut amt = a.clone();
                        if is_credit_normal {
                            amt.number = -amt.number;
                        }
                        Ok(Value::Amount(amt))
                    }
                    Value::Number(n) => {
                        let adjusted = if is_credit_normal { -n } else { *n };
                        Ok(Value::Number(adjusted))
                    }
                    // Mirror the lazy `POSSIGN`: an integer amount is treated as
                    // a number and sign-adjusted.
                    Value::Integer(i) => {
                        let n = Decimal::from(*i);
                        let adjusted = if is_credit_normal { -n } else { n };
                        Ok(Value::Number(adjusted))
                    }
                    // bean-query takes a position and an inventory too, and
                    // negates them as `neg()` does.
                    Value::Position(p) if is_credit_normal => {
                        Ok(Value::Position(Box::new(p.neg())))
                    }
                    Value::Inventory(inv) if is_credit_normal => {
                        Self::map_inventory(inv, Position::neg)
                    }
                    Value::Position(_) | Value::Inventory(_) => Ok(args[0].clone()),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "POSSIGN expects (number, amount, position or inventory, account_string)"
                            .to_string(),
                    )),
                }
            }
            // CONVERT function - convert amounts/positions/inventories to target currency
            "CONVERT" => {
                if args.len() < 2 || args.len() > 3 {
                    return Err(QueryError::InvalidArguments(
                        "CONVERT".to_string(),
                        "expected 2 or 3 arguments: (value, currency[, date])".to_string(),
                    ));
                }

                let target_currency = match &args[1] {
                    Value::String(s) => s.clone(),
                    Value::Null => {
                        return Err(QueryError::Type(
                            concat!(
                                "CONVERT: second argument evaluated to NULL; ",
                                "expected a currency string ",
                                "(this often means an aggregate expression couldn't ",
                                "evaluate against an empty group — see issue #902)",
                            )
                            .to_string(),
                        ));
                    }
                    _ => {
                        return Err(QueryError::Type(
                            "CONVERT: second argument must be a currency string".to_string(),
                        ));
                    }
                };

                // Optional date argument
                let date: Option<rustledger_core::NaiveDate> = if args.len() == 3 {
                    match &args[2] {
                        Value::Date(d) => Some(*d),
                        // NULL date uses latest price. Deliberately not
                        // bean-query's NULL; see `is_null_in_null_out`.
                        Value::Null => None,
                        _ => {
                            return Err(QueryError::Type(
                                "CONVERT: third argument must be a date".to_string(),
                            ));
                        }
                    }
                } else {
                    None
                };

                // Convert units, through `via` (a position's cost currency)
                // where the pair itself has no price, as bean-query's
                // `convert_position` does; an amount has none (#3453).
                let convert_via = |amt: &Amount, via: Option<&str>| -> Option<Amount> {
                    self.price_db()
                        .convert_via(amt, via, &target_currency, date)
                };
                let convert_amount = |amt: &Amount| convert_via(amt, None);
                let cost_currency = |p: &Position| p.cost.as_ref().map(|c| c.currency.clone());

                match &args[0] {
                    Value::Position(p) => {
                        if p.units.currency == target_currency {
                            Ok(Value::Amount(p.units.clone()))
                        } else if let Some(converted) =
                            convert_via(&p.units, cost_currency(p).as_deref())
                        {
                            Ok(Value::Amount(converted))
                        } else {
                            Ok(Value::Amount(p.units.clone()))
                        }
                    }
                    Value::Amount(a) => {
                        if a.currency == target_currency {
                            Ok(Value::Amount(a.clone()))
                        } else if let Some(converted) = convert_amount(a) {
                            Ok(Value::Amount(converted))
                        } else {
                            Ok(Value::Amount(a.clone()))
                        }
                    }
                    Value::Inventory(inv) => {
                        // Convert each position, keeping originals when no conversion available
                        // (matches Python beancount behavior)
                        let mut result = Inventory::default();
                        for pos in inv.positions() {
                            if pos.units.currency == target_currency {
                                result
                                    .add(Position::simple(pos.units.clone()))
                                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                            } else if let Some(converted) =
                                convert_via(&pos.units, cost_currency(pos).as_deref())
                            {
                                result
                                    .add(Position::simple(converted))
                                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                            } else {
                                // No conversion available - keep original (Python beancount behavior)
                                result
                                    .add(Position::simple(pos.units.clone()))
                                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                            }
                        }
                        // Always an inventory, as bean-query's `convert(inventory,
                        // str)` is and as `function_type` types it: one position
                        // in the target currency is not collapsed to an amount,
                        // and an empty inventory stays empty (an empty cell, as
                        // bean-query prints it), not `0 <currency>` (#3622). The
                        // `0 <currency>` came with #586, for a downstream tool
                        // that read a currency from every cell of the column; the
                        // NULL half of that change was undone by #3247.
                        Ok(Value::Inventory(std::sync::Arc::new(result)))
                    }
                    Value::Number(n) => Ok(Value::Amount(Amount::new(*n, &target_currency))),
                    Value::String(s) => {
                        // String input is a rustledger extension (issue #1179),
                        // not present in Python beancount. Lets users write
                        // ad-hoc currency conversions like
                        // `SELECT CONVERT('100 USD', 'EUR')` without anchoring
                        // them to a posting. Strict parser (see
                        // `Amount::from_str`): malformed input surfaces as a
                        // typed `QueryError` rather than a silent zero or a
                        // panic.
                        let amt: Amount = s.parse().map_err(|e| {
                            QueryError::Type(format!(
                                "CONVERT: first argument {e} (e.g. \"100 USD\")"
                            ))
                        })?;
                        if amt.currency == target_currency {
                            Ok(Value::Amount(amt))
                        } else if let Some(converted) = convert_amount(&amt) {
                            Ok(Value::Amount(converted))
                        } else {
                            // Match the `Value::Amount` arm: no price available
                            // → return original unchanged.
                            Ok(Value::Amount(amt))
                        }
                    }
                    // NULL in, NULL out, as bean-query's function wrapper
                    // returns None for a None argument. This was `0 <currency>`
                    // (Q-12), which made a missing value read as a zero one.
                    // An EMPTY inventory still converts to zero (#586, above).
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "CONVERT expects a position, amount, inventory, number, or amount-string"
                            .to_string(),
                    )),
                }
            }
            // Type casting functions - use shared helpers
            "STR" => {
                Self::require_args_count(name_upper, args, 1)?;
                Self::value_to_str(&args[0])
            }
            "REPR" => {
                Self::require_args_count(name_upper, args, 1)?;
                Ok(Self::value_to_repr(&args[0]))
            }
            "INT" => {
                Self::require_args_count(name_upper, args, 1)?;
                Self::value_to_int(&args[0])
            }
            "DECIMAL" => {
                Self::require_args_count(name_upper, args, 1)?;
                Self::value_to_decimal(&args[0])
            }
            "BOOL" => {
                Self::require_args_count(name_upper, args, 1)?;
                Self::value_to_bool(&args[0])
            }
            // Date functions for wrapping aggregates: QUARTER(MAX(date))
            "QUARTER" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    // beanquery returns a `YYYY-Qn` string, not an integer.
                    // Through the canonical, like `DATE_TRUNC('QUARTER', …)`
                    // and `DATE_PART('QUARTER', …)`. This was the last inline
                    // copy of the formula: a configurable fiscal-year quarter
                    // offset would have moved those two and left this one
                    // labeling each bucket a quarter off from the rows beside
                    // it, with no test failing.
                    Value::Date(d) => Ok(Value::String(format!(
                        "{:04}-Q{}",
                        d.year(),
                        rustledger_core::quarter_index0(u32::from(d.month().unsigned_abs())) + 1
                    ))),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("QUARTER expects a date".to_string())),
                }
            }
            "WEEKDAY" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Date(d) => Ok(Value::String(
                        functions::weekday_abbrev(d.weekday().to_monday_zero_offset() as u32)
                            .to_string(),
                    )),
                    _ => Err(QueryError::Type("WEEKDAY expects a date".to_string())),
                }
            }
            "YMONTH" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Date(d) => {
                        Ok(Value::String(format!("{:04}-{:02}", d.year(), d.month())))
                    }
                    _ => Err(QueryError::Type("YMONTH expects a date".to_string())),
                }
            }
            // String functions for wrapping aggregates
            "SUBSTR" | "SUBSTRING" => {
                if args.len() < 2 || args.len() > 3 {
                    return Err(QueryError::InvalidArguments(
                        name_upper.to_string(),
                        "expected 2 or 3 arguments".to_string(),
                    ));
                }
                // Python slice semantics s[start:end] — see `py_slice` /
                // `eval_substr`. arg3 is the END index, not a length.
                match (&args[0], &args[1], args.get(2)) {
                    (Value::String(s), Value::Integer(start), None) => Ok(Value::String(
                        functions::string::py_slice(&s.chars().collect::<Vec<_>>(), *start, None),
                    )),
                    (Value::String(s), Value::Integer(start), Some(Value::Integer(end))) => {
                        Ok(Value::String(functions::string::py_slice(
                            &s.chars().collect::<Vec<_>>(),
                            *start,
                            Some(*end),
                        )))
                    }
                    _ => Err(QueryError::Type(
                        "SUBSTR expects (string, int, [int])".to_string(),
                    )),
                }
            }
            "STARTSWITH" => {
                Self::require_args_count(name_upper, args, 2)?;
                match (&args[0], &args[1]) {
                    (Value::String(s), Value::String(prefix)) => {
                        Ok(Value::Boolean(s.starts_with(prefix.as_str())))
                    }
                    _ => Err(QueryError::Type(
                        "STARTSWITH expects two strings".to_string(),
                    )),
                }
            }
            "ENDSWITH" => {
                Self::require_args_count(name_upper, args, 2)?;
                match (&args[0], &args[1]) {
                    (Value::String(s), Value::String(suffix)) => {
                        Ok(Value::Boolean(s.ends_with(suffix.as_str())))
                    }
                    _ => Err(QueryError::Type("ENDSWITH expects two strings".to_string())),
                }
            }
            "MAXWIDTH" => Self::maxwidth_on_values(args),
            // Account function used in GROUP BY
            "ACCOUNT_DEPTH" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(s) => Ok(Value::Integer(s.matches(':').count() as i64 + 1)),
                    _ => Err(QueryError::Type(
                        "ACCOUNT_DEPTH expects an account string".to_string(),
                    )),
                }
            }
            // Position/amount getters
            // `getitem(container, key[, default])`: bean-query's `GetItem2`
            // and `GetItem3`. The default stands in for a missing key only
            // (#2699); see `getitem_entry`.
            "GETITEM" | "GET" => {
                if !(2..=3).contains(&args.len()) {
                    return Err(QueryError::InvalidArguments(
                        name_upper.to_string(),
                        format!("expected 2 or 3 argument(s), got {}", args.len()),
                    ));
                }
                match (&args[0], &args[1]) {
                    // A NULL container is NULL whatever the key and default,
                    // as bean-query's `GetItem3` returns None before it
                    // reads the key (#2820 review). First, so the NULL-key
                    // arm below cannot hand back the default for it.
                    (Value::Null, _) => Ok(Value::Null),
                    // Container lookups delegate to the CANONICAL
                    // `getitem_entry`, shared with `[...]` subscript
                    // expressions so the two spellings cannot drift
                    // (#1800 review).
                    (container, Value::String(key)) => Ok(Self::getitem_entry(container, key)?
                        .unwrap_or_else(|| args.get(2).cloned().unwrap_or(Value::Null))),
                    // A NULL key finds nothing, so the default stands in, as in
                    // bean-query; with no default it is NULL (#2820).
                    (_, Value::Null) if args.len() == 3 => Ok(args[2].clone()),
                    _ => Err(QueryError::Type(
                        "GETITEM expects (inventory, string), (metadata, string), or (object, string)"
                            .to_string(),
                    )),
                }
            }
            "WEIGHT" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Position(p) => {
                        if let Some(cost) = &p.cost {
                            // `units x per-unit`, normalized (#1963).
                            //
                            // This CANNOT call `rustledger_booking::posting_weight`
                            // like the `weight` COLUMN does: that takes a
                            // `Posting`, whose `CostSpec` still carries the
                            // preserved total for `Total`/`PerUnitFromTotal`,
                            // while a `Position`'s cost is already resolved to a
                            // per-unit `Decimal`. The total is gone by the time
                            // this function sees it, and `evaluate_function_on_values`
                            // receives only `Value`s — no posting to recover it from.
                            //
                            // Recomputing therefore reintroduces exactly the
                            // division-then-multiplication the canonical exists to
                            // avoid (#1106/#1113). `3 HOOL {{100.00 USD}}` resolves
                            // to a per-unit of 33.333..., and multiplying back gave
                            // `100.00000000000000000000000000` where the column
                            // gives `100.00` — the same value with 26 digits of
                            // scale invented by the multiplication.
                            //
                            // The mitigation is deliberately narrow. Normalizing
                            // unconditionally was tried first and is WORSE: it also
                            // strips MEANINGFUL trailing zeros, turning the ordinary
                            // `2 HOOL {5.25 USD}` weight from `10.50` into `10.5`
                            // and regressing the common case to paper over the rare
                            // one. So the strip applies only when the scale is
                            // already past anything a cost is plausibly WRITTEN
                            // with. That is a heuristic, not an invariant:
                            // `rust_decimal` accepts literals out to 28 places, so
                            // a user could author a 13-place cost and see its
                            // weight normalized. No real currency is quoted that
                            // finely, and the alternative — touching every weight —
                            // is the regression described above.
                            //
                            // It does NOT recover the original scale: this yields
                            // `100` where the column yields `100.00`. For
                            // `WEIGHT(position)` that no longer matters — #1966
                            // routes the position COLUMN to the canonical on the
                            // lazy path, where the `Posting` is still in hand, so
                            // it gets the column's exact `100.00`. This arm is
                            // now reached only by arguments the canonical cannot
                            // serve: an `Inventory` from `SUM(position)`, or a
                            // `Position` built by an expression. Neither carries
                            // a price, so the price rung of the weight ladder is
                            // genuinely unavailable here and cost-or-units is the
                            // best answer possible.
                            //
                            // `WEIGHT()` is a rustledger extension — beanquery has
                            // no `weight(position)` function — so there is no
                            // reference implementation to match here, only the
                            // column to stay consistent with.
                            Ok(Value::Amount(position_cost_total(&p.units, cost)?))
                        } else {
                            Ok(Value::Amount(p.units.clone()))
                        }
                    }
                    Value::Amount(a) => Ok(Value::Amount(a.clone())),
                    // An inventory carries no prices, so its weight is what
                    // its lots cost: `at_cost`, which reads each lot's EXACT
                    // total where the inventory keeps one (#2425), as
                    // `COST()` does. Re-deriving `units × per-unit` here
                    // multiplied a rounded per-unit cost back up: `3 HOOL
                    // {{100.00 USD}}` weighed `99.99999999999999999999999999`
                    // once the per-unit became beancount's 28-significant-digit
                    // `33.33333333333333333333333333` (#2652), and only rounded
                    // back to 100 by luck before.
                    Value::Inventory(inv) => Ok(Value::Inventory(std::sync::Arc::new(
                        inv.at_cost()
                            .map_err(|e| QueryError::Evaluation(e.to_string()))?,
                    ))),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "WEIGHT expects a position, amount, or inventory".to_string(),
                    )),
                }
            }
            "DATE" => Self::date_construct_on_values(args),
            "DATE_ADD" => Self::date_add_on_values(args),
            "DATE_TRUNC" => Self::date_trunc_on_values(args),
            "DATE_PART" => Self::date_part_on_values(args),
            "PARSE_DATE" => Self::parse_date_on_values(args),
            "DATE_BIN" => Self::date_bin_on_values(args),
            "INTERVAL" => Self::interval_on_values(args),
            // Date: DATE_DIFF for wrapping aggregates like DATE_DIFF(MAX(date), MIN(date))
            "DATE_DIFF" => {
                Self::require_args_count(name_upper, args, 2)?;
                match (&args[0], &args[1]) {
                    (Value::Date(d1), Value::Date(d2)) => Ok(Value::Integer(i64::from(
                        d1.since(*d2).unwrap_or_default().get_days(),
                    ))),
                    _ => Err(QueryError::Type("DATE_DIFF expects two dates".to_string())),
                }
            }
            // String: regex functions for wrapping aggregates. Each reads
            // its pattern as bean-query's `re` call does (#2656): `grep` and
            // `grepn` are `re.search`, case-sensitive; `subst` is `re.sub`,
            // with Python's replacement syntax (`\1`, `\g<name>`; `$1` is
            // literal text). A NULL argument gives NULL, as bean-query's
            // functions do.
            "GREP" => {
                Self::require_args_count(name_upper, args, 2)?;
                match (&args[0], &args[1]) {
                    (Value::String(pattern), Value::String(s)) => {
                        let re = self.python_regex(pattern, RegexMode::Search)?;
                        match re.find(s).map_err(|e| word_boundary_error(pattern, &e))? {
                            Some(m) => Ok(Value::String(m.as_str().to_string())),
                            None => Ok(Value::Null),
                        }
                    }
                    // Null args → Null (e.g., narration is Null for non-transaction entries)
                    (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
                    _ => Err(QueryError::Type("GREP expects two strings".to_string())),
                }
            }
            "GREPN" => {
                Self::require_args_count(name_upper, args, 3)?;
                // An integer only, as bean-query's `grepn(str, str, int)`: a
                // decimal was truncated to a group number (#3606).
                let n = match &args[2] {
                    Value::Integer(i) => Some(*i),
                    _ => {
                        return Err(QueryError::Type(
                            "GREPN: third argument must be an integer".to_string(),
                        ));
                    }
                };
                match (&args[0], &args[1]) {
                    (Value::String(pattern), Value::String(s)) => {
                        let re = self.python_regex(pattern, RegexMode::Search)?;
                        // Python's `match.group(n)` refuses a group the
                        // pattern does not have, negative included, where
                        // this answered NULL (or group 0 for a negative n).
                        let Some(n) = n
                            .and_then(|n| usize::try_from(n).ok())
                            .filter(|&n| n < re.captures_len())
                        else {
                            return Err(QueryError::Evaluation(format!(
                                "GREPN: no such group {} in '{pattern}'",
                                n.map_or_else(|| "out of range".to_string(), |n| n.to_string())
                            )));
                        };
                        match re
                            .captures(s)
                            .map_err(|e| word_boundary_error(pattern, &e))?
                        {
                            Some(caps) => match caps.get(n) {
                                Some(m) => Ok(Value::String(m.as_str().to_string())),
                                None => Ok(Value::Null),
                            },
                            None => Ok(Value::Null),
                        }
                    }
                    (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "GREPN expects (pattern, string, int)".to_string(),
                    )),
                }
            }
            "SUBST" => {
                Self::require_args_count(name_upper, args, 3)?;
                match (&args[0], &args[1], &args[2]) {
                    (Value::String(pattern), Value::String(replacement), Value::String(s)) => {
                        let sub = self.python_sub(pattern, replacement)?;
                        let (re, template) = &*sub;
                        Ok(Value::String(
                            re.replace_all(s, template.as_str())
                                .map_err(|e| word_boundary_error(pattern, &e))?
                                .into_owned(),
                        ))
                    }
                    (Value::Null, _, _) | (_, Value::Null, _) | (_, _, Value::Null) => {
                        Ok(Value::Null)
                    }
                    _ => Err(QueryError::Type(
                        "SUBST expects (pattern, replacement, string)".to_string(),
                    )),
                }
            }
            "SPLITCOMP" => {
                Self::require_args_count(name_upper, args, 3)?;
                // An integer only, as bean-query's `splitcomp(str, str, int)`:
                // a decimal was truncated to an index, `1.9` read part 1
                // (#3606).
                let n = match &args[2] {
                    Value::Integer(i) => *i,
                    _ => {
                        return Err(QueryError::Type(
                            "SPLITCOMP: third argument must be an integer".to_string(),
                        ));
                    }
                };
                match (&args[0], &args[1]) {
                    (Value::String(s), Value::String(delim)) => {
                        let parts: Vec<&str> = s.split(delim.as_str()).collect();
                        // bean-query indexes a Python list, so a negative
                        // index counts from the end: -1 is the last part. It
                        // was clamped to 0 and gave the first part instead.
                        let index = if n < 0 {
                            usize::try_from(n.unsigned_abs())
                                .ok()
                                .and_then(|back| parts.len().checked_sub(back))
                        } else {
                            usize::try_from(n).ok()
                        };
                        match index.and_then(|i| parts.get(i)) {
                            Some(part) => Ok(Value::String((*part).to_string())),
                            None => Ok(Value::Null),
                        }
                    }
                    _ => Err(QueryError::Type(
                        "SPLITCOMP expects (string, delimiter, int)".to_string(),
                    )),
                }
            }
            "JOINSTR" => {
                // Mirror the former lazy `eval_joinstr`: require >=1 argument
                // (any number of them, `joinstr(any, ...)` in `FUNCTIONS`,
                // compatibility.md Q-40), SKIP nulls, and stringify every
                // other non-String/Set arg via `value_to_string`. The parts
                // join with a bare `,`, as bean-query's `','.join(values)`
                // does (#3598): `a,b`. A set's
                // elements are in sorted order, as its cell is, where
                // bean-query's are in the set's hash order, which changes from
                // run to run; several arguments are an rledger
                // extension (bean-query takes one set) and join the same way.
                if args.is_empty() {
                    return Err(QueryError::InvalidArguments(
                        "JOINSTR".to_string(),
                        "expected at least 1 argument".to_string(),
                    ));
                }
                let mut parts = Vec::new();
                for v in args {
                    match v {
                        Value::String(s) => parts.push(s.clone()),
                        Value::StringSet(ss) => {
                            let mut sorted: Vec<&String> = ss.iter().collect();
                            sorted.sort_unstable();
                            parts.extend(sorted.into_iter().cloned());
                        }
                        // A list (`other_accounts`, `open.currencies`) joins
                        // in its own order, as Python's join of a list does.
                        // bean-query's `joinstr` takes no `list`, so of
                        // `open.currencies` this is the Q-40 extension (#3609).
                        Value::StringList(ss) | Value::List(ss) => parts.extend(ss.iter().cloned()),
                        Value::Null => {}
                        other => parts.push(Self::value_to_string(other)),
                    }
                }
                Ok(Value::String(parts.join(",")))
            }
            // Account metadata functions — look up open/close info
            "OPEN_DATE" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(account) => Ok(self
                        .account_info
                        .get(account.as_str())
                        .and_then(|info| info.open_date)
                        .map_or(Value::Null, Value::Date)),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "OPEN_DATE expects an account string".to_string(),
                    )),
                }
            }
            "CLOSE_DATE" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(account) => Ok(self
                        .account_info
                        .get(account.as_str())
                        .and_then(|info| info.close_date)
                        .map_or(Value::Null, Value::Date)),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "CLOSE_DATE expects an account string".to_string(),
                    )),
                }
            }
            "OPEN_META" => {
                Self::require_args_count(name_upper, args, 2)?;
                match (&args[0], &args[1]) {
                    (Value::String(account), Value::String(key)) => Ok(self
                        .account_info
                        .get(account.as_str())
                        .and_then(|info| info.open_meta.get(key))
                        .map_or(Value::Null, |mv| Self::meta_value_to_value(Some(mv)))),
                    (Value::Null, _) | (_, Value::Null) => Ok(Value::Null),
                    _ => Err(QueryError::Type(
                        "OPEN_META expects (account_string, key_string)".to_string(),
                    )),
                }
            }
            // Metadata access — returns Null in evaluate_function_on_values
            // because metadata is accessed via row context in eval_meta_on_table_row.
            // This branch handles edge cases where META is called outside table context.
            "META" | "ENTRY_META" | "ANY_META" | "POSTING_META" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::String(_) | Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type(format!(
                        "{name_upper}: argument must be a string key"
                    ))),
                }
            }
            // The currency of an amount. bean-query types this strictly as
            // `commodity(Amount) -> str` and rejects a position, so
            // `commodity(position)` is an error on both sides; the idiomatic
            // spellings are `commodity(units(position))` and
            // `commodity(cost(position))`, both of which yield an Amount.
            "COMMODITY" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Amount(amount) => Ok(Value::String(amount.currency.to_string())),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("COMMODITY expects an amount".to_string())),
                }
            }
            // `CURRENCY_META` is beanquery's own alias for `COMMODITY_META`;
            // both resolve against the `commodity` directive. One argument
            // returns the whole metadata map, two return a single key, so a
            // ledger with no matching directive yields Null either way.
            "COMMODITY_META" | "CURRENCY_META" => {
                if args.is_empty() || args.len() > 2 {
                    return Err(QueryError::InvalidArguments(
                        name_upper.to_string(),
                        "expected 1 or 2 arguments".to_string(),
                    ));
                }
                let Value::String(currency) = &args[0] else {
                    return match &args[0] {
                        Value::Null => Ok(Value::Null),
                        _ => Err(QueryError::Type(format!(
                            "{name_upper} expects a currency string"
                        ))),
                    };
                };
                // The key's type is checked before the lookup: a key that is
                // no string was NULL for a currency with no metadata, and an
                // error only for one with some (#3606).
                let key = match args.get(1) {
                    None => None,
                    Some(Value::String(key)) => Some(key.as_str()),
                    Some(Value::Null) => return Ok(Value::Null),
                    Some(_) => {
                        return Err(QueryError::Type(format!(
                            "{name_upper}: key must be a string"
                        )));
                    }
                };
                let Some(meta) = self.commodity_meta.get(currency.as_str()) else {
                    return Ok(Value::Null);
                };
                match key {
                    None => Ok(Value::Metadata(Box::new(meta.clone()))),
                    Some(key) => Ok(Self::meta_value_to_value(meta.get(key))),
                }
            }
            // First element of a string set, in sorted order, that a regex
            // matches from its start (see below).
            "FINDFIRST" => {
                Self::require_args_count(name_upper, args, 2)?;
                let (Value::String(pattern), haystack) = (&args[0], &args[1]) else {
                    return match (&args[0], &args[1]) {
                        (Value::Null, _) => Ok(Value::Null),
                        _ => Err(QueryError::Type(
                            "FINDFIRST expects (regex_string, string_set)".to_string(),
                        )),
                    };
                };
                // Borrowed scan: only the matching element is cloned, so a hit
                // on the first tag does not copy the whole set.
                let candidates: &[String] = match haystack {
                    // A set only, as bean-query's `findfirst(str, set)`: a
                    // string was searched as a set of one, which `narration ~
                    // 'Sal'` already does (#3606).
                    Value::StringSet(items) | Value::StringList(items) => items,
                    Value::Null => return Ok(Value::Null),
                    _ => {
                        return Err(QueryError::Type(
                            "FINDFIRST expects a string set as its second argument".to_string(),
                        ));
                    }
                };
                // bean-query: the first of `sorted(values)` that
                // `re.match(pattern, value)` matches: anchored at the start,
                // case-sensitive, in sorted order (#2656). This searched
                // anywhere, ignoring case, in the set's stored order.
                let regex = self.python_regex(pattern, RegexMode::Match)?;
                let mut sorted: Vec<&String> = candidates.iter().collect();
                sorted.sort_unstable();
                // Each tried in turn, as Python tries them: an element after
                // the first match is never matched, so it cannot be refused.
                for candidate in sorted {
                    if regex
                        .is_match(candidate)
                        .map_err(|e| word_boundary_error(pattern, &e))?
                    {
                        return Ok(Value::String(candidate.clone()));
                    }
                }
                Ok(Value::Null)
            }
            // Truncate a date to the first of its month. beanquery returns a
            // date here, not a string, so `yearmonth(date)` stays orderable
            // and comparable against other dates.
            "YEARMONTH" => {
                Self::require_args_count(name_upper, args, 1)?;
                match &args[0] {
                    Value::Date(date) => Ok(Value::Date(
                        rustledger_core::CalendarPeriod::Month.start_of(*date),
                    )),
                    Value::Null => Ok(Value::Null),
                    _ => Err(QueryError::Type("YEARMONTH expects a date".to_string())),
                }
            }
            // Aggregate functions return Null when evaluated on a single row
            "SUM" | "COUNT" | "MIN" | "MAX" | "FIRST" | "LAST" | "AVG" => Ok(Value::Null),
            _ => Err(QueryError::UnknownFunction(name.to_string())),
        }
    }

    /// `position` with the absolute value of its units, cost kept.
    fn position_abs(position: &Position) -> Position {
        Position {
            units: position.units.abs(),
            cost: position.cost.clone(),
        }
    }

    /// An inventory of `f` applied to each of `inv`'s positions, as
    /// beancount's `Inventory.__neg__` / `__abs__` build one: position by
    /// position, each keeping its cost.
    ///
    /// The result is built with [`Inventory::add`], so a lot's exact `{{T}}`
    /// total (#2425) is not carried over; `units × per-unit` stands in for it,
    /// as it does after [`Inventory::merge`].
    /// `-position` with Python's sign rule for zero units (`negate_python`),
    /// as beancount's `Position.__neg__` negates a `Decimal`: the units of a
    /// zero position stay `0.00`, not `-0.00` (#3626). The cost is kept.
    fn neg_position(p: &Position) -> Position {
        let mut negated = p.neg();
        negated.units.number = rustledger_core::negate_python(p.units.number);
        negated
    }

    fn map_inventory(
        inv: &Inventory,
        f: impl Fn(&Position) -> Position,
    ) -> Result<Value, QueryError> {
        Inventory::try_from_positions(inv.positions().filter(|p| !p.is_empty()).map(f))
            .map(|result| Value::Inventory(std::sync::Arc::new(result)))
            .map_err(|e| QueryError::Evaluation(e.to_string()))
    }

    /// Convert a `Metadata` map to a `Value::Object` for table storage.
    fn metadata_to_value(meta: &rustledger_core::Metadata) -> Value {
        // An empty map, NOT Null. bean-query returns `{}` for a directive
        // with no metadata and renders Null as an empty CSV field, so the
        // two are distinguishable there: `meta IS NULL` is false where we
        // used to make it true (#2162).
        // Alphabetical, deliberately NOT bean-query's order. bean-query emits
        // `filename`/`lineno` first and then the user's keys in declaration
        // order; we cannot reproduce either half. `Metadata` is an
        // `FxHashMap`, so declaration order is already lost at parse time,
        // and `Value::Object` is a `BTreeMap`, so the query layer cannot
        // impose an order even if it knew one. Matching would mean an
        // order-preserving map in `rustledger-core`: a new dependency
        // (`indexmap` is not one today) and a changed rkyv layout, since
        // `Metadata` is part of the archived cache payload and rkyv is a
        // default feature -- so a `CACHE_VERSION` bump too. All to change the
        // order keys print in. Measured and declined in #2168.
        //
        // `meta.hash` is NOT at risk, contrary to an earlier draft of this
        // comment: `rustledger-ffi-wasi::hash` sorts the keys itself before
        // hashing, so the digest is already independent of the order the
        // map was built in.
        //
        // The sort also keeps `SELECT meta` independent of the order the
        // map was built in, as `#prices` once sorted by currency because
        // the price database's map had no order of its own (#2163, until
        // #3493 built it from the directives).
        Value::Object(Box::new(Self::metadata_map(meta)))
    }

    /// The entries of [`Self::metadata_to_value`]'s object, for a value that
    /// holds them another way ([`Value::TableMeta`]).
    fn metadata_map(meta: &rustledger_core::Metadata) -> std::collections::BTreeMap<String, Value> {
        meta.iter()
            .map(|(k, v)| (k.to_string(), Self::meta_value_to_value(Some(v))))
            .collect()
    }

    /// Whether `name` called with `arity` arguments gives NULL when any
    /// argument is NULL, before its own type checks run.
    ///
    /// bean-query's `@function` wrapper returns `None` as soon as any argument
    /// is `None`, so one NULL row (a missing payee, an open account's close
    /// date) reads as a blank instead of failing the whole query. These are
    /// the functions that raised a type error on NULL instead (#2820); the
    /// rest already pass NULL through in their own arms. Only valid arities
    /// are listed, so a wrong argument count is still reported as one.
    /// Deliberately kept, where bean-query gives NULL: `CONVERT` and `VALUE`
    /// refuse a NULL target currency (#902), and a NULL date in `convert` or
    /// `getprice` means the latest price. A NULL first argument of `CONVERT`,
    /// and the argument of `EMPTY`, give NULL in their own arms.
    fn is_null_in_null_out(name: &str, arity: usize) -> bool {
        match name {
            "WEEKDAY" | "YMONTH" | "ACCOUNT_DEPTH" => arity == 1,
            "MAXWIDTH" | "STARTSWITH" | "ENDSWITH" | "DATE_ADD" | "DATE_DIFF" | "DATE_PART"
            | "DATE_TRUNC" | "ROOT" | "POSSIGN" | "GETITEM" | "GET" => arity == 2,
            "SPLITCOMP" | "GREPN" | "DATE_BIN" => arity == 3,
            // bean-query's `joinstr` takes one set; rledger's also joins several
            // values, skipping NULLs among them.
            "JOINSTR" => arity == 1,
            "SUBSTR" | "SUBSTRING" => arity == 2 || arity == 3,
            "DATE" => arity == 1 || arity == 3,
            "ROUND" | "INTERVAL" | "PARSE_DATE" => arity == 1 || arity == 2,
            _ => false,
        }
    }

    /// The positions an inventory actually holds: its non-empty ones, as
    /// [`Inventory::is_empty`] counts them.
    pub(super) fn held_positions(inv: &Inventory) -> impl Iterator<Item = &Position> + '_ {
        inv.positions().filter(|p| !p.is_empty())
    }

    /// Helper to require a specific number of arguments (for pre-evaluated args).
    fn require_args_count(name: &str, args: &[Value], expected: usize) -> Result<(), QueryError> {
        if args.len() != expected {
            return Err(QueryError::InvalidArguments(
                name.to_string(),
                format!("expected {} argument(s), got {}", expected, args.len()),
            ));
        }
        Ok(())
    }

    /// Helper to require a specific number of arguments.
    fn require_args(name: &str, func: &FunctionCall, expected: usize) -> Result<(), QueryError> {
        if func.args.len() != expected {
            return Err(QueryError::InvalidArguments(
                name.to_string(),
                format!("expected {expected} argument(s)"),
            ));
        }
        Ok(())
    }

    /// Convert a value to its market value.
    ///
    /// Shared `VALUE()` implementation used by both expression evaluation and
    /// the aggregate/subquery path in `evaluate_function_on_values`.
    ///
    /// # Arguments
    /// * `val` - The value to convert (`Position`, `Amount`, `Inventory`, or `Null`).
    /// * `explicit_currency` - Optional explicit target currency. When `None`,
    ///   the currency is inferred from the position's cost basis (Python
    ///   beancount compatibility) or falls back to the executor's
    ///   `target_currency` setting.
    /// * `at_date` - Optional valuation date. When `Some`, prices are looked up
    ///   with "on or before" semantics via [`crate::price::PriceDatabase::convert`];
    ///   when `None`, the latest available price is used via
    ///   [`crate::price::PriceDatabase::convert_latest`] (matches Python's
    ///   `value(position)` with `date=None`, which may use a future-dated price).
    ///
    /// # Returns
    /// - `Value::Amount` when conversion succeeds, or when the input is a
    ///   single `Position`/`Amount` that can't be priced (raw units returned).
    /// - `Value::Inventory` for an `Inventory` in the one-argument form: each
    ///   position valued on its own, as Python beancount's
    ///   `inventory.reduce(get_value, ...)` does (its own cost currency, else
    ///   the executor's `target_currency`, else left as its units), so an
    ///   inventory holding lots at a USD cost and lots at an EUR cost values
    ///   to USD and EUR, and a position with no price keeps its units (#2826).
    /// - `Value::Amount` for an `Inventory` in the two-argument form, summed
    ///   in the explicit currency. A position that cannot be priced there is
    ///   left out of that sum. This form is rledger's own: bean-query 0.2.0
    ///   has no `value(inventory, str)` ("no function matches"). Its
    ///   counterpart there, `convert(inventory, currency)`, keeps such a
    ///   position as its units, and so does rledger's `convert` (#3234).
    /// - `Value::Null` when the input is null.
    pub(crate) fn convert_to_market_value(
        &self,
        val: &Value,
        explicit_currency: Option<&str>,
        at_date: Option<NaiveDate>,
    ) -> Result<Value, QueryError> {
        // Column-type stability (#1701): the one-argument form infers the
        // target currency PER ROW (cost currency, else executor default), so
        // an Amount-vs-Inventory return that depends on the row's data makes
        // the column type unstable — the FFI layer declares the type from one
        // row and other rows then contradict it. The rule:
        //   - explicit currency (two-arg form): target is constant across the
        //     query -> Amount for every row (existing behavior, stable);
        //   - one-arg form over an Inventory: ALWAYS return an Inventory
        //     (beanquery parity: value(inventory) is inventory-typed), whether
        //     or not a target currency could be inferred for this row.
        let inventory_stays_inventory = explicit_currency.is_none();
        // One argument over an inventory: each position is valued on its own
        // terms, as beanquery's `inv.reduce(get_value)` values them. Inferring
        // one target from the first lot's cost currency put an EUR lot (and
        // an EUR cash position) into USD, and summed lots in two cost
        // currencies as one (#2826).
        if inventory_stays_inventory && let Value::Inventory(inv) = val {
            let mut out = rustledger_core::Inventory::new();
            for pos in inv.positions() {
                let units = match self.convert_to_market_value(
                    &Value::Position(Box::new(pos.clone())),
                    None,
                    at_date,
                )? {
                    Value::Amount(amount) => amount,
                    _ => pos.units.clone(),
                };
                out.add(rustledger_core::Position::simple(units))
                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
            }
            return Ok(Value::Inventory(std::sync::Arc::new(out)));
        }
        // Determine target currency:
        // 1. Explicit argument takes precedence
        // 2. Infer from position's cost currency (beancount compatibility)
        // 3. Fall back to executor's target_currency setting
        let target_currency = if let Some(currency) = explicit_currency {
            currency.to_string()
        } else {
            // Try to infer from cost currency
            let inferred = match val {
                Value::Position(p) => p.cost.as_ref().map(|c| c.currency.to_string()),
                Value::Inventory(inv) => inv
                    .positions()
                    .find_map(|p| p.cost.as_ref().map(|c| c.currency.to_string())),
                _ => None,
            };

            match inferred.or_else(|| self.target_currency.clone()) {
                Some(c) => c,
                None => {
                    // No currency can be determined — return value as-is
                    // (matches Python beancount behavior for positions without cost).
                    // Note: `at_date` is ignored here because there is nothing to
                    // convert without a target currency.
                    return match val {
                        Value::Position(p) => Ok(Value::Amount(p.units.clone())),
                        Value::Amount(a) => Ok(Value::Amount(a.clone())),
                        Value::Inventory(inv) => Ok(Value::Inventory(inv.clone())),
                        Value::Null => Ok(Value::Null),
                        _ => Err(QueryError::Type(
                            "VALUE expects a position, amount, or inventory".to_string(),
                        )),
                    };
                }
            }
        };

        // Price lookup matches Python beancount's semantics:
        // - When `at_date` is None, use the latest price (which may be future-dated).
        // - When `at_date` is Some, use the most recent price on or before that date;
        //   if no such price exists, the conversion silently returns the raw units.
        //
        // A position converts through its cost currency where the pair itself
        // has no price, as `convert(position, …)` does (#3453). In the
        // one-argument form that IS the target, so only the pair is read, as
        // in bean-query's `get_value`.
        let convert_one = |amount: &Amount, via: Option<&str>| -> Option<Amount> {
            self.price_db()
                .convert_via(amount, via, &target_currency, at_date)
        };
        let cost_currency =
            |p: &rustledger_core::Position| p.cost.as_ref().map(|c| c.currency.clone());

        match val {
            Value::Position(p) => {
                if p.units.currency == target_currency {
                    Ok(Value::Amount(p.units.clone()))
                } else if let Some(converted) = convert_one(&p.units, cost_currency(p).as_deref()) {
                    Ok(Value::Amount(converted))
                } else {
                    Ok(Value::Amount(p.units.clone()))
                }
            }
            Value::Amount(a) => {
                if a.currency == target_currency {
                    Ok(Value::Amount(a.clone()))
                } else if let Some(converted) = convert_one(a, None) {
                    Ok(Value::Amount(converted))
                } else {
                    Ok(Value::Amount(a.clone()))
                }
            }
            Value::Inventory(inv) => {
                // The one-argument form returned above, position by position.
                // Two-arg form: collapse to a single Amount in the explicit
                // target currency (#1701). Positions with no available price
                // are left out of the total. bean-query has no such form of
                // `value`; `convert(inventory, currency)`, which keeps them as
                // their units in both tools, is the one to compare (#3234).
                let mut total = Decimal::ZERO;
                for pos in inv.positions() {
                    if pos.units.currency == target_currency {
                        total += pos.units.number;
                    } else if let Some(converted) =
                        convert_one(&pos.units, cost_currency(pos).as_deref())
                    {
                        total += converted.number;
                    }
                }
                Ok(Value::Amount(Amount::new(total, &target_currency)))
            }
            Value::Null => Ok(Value::Null),
            _ => Err(QueryError::Type(
                "VALUE expects a position, amount, or inventory".to_string(),
            )),
        }
    }

    /// Check if an expression is a window function.
    pub(super) const fn is_window_expr(expr: &Expr) -> bool {
        matches!(expr, Expr::Window(_))
    }

    /// Resolve column names from targets.
    fn resolve_column_names(&self, targets: &[Target]) -> Result<Vec<String>, QueryError> {
        let mut names = Vec::new();
        for target in targets {
            if matches!(target.expr, Expr::Wildcard) {
                // Check wildcard BEFORE alias to catch `SELECT * AS alias` edge case
                if target.alias.is_some() {
                    return Err(QueryError::Evaluation(
                        "Cannot alias wildcard (*) - it expands to multiple columns".to_string(),
                    ));
                }
                // Expand wildcard using shared constant (must match evaluate_row expansion)
                names.extend(WILDCARD_COLUMNS.iter().map(|s| (*s).to_string()));
            } else if let Some(alias) = &target.alias {
                // As the parser left it. bean-query folds an UNQUOTED alias
                // to lower case (`AS LatestDate` heads `latestdate`, #2164)
                // and keeps a quoted one as written (`AS "2023"`), so the
                // parser does the folding, where the two are told apart
                // (#2577). Folding here too lowered the quoted ones.
                names.push(alias.clone());
            } else {
                names.push(self.target_header(target));
            }
        }
        Ok(names)
    }

    /// The column name of an unaliased, non-`*` target, as bean-query's
    /// `get_target_name` gives it: a bare column is the column's own name,
    /// anything else the expression as the query wrote it
    /// ([`Target::text`]), so `number  *  3` heads `number  *  3` (#3558).
    ///
    /// Parentheses around the whole target are no node in bean-query's parse
    /// tree, so `(NUMBER)` is the column and heads `number`.
    ///
    /// A target with no text (built in code, not parsed) is named by
    /// rendering its expression ([`Self::expr_to_name`]), which agrees with
    /// the text when that is spaced as the renderer spaces it.
    ///
    /// Every lookup of a target by its header goes through this (or
    /// [`Self::order_by_name`], which defers to it), so the header and the
    /// ORDER BY / PIVOT BY resolution cannot spell a target two ways.
    pub(super) fn target_header(&self, target: &Target) -> String {
        match unparenthesized(&target.expr) {
            Expr::Column(name) => name.to_lowercase(),
            // A rustledger extension; see `expr_to_name`.
            Expr::Window(wf) => wf.name.clone(),
            _ => target
                .text
                .clone()
                .unwrap_or_else(|| self.expr_to_name(&target.expr)),
        }
    }

    /// The column name an ORDER BY or PIVOT BY expression `expr` is looked up
    /// by: the header of the first unaliased target holding the same
    /// expression, else the expression rendered
    /// ([`header_name`](crate::ast::header_name)), which is what a hidden
    /// ORDER BY column is named.
    ///
    /// bean-query matches an ORDER BY expression to a target by the compiled
    /// expression, not by its spelling: `SELECT number*2 ORDER BY number * 2`
    /// sorts by the target. Rendering the expression alone found the target
    /// only when the query spelled it the way the renderer does, which every
    /// header did until headers became the query's own text (#3558).
    pub(super) fn order_by_name(&self, expr: &Expr, targets: &[Target]) -> String {
        order_by_target(expr, targets)
            .map_or_else(|| crate::ast::header_name(expr), |t| self.target_header(t))
    }

    /// Name a target by rendering its expression: the fallback of
    /// [`Self::target_header`] for a target with no source text.
    fn expr_to_name(&self, expr: &Expr) -> String {
        match expr {
            Expr::Wildcard => "*".to_string(),
            // bean-query lowercases a bare column reference to the column's
            // own name: `SELECT DATE` heads the result `date`. Scripts that
            // read our CSV by header name otherwise miss the field (#2164).
            Expr::Column(name) => name.to_lowercase(),
            // ...but renders a function target from its source text, case
            // intact: `sum(NUMBER)` stays `sum(NUMBER)`. We emitted just the
            // function name, dropping the arguments, so `SELECT count(date)`
            // headed `count` where bean-query heads `count(date)`.
            //
            // `header_name`, not `to_string`: `Display` parenthesizes every
            // binary node, so `sum(number + 1)` headed `sum((number + 1))`
            // where bean-query heads `sum(number + 1)` (#2171).
            Expr::Function(_) => crate::ast::header_name(expr),
            // Window functions keep the bare name, deliberately NOT the source
            // text the `Function` arm above uses. They are a rustledger
            // extension -- bean-query has no `OVER` -- so there is no rule to
            // match, and `ROW_NUMBER() OVER (PARTITION BY account ORDER BY
            // date)` as a column header helps nobody. Alias it if you want a
            // different name; `AS rn` works.
            Expr::Window(wf) => wf.name.clone(),
            // Postfix accesses name themselves by their source spelling so
            // ORDER BY / PIVOT BY string resolution finds the target (a
            // bare "colN" broke `SELECT entry.narration ORDER BY
            // entry.narration`, #1800 review).
            Expr::Attribute { .. } | Expr::Subscript { .. } => expr.to_string(),
            // Literals and binary/unary expressions are headed by rendering
            // them, as bean-query does: `SELECT number + 1` heads
            // `number + 1`, `SELECT 'lit'` heads `'lit'`. `colN` named
            // nothing a reader or a script could use (#2171).
            _ => crate::ast::header_name(expr),
        }
    }

    /// Get a built-in system table by name.
    ///
    /// Built-in tables are virtual tables that provide access to ledger data:
    /// - `#prices` / `prices`: Price directives from the ledger
    /// - `#balances` / `balances`: Balance assertion directives from the ledger
    /// - `#commodities` / `commodities`: Commodity directives from the ledger
    /// - `#events` / `events`: Event directives from the ledger
    /// - `#notes` / `notes`: Note directives from the ledger
    /// - `#documents` / `documents`: Document directives from the ledger
    /// - `#accounts` / `accounts`: Open/Close directives paired by account
    /// - `#transactions` / `transactions`: Transaction directives from the ledger
    /// - `#entries` / `entries`: All directives with source location info
    /// - `#postings` / `postings`: All postings from transactions
    ///
    /// Both `#`-prefixed and non-prefixed names are supported for Python beancount
    /// compatibility (issue #632).
    ///
    /// Returns `None` if the table name is not a recognized built-in table.
    ///
    /// # Errors
    ///
    /// When building `#postings` fails (see [`Self::build_postings_table`]).
    pub(super) fn get_builtin_table(
        &self,
        table_name: &str,
        query: &SelectQuery,
    ) -> Result<Option<Table>, QueryError> {
        // Normalize table name: strip # prefix if present for Python beancount compatibility.
        // Both "#transactions" (rustledger) and "transactions" (beancount) work.
        // Using strip_prefix avoids allocation in the common case.
        let upper = table_name.to_uppercase();
        let normalized = upper.strip_prefix('#').unwrap_or(&upper);
        // Whether a per-type table's `meta` cells carry the entry's location
        // (`filename` / `lineno`), as bean-query's do (#3517). Only a query
        // that can observe them pays for resolving it: one that reads `meta`
        // (`meta['lineno']`, `str(meta)`, DISTINCT, and `SELECT *` on
        // `#commodities`, whose wildcard includes it), or that can read a
        // location key through a metadata function, which reads `meta` here
        // (#3490), as `#postings` gates its own (#3488).
        let location_meta =
            || query_may_read_location_meta(query) || query_reads_column(query, "meta");

        Ok(match normalized {
            "PRICES" => Some(self.build_prices_table(location_meta())),
            "BALANCES" => {
                Some(self.build_balances_table(
                    query_reads_column(query, "discrepancy"),
                    location_meta(),
                ))
            }
            "COMMODITIES" => Some(self.build_commodities_table(location_meta())),
            "EVENTS" => Some(self.build_events_table(location_meta())),
            "NOTES" => Some(self.build_notes_table(location_meta())),
            "DOCUMENTS" => Some(self.build_documents_table(location_meta())),
            "ACCOUNTS" => Some(self.build_accounts_table()),
            "TRANSACTIONS" => Some(self.build_transactions_table(location_meta())),
            "ENTRIES" => Some(self.build_entries_table()),
            "POSTINGS" => Some(self.build_postings_table(query)?),
            _ => None,
        })
    }
}

/// Walk an [`Expr`] tree, returning `true` if any [`Expr::Column`]
/// references the given column name (case-insensitive).
///
/// Used to decide whether [`Executor::collect_postings`] needs to
/// materialize the per-posting `balance` / `account_balance` snapshots
/// — they're expensive (cumulative `Inventory` clones per posting,
/// the runaway cost in #1080) so we skip the work when no part of the
/// query reads them.
fn expr_references_column(expr: &Expr, name: &str) -> bool {
    match expr {
        Expr::Column(col) => col.eq_ignore_ascii_case(name),
        Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
            expr_references_column(operand, name)
        }
        Expr::Function(call) => call.args.iter().any(|a| expr_references_column(a, name)),
        Expr::Window(call) => {
            // Function args + the OVER clause's PARTITION BY / ORDER BY
            // expressions all need to be walked — a window function like
            // `SUM(amount) OVER (PARTITION BY balance)` references
            // `balance` in the partition-by, not the function args.
            // Caught by Copilot review on PR #1085.
            call.args.iter().any(|a| expr_references_column(a, name))
                || call
                    .over
                    .partition_by
                    .as_ref()
                    .is_some_and(|ps| ps.iter().any(|p| expr_references_column(p, name)))
                || call
                    .over
                    .order_by
                    .as_ref()
                    .is_some_and(|os| os.iter().any(|o| expr_references_column(&o.expr, name)))
        }
        Expr::BinaryOp(op) => {
            expr_references_column(&op.left, name) || expr_references_column(&op.right, name)
        }
        Expr::UnaryOp(op) => expr_references_column(&op.operand, name),
        Expr::Paren(inner) => expr_references_column(inner, name),
        Expr::Between { value, low, high } => {
            expr_references_column(value, name)
                || expr_references_column(low, name)
                || expr_references_column(high, name)
        }
        Expr::Set(items) => items.iter().any(|i| expr_references_column(i, name)),
        Expr::Wildcard | Expr::Literal(_) => false,
    }
}

/// Which of the expensive per-posting values a scan has to produce.
///
/// Each one is a copy the scan can skip when nothing reads it, and *when* it
/// is read decides how long it must be kept: a value the filter reads can be
/// released once the filter has run, while one the output reads has to survive
/// until the row is rendered. Passed as a struct because six booleans in a row
/// at a call site say nothing about which is which.
#[derive(Debug, Clone, Copy)]
struct ScanNeeds {
    /// The cumulative `balance` column is read somewhere.
    balance: bool,
    /// The `account_balance` column is read somewhere.
    account_balance: bool,
    /// The WHERE clause itself reads `balance`, so it must exist pre-filter.
    where_reads_balance: bool,
    /// The WHERE clause itself reads `account_balance`.
    where_reads_account_balance: bool,
    /// Something other than the WHERE reads `account_balance`, so the snapshot
    /// has to outlive the filter.
    output_reads_account_balance: bool,
    /// `accounts` or `other_accounts` is read anywhere, the WHERE included,
    /// so each transaction's account set is built once and shared by its
    /// rows (#2504).
    txn_accounts: bool,
}

/// Return `true` if any part of a `SelectQuery` OTHER than its `WHERE` clause
/// references the given column.
///
/// The distinction matters for values that are expensive to keep: a column the
/// filter reads and nothing else can be released as soon as the filter has run,
/// while one the output reads has to survive until the row is rendered.
fn output_references_column(query: &SelectQuery, name: &str) -> bool {
    query
        .targets
        .iter()
        .any(|t| expr_references_column(&t.expr, name))
        || query
            .group_by
            .as_ref()
            .is_some_and(|g| g.iter().any(|e| expr_references_column(e, name)))
        || query
            .having
            .as_ref()
            .is_some_and(|h| expr_references_column(h, name))
        || query
            .pivot_by
            .as_ref()
            .is_some_and(|p| p.iter().any(|e| expr_references_column(e, name)))
        || query
            .order_by
            .as_ref()
            .is_some_and(|o| o.iter().any(|s| expr_references_column(&s.expr, name)))
}

/// Call `visit` on `expr` and every expression inside it, in the clauses
/// [`expr_references_column`] walks.
fn visit_expr<'e>(expr: &'e Expr, visit: &mut impl FnMut(&'e Expr)) {
    walk_expr(expr, visit, false);
}

/// [`visit_expr`], each expression visited after the expressions inside it:
/// the order bean-query's compiler compiles them in (an operand before its
/// operator, an argument before its call), so the first error it meets is
/// the first one this visits.
fn visit_expr_post_order<'e>(expr: &'e Expr, visit: &mut impl FnMut(&'e Expr)) {
    walk_expr(expr, visit, true);
}

/// The walk of [`visit_expr`] (`post_order` unset) and
/// [`visit_expr_post_order`].
fn walk_expr<'e>(expr: &'e Expr, visit: &mut impl FnMut(&'e Expr), post_order: bool) {
    if !post_order {
        visit(expr);
    }
    match expr {
        Expr::Function(call) => call
            .args
            .iter()
            .for_each(|a| walk_expr(a, visit, post_order)),
        Expr::Window(call) => {
            call.args
                .iter()
                .for_each(|a| walk_expr(a, visit, post_order));
            for p in call.over.partition_by.iter().flatten() {
                walk_expr(p, visit, post_order);
            }
            for o in call.over.order_by.iter().flatten() {
                walk_expr(&o.expr, visit, post_order);
            }
        }
        Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
            walk_expr(operand, visit, post_order);
        }
        Expr::BinaryOp(op) => {
            walk_expr(&op.left, visit, post_order);
            walk_expr(&op.right, visit, post_order);
        }
        Expr::UnaryOp(op) => walk_expr(&op.operand, visit, post_order),
        Expr::Paren(inner) => walk_expr(inner, visit, post_order),
        Expr::Between { value, low, high } => {
            walk_expr(value, visit, post_order);
            walk_expr(low, visit, post_order);
            walk_expr(high, visit, post_order);
        }
        Expr::Set(items) => items.iter().for_each(|i| walk_expr(i, visit, post_order)),
        Expr::Column(_) | Expr::Wildcard | Expr::Literal(_) => {}
    }
    if post_order {
        visit(expr);
    }
}

/// Whether `expr` contains a call (a function or a window function) that
/// `matches` accepts, given the call's name and arguments.
///
/// Needed because some functions read a column the query never names: the four
/// metadata functions are dispatched by name and then read the hidden
/// `_entry_meta` / `_posting_meta` columns off the row, so a projection that
/// gated on column references alone would drop the data they need (#2169).
fn expr_calls_function_where(expr: &Expr, matches: &dyn Fn(&str, &[Expr]) -> bool) -> bool {
    let hit = |e: &Expr| expr_calls_function_where(e, matches);
    match expr {
        Expr::Function(call) => matches(&call.name, &call.args) || call.args.iter().any(hit),
        // Mirrors `expr_references_column`: the OVER clause's PARTITION BY and
        // ORDER BY are expressions too, and a call can hide in either. Not
        // reachable from `#postings`, whose only caller today rejects window
        // functions outright -- kept so the two helpers stay interchangeable
        // rather than because this call site needs it.
        Expr::Window(call) => {
            matches(&call.name, &call.args)
                || call.args.iter().any(hit)
                || call
                    .over
                    .partition_by
                    .as_ref()
                    .is_some_and(|ps| ps.iter().any(hit))
                || call
                    .over
                    .order_by
                    .as_ref()
                    .is_some_and(|os| os.iter().any(|o| hit(&o.expr)))
        }
        Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => hit(operand),
        Expr::BinaryOp(op) => hit(&op.left) || hit(&op.right),
        Expr::UnaryOp(op) => hit(&op.operand),
        Expr::Paren(inner) => hit(inner),
        Expr::Between { value, low, high } => hit(value) || hit(low) || hit(high),
        Expr::Set(items) => items.iter().any(hit),
        Expr::Column(_) | Expr::Wildcard | Expr::Literal(_) => false,
    }
}

/// Whether any clause of `query` calls one of `names`.
///
/// Mirrors [`query_references_column`]'s clause coverage; the two are used
/// together to decide what a system table has to materialize.
fn query_calls_any_function(query: &SelectQuery, names: &[&str]) -> bool {
    query_calls_function_where(query, &|name, _| {
        names.iter().any(|n| name.eq_ignore_ascii_case(n))
    })
}

/// Whether any clause of `query` contains a call `matches` accepts, given the
/// call's name and arguments. The one walk behind [`query_calls_any_function`]
/// and [`query_may_read_location_meta`].
fn query_calls_function_where(
    query: &SelectQuery,
    matches: &dyn Fn(&str, &[Expr]) -> bool,
) -> bool {
    let calls = |e: &Expr| expr_calls_function_where(e, matches);
    query.targets.iter().any(|t| calls(&t.expr))
        || query.where_clause.as_ref().is_some_and(calls)
        || query.group_by.as_ref().is_some_and(|g| g.iter().any(calls))
        || query.having.as_ref().is_some_and(calls)
        || query.pivot_by.as_ref().is_some_and(|p| p.iter().any(calls))
        || query
            .order_by
            .as_ref()
            .is_some_and(|o| o.iter().any(|sp| calls(&sp.expr)))
        || query
            .from
            .as_ref()
            .and_then(|from| from.filter.as_ref())
            .is_some_and(calls)
}

/// The metadata functions, which `eval_meta_on_table_row` answers from a
/// table's hidden `_entry_meta` / `_posting_meta` columns.
pub(super) const META_FUNCTIONS: &[&str] = &["META", "ENTRY_META", "ANY_META", "POSTING_META"];

/// Whether `query` can read the synthetic `filename` / `lineno` metadata keys
/// through a metadata function: a call whose key is one of them, or is not a
/// string literal at all (a column, an expression), whose value the scan
/// cannot know in advance. `meta('pk')` cannot, so `#postings` builds its
/// hidden metadata columns without the location keys for it (#3488), and the
/// per-type tables their `meta` (#3490, #3517).
fn query_may_read_location_meta(query: &SelectQuery) -> bool {
    query_calls_function_where(query, &|name, args| {
        META_FUNCTIONS.iter().any(|n| name.eq_ignore_ascii_case(n))
            && !matches!(
                args.first(),
                Some(Expr::Literal(crate::ast::Literal::String(key)))
                    if !matches!(key.value(), "filename" | "lineno")
            )
    })
}

/// Return `true` if any part of a `SelectQuery` references the given
/// column. Walks SELECT targets, WHERE, GROUP BY, HAVING, PIVOT BY,
/// ORDER BY, and the FROM filter expression. A subquery in FROM is
/// treated as opaque — its inner references don't surface to the
/// outer query's posting iterator.
/// Whether a FROM filter reads a transaction's account set (`accounts` or
/// `other_accounts`), which a posting-level filter then shares per
/// transaction (#2580).
fn filter_reads_txn_accounts(filter: &Expr) -> bool {
    expr_references_column(filter, "accounts") || expr_references_column(filter, "other_accounts")
}

/// Whether `query` can observe column `name` of the table it reads: it names
/// the column in any clause ([`query_references_column`]), or selects `*`,
/// which includes every visible column.
fn query_reads_column(query: &SelectQuery, name: &str) -> bool {
    query_references_column(query, name)
        || query
            .targets
            .iter()
            .any(|t| matches!(t.expr, Expr::Wildcard))
}

fn query_references_column(query: &SelectQuery, name: &str) -> bool {
    if query
        .targets
        .iter()
        .any(|t| expr_references_column(&t.expr, name))
    {
        return true;
    }
    if let Some(w) = &query.where_clause
        && expr_references_column(w, name)
    {
        return true;
    }
    if let Some(g) = &query.group_by
        && g.iter().any(|e| expr_references_column(e, name))
    {
        return true;
    }
    if let Some(h) = &query.having
        && expr_references_column(h, name)
    {
        return true;
    }
    if let Some(p) = &query.pivot_by
        && p.iter().any(|e| expr_references_column(e, name))
    {
        return true;
    }
    if let Some(o) = &query.order_by
        && o.iter().any(|s| expr_references_column(&s.expr, name))
    {
        return true;
    }
    if let Some(from) = &query.from
        && let Some(f) = &from.filter
        && expr_references_column(f, name)
    {
        return true;
    }
    false
}

/// The first unaliased target holding `expr` (parentheses around either
/// aside), which an ORDER BY or PIVOT BY of `expr` resolves to: its column
/// carries the target's header ([`Executor::target_header`]).
pub(super) fn order_by_target<'t>(expr: &Expr, targets: &'t [Target]) -> Option<&'t Target> {
    let expr = unparenthesized(expr);
    targets.iter().find(|t| {
        t.alias.is_none() && !matches!(t.expr, Expr::Wildcard) && unparenthesized(&t.expr) == expr
    })
}

/// Whether `a` and `b` are the same expression to bean-query, which compares
/// compiled expressions (`c_target_expressions.index(c_expr)` in
/// `_compile_group_by` / `_compile_order_by`): parentheses aside, at any
/// depth, as its parse tree has no node for them, and a function named in
/// any case (`year(date)` is `YEAR(date)`; the parser keeps a function name's
/// spelling for the header, and folds a column name to lower case itself).
///
/// What a GROUP BY or ORDER BY item that is neither an index nor a target
/// name is matched against the targets with: the PIVOT BY GROUP BY check
/// (#3568) and the GROUP BY coverage check (#3570) both go through it.
pub(super) fn same_expression(left: &Expr, right: &Expr) -> bool {
    match (unparenthesized(left), unparenthesized(right)) {
        (Expr::Function(f), Expr::Function(g)) => {
            f.name.eq_ignore_ascii_case(&g.name) && all_same(&f.args, &g.args)
        }
        (Expr::BinaryOp(x), Expr::BinaryOp(y)) => {
            x.op == y.op && same_expression(&x.left, &y.left) && same_expression(&x.right, &y.right)
        }
        (Expr::UnaryOp(x), Expr::UnaryOp(y)) => {
            x.op == y.op && same_expression(&x.operand, &y.operand)
        }
        (
            Expr::Between { value, low, high },
            Expr::Between {
                value: other_value,
                low: other_low,
                high: other_high,
            },
        ) => {
            same_expression(value, other_value)
                && same_expression(low, other_low)
                && same_expression(high, other_high)
        }
        (Expr::Set(x), Expr::Set(y)) => all_same(x, y),
        (
            Expr::Attribute { operand, name },
            Expr::Attribute {
                operand: other_operand,
                name: other_name,
            },
        ) => name == other_name && same_expression(operand, other_operand),
        (
            Expr::Subscript { operand, key },
            Expr::Subscript {
                operand: other_operand,
                key: other_key,
            },
        ) => key == other_key && same_expression(operand, other_operand),
        (left, right) => left == right,
    }
}

/// [`same_expression`] pairwise, the lists the same length.
fn all_same(a: &[Expr], b: &[Expr]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_expression(x, y))
}

/// `expr` without the parentheses around the whole of it: what bean-query's
/// parse tree holds for it, having no node for parentheses.
fn unparenthesized(mut expr: &Expr) -> &Expr {
    while let Expr::Paren(inner) = expr {
        expr = inner;
    }
    expr
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod dual_eval_parity;

#[cfg(test)]
mod value_equivalence;
