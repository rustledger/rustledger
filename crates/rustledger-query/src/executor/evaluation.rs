//! Core expression and predicate evaluation functions.

use std::collections::BTreeMap;

use rustledger_core::{Amount, CostNumber, Position, Transaction};

use crate::ast::{BinaryOperator, Expr, Literal, Target};
use crate::error::QueryError;

use super::Executor;
use super::system_tables::TxnAccounts;
use super::types::{PostingContext, Row, Value, WindowContext};

impl Executor<'_> {
    /// Evaluate a FROM filter on one posting of a transaction.
    ///
    /// `posting_index` is the posting a posting column reads. An
    /// entry-level filter ([`from_filter_reads_postings`] is false) answers
    /// the same for every posting, so the posting sources evaluate it once
    /// per transaction; a posting-level one is evaluated per posting and
    /// filters ROWS (#2414). This used to be evaluated once per
    /// transaction against its FIRST posting, so `FROM account ~ 'Bank'`
    /// kept the transactions whose first posting was the bank's.
    ///
    /// `txn_accounts` is the transaction's `accounts` set when the caller
    /// built it, shared by every posting the filter reads (#2580); `None`
    /// builds it per evaluation, which a posting-level filter reading
    /// `accounts` did for every posting of a transaction.
    pub(super) fn evaluate_from_filter(
        &self,
        filter: &Expr,
        txn: &Transaction,
        posting_index: usize,
        directive_index: Option<usize>,
        txn_accounts: Option<&std::sync::Arc<super::system_tables::TxnAccounts<String>>>,
    ) -> Result<bool, QueryError> {
        let ctx = || PostingContext {
            transaction: txn.into(),
            posting_index,
            balance: None,
            account_balance: None,
            directive_index,
            txn_accounts: txn_accounts.cloned(),
        };
        // Handle special FROM predicates
        match filter {
            Expr::Function(func) => {
                if func.name.to_uppercase().as_str() == "HAS_ACCOUNT" {
                    // A wrong count is refused as bean-query refuses it,
                    // `no function matches "has_account(str, str)" name and
                    // argument types`. The static check does so when every
                    // argument is typed; a bare word (`has_account(Cash)`) is
                    // not, being no column, so it is named here as the
                    // pattern it spells, a `str`, and every other argument
                    // by its value.
                    if func.args.len() != 1 {
                        let args = func
                            .args
                            .iter()
                            .map(|arg| match (arg, self.evaluate_expr(arg, &ctx())) {
                                (Expr::Column(word), Err(_)) => Ok(Value::String(word.clone())),
                                (_, value) => value,
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        return Err(Self::no_function_matches(&func.name, &args));
                    }
                    let pattern = match &func.args[0] {
                        Expr::Literal(Literal::String(s)) => s.value().to_string(),
                        Expr::Column(s) => s.clone(),
                        _ => {
                            return Err(QueryError::Type(
                                "has_account expects a string pattern".to_string(),
                            ));
                        }
                    };
                    // Same helper the projection arm uses, so the two spellings
                    // cannot drift.
                    self.entry_has_account(txn, &pattern)
                } else {
                    self.evaluate_predicate(filter, &ctx())
                }
            }
            Expr::BinaryOp(op) => {
                use crate::ast::BinaryOperator;
                // Handle YEAR = N, MONTH = N, etc. Only `=` and `!=`: these
                // arms answer `!matches` for any other operator, so
                // `FROM year > 2014` read as `year != 2014`. The rest go to
                // the general evaluation.
                let eq_or_ne = matches!(op.op, BinaryOperator::Eq | BinaryOperator::Ne);
                match (&op.left, &op.right) {
                    (Expr::Column(col), Expr::Literal(lit))
                        if eq_or_ne && col.to_uppercase() == "YEAR" =>
                    {
                        // Handle both Integer and Number for year comparison
                        let year_val = match lit {
                            Literal::Integer(n) => Some(*n as i32),
                            Literal::Number(n) => n.to_string().parse::<i32>().ok(),
                            _ => None,
                        };
                        if let Some(n) = year_val {
                            let matches = i32::from(txn.date.year()) == n;
                            Ok(if op.op == BinaryOperator::Eq {
                                matches
                            } else {
                                !matches
                            })
                        } else {
                            Ok(false)
                        }
                    }
                    (Expr::Column(col), Expr::Literal(lit))
                        if eq_or_ne && col.to_uppercase() == "MONTH" =>
                    {
                        // Handle both Integer and Number for month comparison
                        let month_val = match lit {
                            Literal::Integer(n) => Some(*n as u32),
                            Literal::Number(n) => n.to_string().parse::<u32>().ok(),
                            _ => None,
                        };
                        if let Some(n) = month_val {
                            let matches = txn.date.month() as u32 == n;
                            Ok(if op.op == BinaryOperator::Eq {
                                matches
                            } else {
                                !matches
                            })
                        } else {
                            Ok(false)
                        }
                    }
                    (Expr::Column(col), Expr::Literal(Literal::Date(d)))
                        if col.to_uppercase() == "DATE" =>
                    {
                        let matches = match op.op {
                            BinaryOperator::Eq => txn.date == *d,
                            BinaryOperator::Ne => txn.date != *d,
                            BinaryOperator::Lt => txn.date < *d,
                            BinaryOperator::Le => txn.date <= *d,
                            BinaryOperator::Gt => txn.date > *d,
                            BinaryOperator::Ge => txn.date >= *d,
                            _ => false,
                        };
                        Ok(matches)
                    }
                    _ => self.evaluate_predicate(filter, &ctx()),
                }
            }
            _ => self.evaluate_predicate(filter, &ctx()),
        }
    }

    /// Evaluate a predicate expression in the context of a posting.
    ///
    /// Uses SQL/beanquery truthiness via [`Self::to_bool`], so that functions
    /// such as `grep(pattern, text)` (which return the matched substring or
    /// NULL) can be used directly in a `WHERE` clause without an explicit
    /// `IS NOT NULL` comparison.
    pub(super) fn evaluate_predicate(
        &self,
        expr: &Expr,
        ctx: &PostingContext,
    ) -> Result<bool, QueryError> {
        let value = self.evaluate_expr(expr, ctx)?;
        self.to_bool(&value)
    }

    /// Evaluate an expression in the context of a posting.
    pub(super) fn evaluate_expr(
        &self,
        expr: &Expr,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        match expr {
            Expr::Wildcard => Ok(Value::Null), // Wildcard isn't really an expression
            Expr::Column(name) => self.evaluate_column(name, ctx),
            Expr::Attribute { operand, name } => {
                Self::eval_attribute(self.evaluate_expr(operand, ctx)?, name)
            }
            Expr::Subscript { operand, key } => {
                Self::eval_subscript(&self.evaluate_expr(operand, ctx)?, key)
            }
            Expr::Literal(lit) => self.evaluate_literal(lit),
            Expr::Function(func) => self.evaluate_function(func, ctx),
            Expr::Window(_) => {
                // Window functions are evaluated at the query level, not per-posting
                // This case should not be reached; window values are pre-computed
                Err(QueryError::Evaluation(
                    "Window function cannot be evaluated in posting context".to_string(),
                ))
            }
            Expr::BinaryOp(op) => self.evaluate_binary_op(op, ctx),
            Expr::UnaryOp(op) => self.evaluate_unary_op(op, ctx),
            Expr::Paren(inner) => self.evaluate_expr(inner, ctx),
            Expr::Between { value, low, high } => {
                let val = self.evaluate_expr(value, ctx)?;
                let low_val = self.evaluate_expr(low, ctx)?;
                let high_val = self.evaluate_expr(high, ctx)?;
                self.between_operands([&**value, &**low, &**high], &val, &low_val, &high_val)
            }
            Expr::Set(elements) => {
                // Evaluate all elements and collect as Set (supports any value types)
                let mut values = Vec::with_capacity(elements.len());
                for elem in elements {
                    let val = self.evaluate_expr(elem, ctx)?;
                    if !matches!(val, Value::Null) {
                        values.push(val);
                    }
                }
                Ok(Value::Set(values))
            }
        }
    }

    /// Evaluate a column reference.
    /// The parent transaction as a structured [`Value::Object`] — the
    /// `entry` column (attribute-accessible via `entry.<field>`, #1796).
    /// CANONICAL builder: the default-path `entry` column and the
    /// `#postings` table's `entry` column both call this, so their
    /// shapes cannot drift.
    pub(super) fn entry_object(
        txn: &rustledger_core::Transaction,
        entry_loc: Option<&crate::executor::SourceLocation>,
    ) -> Value {
        let mut obj = BTreeMap::new();
        obj.insert("date".to_string(), Value::Date(txn.date));
        obj.insert("flag".to_string(), Value::String(txn.flag.to_string()));
        if let Some(ref payee) = txn.payee {
            obj.insert("payee".to_string(), Value::String(payee.to_string()));
        }
        obj.insert(
            "narration".to_string(),
            Value::String(txn.narration.to_string()),
        );
        obj.insert(
            "tags".to_string(),
            Value::StringSet(txn.tags().iter().map(ToString::to_string).collect()),
        );
        obj.insert(
            "links".to_string(),
            Value::StringSet(txn.links().iter().map(ToString::to_string).collect()),
        );
        // Same filename/lineno augmentation the ENTRY_META function and
        // the posting-level `meta` column apply (via `augmented_meta`), so
        // `entry.meta['filename']` agrees with `entry_meta('filename')` —
        // upstream's entry.meta always carries source location (#1800
        // review).
        let augmented = Self::augmented_meta(&txn.meta, entry_loc);
        let mut meta_obj = BTreeMap::new();
        for (k, v) in &augmented {
            meta_obj.insert(k.to_string(), Self::meta_value_to_value(Some(v)));
        }
        // A `TableMeta`: bean-query types `entry.meta` `Metadata`, the
        // per-type tables' `meta` type, so its cell leaves out `filename`,
        // `lineno` and `__*` keys (`{'tk': True}`) while a subscript, `IN`
        // and `str()` read them (#3626, as #3517 for `#transactions.meta`).
        obj.insert("meta".to_string(), Value::TableMeta(Box::new(meta_obj)));
        // bean-query's `Transaction` structure adds `accounts`, the set of
        // the postings' accounts; without it `entry.accounts` was NULL
        // (#2702).
        obj.insert(
            "accounts".to_string(),
            Value::StringSet(super::system_tables::TxnAccounts::of(txn).accounts()),
        );
        Value::Object(Box::new(obj))
    }

    /// Dotted attribute access (`entry.meta`, #1796). Upstream compiles
    /// attributes against structured dtypes and errors on non-structured
    /// operands; rustledger's transaction, `open`, `close` and cost values
    /// are dynamic [`Value::Object`]s, so lookup happens here at evaluation
    /// time.
    ///
    /// An attribute a structured type does not have is refused before any
    /// row is read, by [`check_static_types`] (Q-6): `entry.naration` is
    /// bean-query's compile error `structured type has no attribute`, where
    /// it used to be a NULL in every row, so a typo hid. That check knows
    /// the operand's type from the table's column types; an operand whose
    /// type it cannot know (a subquery's column, a function's result) is
    /// judged here, where a key an object lacks is still NULL, because a
    /// [`Value::Object`] is also a metadata map (`entry.meta`), whose keys
    /// differ per entry.
    ///
    /// The structured types and their attributes are [`STRUCTURED_TYPES`],
    /// bean-query's `Transaction`, `Open`, `Close`, `Amount`, `Position`,
    /// `Cost` and `Date` structures. A date is bean-query's `Date` structure
    /// (`beanquery/query_env.py`), so `open.date.year` reads the year, as
    /// `year(open.date)` does. An amount, a position and a date are typed
    /// values, so an attribute outside their set is an error here too. A
    /// position without a cost has a NULL `cost`, and so a NULL
    /// `cost.number`. A cost is returned as an object of its four fields
    /// (see [`Self::cost_object`]), the one structured cost value there is.
    ///
    /// Attribute names are matched without regard to case, as bean-query
    /// matches them (`entry.NARRATION` is the narration); a metadata key is
    /// matched exactly first, since its case is the user's.
    pub(super) fn eval_attribute(value: Value, name: &str) -> Result<Value, QueryError> {
        let lower = name.to_ascii_lowercase();
        match value {
            Value::Object(mut obj) | Value::TableMeta(mut obj) => Ok(obj
                .remove(name)
                .or_else(|| obj.remove(&lower))
                .unwrap_or(Value::Null)),
            Value::Null => Ok(Value::Null),
            Value::Amount(amount) => match lower.as_str() {
                "number" => Ok(Value::Number(amount.number)),
                "currency" => Ok(Value::String(amount.currency.to_string())),
                _ => Err(no_such_attribute("amount", name)),
            },
            Value::Date(date) => match lower.as_str() {
                "year" => Ok(Value::Integer(i64::from(date.year()))),
                "month" => Ok(Value::Integer(i64::from(date.month()))),
                "day" => Ok(Value::Integer(i64::from(date.day()))),
                _ => Err(no_such_attribute("date", name)),
            },
            Value::Position(position) => match lower.as_str() {
                "units" => Ok(Value::Amount(position.units)),
                "cost" => Ok(position
                    .cost
                    .as_ref()
                    .map_or(Value::Null, Self::cost_object)),
                _ => Err(no_such_attribute("position", name)),
            },
            other => Err(QueryError::Type(format!(
                "cannot access attribute '{name}': operand {other:?} is not structured"
            ))),
        }
    }

    /// A lot's cost as a structured value: bean-query's `Cost` structure,
    /// the fields of beancount's `Cost` namedtuple. A cost with no date or
    /// label has NULL in that field, as there.
    pub(super) fn cost_object(cost: &rustledger_core::Cost) -> Value {
        let mut obj = BTreeMap::new();
        obj.insert("number".to_string(), Value::Number(cost.number));
        obj.insert(
            "currency".to_string(),
            Value::String(cost.currency.to_string()),
        );
        obj.insert(
            "date".to_string(),
            cost.date.map_or(Value::Null, Value::Date),
        );
        obj.insert(
            "label".to_string(),
            cost.label
                .as_ref()
                .map_or(Value::Null, |label| Value::String(label.clone())),
        );
        Value::Object(Box::new(obj))
    }

    /// String-keyed subscript access (`meta['key']`, #1796). Delegates to
    /// the CANONICAL [`Self::getitem_lookup`] shared with the GETITEM
    /// function, so the two spellings of the same lookup cannot drift
    /// (the first draft re-implemented two of GETITEM's three arms and
    /// `balance['USD']` type-errored where `getitem(balance,'USD')`
    /// worked — #1800 review).
    pub(super) fn eval_subscript(value: &Value, key: &str) -> Result<Value, QueryError> {
        Self::getitem_lookup(value, key)
    }

    /// CANONICAL container lookup for GETITEM and `[...]` subscripts:
    /// inventory-by-currency, metadata-by-key, object-by-key. A missing
    /// key (or zero inventory units) is `NULL`, like upstream's `getitem`.
    pub(super) fn getitem_lookup(container: &Value, key: &str) -> Result<Value, QueryError> {
        Ok(Self::getitem_entry(container, key)?.unwrap_or(Value::Null))
    }

    /// [`Self::getitem_lookup`], telling a MISSING key (`None`) from a key
    /// that is present (`Some`), whose value may itself be NULL (`key:` with
    /// no value). GETITEM's third argument replaces only the first, as
    /// Python's `dict.get(key, default)` does (#2699). A NULL container is
    /// present-and-NULL: upstream returns `None` before it reads the default.
    pub(super) fn getitem_entry(container: &Value, key: &str) -> Result<Option<Value>, QueryError> {
        match container {
            Value::Inventory(inv) => {
                let amount = inv.units(key);
                Ok((!amount.is_zero())
                    .then(|| Value::Amount(rustledger_core::Amount::new(amount, key))))
            }
            Value::Metadata(meta) => Ok(meta
                .get(key)
                .map(|value| Self::meta_value_to_value(Some(value)))),
            Value::Object(obj) | Value::TableMeta(obj) => Ok(obj.get(key).cloned()),
            Value::Null => Ok(Some(Value::Null)),
            other => Err(QueryError::Type(format!(
                "cannot subscript with '{key}': operand {other:?} is not a mapping"
            ))),
        }
    }

    pub(super) fn evaluate_column(
        &self,
        name: &str,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        let placeholder;
        let posting = if let Some(posting) = ctx.transaction.postings.get(ctx.posting_index) {
            posting
        } else {
            // A transaction without postings, under an entry-level FROM
            // filter (`PRINT FROM narration ~ ...`). Its entry columns are
            // read; a posting column reads a posting with nothing in it.
            // This indexed the postings and panicked.
            placeholder = rustledger_core::Posting::auto("");
            &placeholder
        };

        match name {
            "date" => Ok(Value::Date(ctx.transaction.date)),
            // `as_str().to_owned()`, not `to_string()`: the same text, copied
            // directly instead of written through the `Display` machinery,
            // which was most of the cost of reading these columns.
            "account" => Ok(Value::String(posting.account.as_str().to_owned())),
            "narration" => Ok(Value::String(ctx.transaction.narration.as_str().to_owned())),
            "payee" => Ok(ctx
                .transaction
                .payee
                .as_ref()
                .map_or(Value::Null, |p| Value::String(p.as_str().to_owned()))),
            "flag" => Ok(Value::String(ctx.transaction.flag.to_string())),
            "tags" => Ok(Value::StringSet(
                ctx.transaction
                    .tags()
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
            )),
            "links" => Ok(Value::StringSet(
                ctx.transaction
                    .links()
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
            )),
            "position" => {
                // Position includes both units and cost.
                // Uses resolve() to handle both per-unit and total cost syntax.
                if let Some(units) = posting.amount() {
                    Ok(Value::Position(Box::new(Position::from_posting(
                        units,
                        posting.cost.as_deref(),
                        ctx.transaction.date,
                    ))))
                } else {
                    Ok(Value::Null)
                }
            }
            "units" => Ok(posting
                .amount()
                .map_or(Value::Null, |u| Value::Amount(u.clone()))),
            "cost" => {
                // The posting's cost, unsigned: what `units` cost, whichever
                // side of the lot they are on. From the canonical weight rule,
                // which for a per-unit cost is `|units| × per-unit` and for a
                // total-carrying one (`{{T}}`, or the sale that empties such a
                // lot) is that total exactly (#2425). This multiplied the
                // resolved per-unit cost back out, which gave 500.00…01 for a
                // lot that cost 500, with a bare `*` that panicked on overflow.
                if let Some(units) = posting.amount()
                    && let Some(cost) = &posting.cost
                    && let Some(number) = cost.number.as_ref()
                    && let Some(currency) = &cost.currency
                {
                    let total = rustledger_booking::cost_number_weight(units.number, number)
                        .ok_or_else(|| super::overflow_err(currency))?;
                    return Ok(Value::Amount(Amount::new(total.abs(), currency.clone())));
                }
                Ok(Value::Null)
            }
            "weight" => {
                // Delegate to the shared helper so this path can't drift
                // from `build_postings_table`'s weight column. The two
                // sites had drifted on `@@` sign handling, which was the
                // root cause of issue #1052.
                Ok(super::compute_posting_weight(posting))
            }
            "balance" => {
                // Cumulative running balance across WHERE-filtered postings —
                // matches bean-query semantics. See `PostingContext::balance`.
                if let Some(ref balance) = ctx.balance {
                    Ok(Value::Inventory(std::sync::Arc::new(balance.clone())))
                } else {
                    Ok(Value::Null)
                }
            }
            "account_balance" => {
                // Per-account running balance for this posting's account.
                // Always reflects the true ledger balance, independent of WHERE.
                if let Some(ref balance) = ctx.account_balance {
                    // `Arc::clone`, not a copy of the inventory. Reading this
                    // column used to deep-clone every lot a second time, on top
                    // of the copy the context already held — once per row that
                    // reads it (#2086).
                    Ok(Value::Inventory(std::sync::Arc::clone(balance)))
                } else {
                    Ok(Value::Null)
                }
            }
            "year" => Ok(Value::Integer(ctx.transaction.date.year().into())),
            "month" => Ok(Value::Integer(ctx.transaction.date.month().into())),
            "day" => Ok(Value::Integer(ctx.transaction.date.day().into())),
            "currency" => Ok(posting.amount().map_or(Value::Null, |u| {
                Value::String(u.currency.as_str().to_owned())
            })),
            "number" => Ok(posting
                .amount()
                .map_or(Value::Null, |u| Value::Number(u.number))),
            // Posting flag (separate from transaction flag)
            "posting_flag" => Ok(posting
                .flag
                .map_or(Value::Null, |f| Value::String(f.to_string()))),
            // `payee | narration` over the non-empty parts, as beancount
            // joins them; the canonical in core, shared with `#entries`,
            // `#postings` and `report journal`.
            "description" => Ok(Value::String(ctx.transaction.description().into_owned())),
            // Cost number (per-unit cost). After booking, both
            // `PerUnit` and `PerUnitFromTotal` expose a per-unit
            // value via `per_unit()`. Pre-booking `Total` returns
            // None — callers wanting a per-unit must compute it from
            // units, which the booker has already done by the time
            // this column is queried.
            "cost_number" => Ok(posting
                .cost
                .as_ref()
                .and_then(|c| c.number.as_ref().and_then(CostNumber::per_unit))
                .map_or(Value::Null, Value::Number)),
            // Cost currency
            "cost_currency" => Ok(posting
                .cost
                .as_ref()
                .and_then(|c| c.currency.as_ref())
                .map_or(Value::Null, |c| Value::String(c.as_str().to_owned()))),
            // Cost date — the *resolved* cost date, not the raw spec date: an
            // undated cost (`{150 USD}`) inherits the transaction date when
            // booked, which is what bean-query and the `#postings` table report.
            // Reading the raw `CostSpec.date` (often `None`) was the divergence.
            "cost_date" => Ok(posting
                .amount()
                .and_then(|units| {
                    posting
                        .cost
                        .as_ref()
                        .and_then(|cs| cs.resolve(units.number, ctx.transaction.date))
                })
                .and_then(|cost| cost.date)
                .map_or(Value::Null, Value::Date)),
            // Cost label
            "cost_label" => Ok(posting
                .cost
                .as_ref()
                .and_then(|c| c.label.as_ref())
                .map_or(Value::Null, |l| Value::String(l.clone()))),
            // Price annotation: return the complete amount (`kind`
            // doesn't matter for the BQL `price` accessor — Python
            // bean-query yields the same Amount for `@` and `@@`).
            // Incomplete amounts or bare-sigil prices return Null.
            "price" => {
                use rustledger_core::IncompleteAmount;
                Ok(posting
                    .price
                    .as_ref()
                    .and_then(|p| p.amount.as_ref())
                    .and_then(IncompleteAmount::as_amount)
                    .map_or(Value::Null, |a| Value::Amount(a.clone())))
            }
            // All accounts in the transaction, as a sorted set
            // (bean-query: `{p.account for p in entry.postings}`).
            "accounts" => Ok(Value::StringSet(ctx.txn_accounts.as_ref().map_or_else(
                || TxnAccounts::of(&ctx.transaction).accounts(),
                |set| set.accounts(),
            ))),
            // The accounts of every OTHER posting, as a sorted list (#3592),
            // as bean-query computes it. Only this posting is excluded:
            // another posting to the same account still counts (bean-query:
            // `sorted({p.account for p in entry.postings if p is not
            // context.posting})`, #2483).
            //
            // The scan builds the set once per transaction (#2504); a context
            // built without it (a FROM filter's) builds it here.
            "other_accounts" => {
                let account = posting.account.as_ref();
                Ok(Value::StringList(ctx.txn_accounts.as_ref().map_or_else(
                    || TxnAccounts::of(&ctx.transaction).others(account),
                    |set| set.others(account),
                )))
            }
            // Posting metadata as dictionary
            "meta" => Ok(Value::Metadata(Box::new(Self::augmented_meta(
                &posting.meta,
                self.resolved_source_location(ctx).as_ref(),
            )))),
            // Source location columns — resolved from the posting's own span
            // (falling back to the enclosing directive's location).
            "filename" => Ok(Self::source_filename_value(
                self.resolved_source_location(ctx).as_ref(),
            )),
            "lineno" => Ok(Self::source_lineno_value(
                self.resolved_source_location(ctx).as_ref(),
            )),
            "location" => Ok(Self::source_location_value(
                self.resolved_source_location(ctx).as_ref(),
            )),
            // has_cost - check if posting has cost specification
            "has_cost" => Ok(Value::Boolean(posting.cost.is_some())),
            // entry - parent transaction as structured object. The
            // location is the enclosing DIRECTIVE's (like ENTRY_META),
            // not the posting's.
            "entry" => {
                let entry_loc = ctx
                    .directive_index
                    .and_then(|i| self.get_source_location(i));
                Ok(Self::entry_object(&ctx.transaction, entry_loc))
            }
            // type - directive type. bean-query lowercases it (`transaction`),
            // and the `#postings` table already emits lowercase; the default
            // posting source is always a transaction. (Confirmed against the
            // bean-query oracle.)
            "type" => Ok(Value::String("transaction".to_string())),
            // id - directive index (matches Python beancount's id column)
            "id" => Ok(ctx
                .directive_index
                .map_or(Value::Null, |idx| Value::Integer(idx as i64))),
            _ => Err(QueryError::UnknownColumn(name.to_string())),
        }
    }

    /// Evaluate a literal.
    pub(super) fn evaluate_literal(&self, lit: &Literal) -> Result<Value, QueryError> {
        Ok(match lit {
            Literal::String(s) => Value::String(s.value().to_string()),
            Literal::Number(n) => Value::Number(*n),
            Literal::Integer(i) => Value::Integer(*i),
            Literal::Date(d) => Value::Date(*d),
            Literal::Boolean(b) => Value::Boolean(*b),
            Literal::Null => Value::Null,
        })
    }

    /// Evaluate a row of results for non-aggregate query.
    pub(super) fn evaluate_row(
        &self,
        targets: &[Target],
        ctx: &PostingContext,
    ) -> Result<Row, QueryError> {
        self.evaluate_row_with_window(targets, ctx, None)
    }

    /// Evaluate a row with optional window context.
    pub(super) fn evaluate_row_with_window(
        &self,
        targets: &[Target],
        ctx: &PostingContext,
        window_ctx: Option<&WindowContext>,
    ) -> Result<Row, QueryError> {
        let mut row = Vec::new();
        let mut window_index = 0;
        for target in targets {
            if matches!(target.expr, Expr::Wildcard) {
                // Expand wildcard to default columns.
                // Order must match WILDCARD_COLUMNS constant in mod.rs:
                // [date, flag, payee, narration, position]
                row.push(Value::Date(ctx.transaction.date));
                row.push(Value::String(ctx.transaction.flag.to_string()));
                row.push(
                    ctx.transaction
                        .payee
                        .as_ref()
                        .map_or(Value::Null, |p| Value::String(p.to_string())),
                );
                row.push(Value::String(ctx.transaction.narration.to_string()));
                // The `position` column itself, cost included, as bean-query's
                // `SELECT *` gives it. This pushed the units alone, so a held
                // lot lost its cost, and a table or subquery built from
                // `SELECT *` summed units where `SELECT position` sums lots.
                row.push(self.evaluate_column("position", ctx)?);
            } else if matches!(target.expr, Expr::Window(_)) {
                // Precomputed, one value per window target in target order.
                row.push(Self::evaluate_window_function(window_ctx, window_index)?);
                window_index += 1;
            } else {
                row.push(self.evaluate_expr(&target.expr, ctx)?);
            }
        }
        Ok(row)
    }
}

/// bean-query's structured types, each with its attributes and their types.
///
/// Types use the names [`ColumnInfo`](super::ColumnInfo) uses, which are
/// bean-query's: an entry's `meta` is `metadata` there (its `Metadata`
/// class), where the `meta` column of `#entries` and of the postings is a
/// `dict`; `open.currencies` is a `list` and `open.booking` a `booking`
/// (#3581). These are the fields of beancount's `Transaction` (less
/// `postings`, plus `accounts`), `Open`, `Close`, `Amount`, `Position` and
/// `Cost` namedtuples (`beanquery/sources/beancount.py`), and the `Date`
/// structure (`beanquery/query_env.py`).
///
/// The one list [`check_static_types`] judges an attribute by, and the one
/// [`Executor::eval_attribute`] answers from: a test reads every attribute
/// here off a real value of its type, so the two cannot drift.
pub(super) const STRUCTURED_TYPES: &[(&str, &[(&str, &str)])] = &[
    (
        "transaction",
        &[
            ("meta", "metadata"),
            ("date", "date"),
            ("flag", "str"),
            ("payee", "str"),
            ("narration", "str"),
            ("tags", "set"),
            ("links", "set"),
            ("accounts", "set[str]"),
        ],
    ),
    (
        "open",
        &[
            ("meta", "metadata"),
            ("date", "date"),
            ("account", "str"),
            ("currencies", "list"),
            ("booking", "booking"),
        ],
    ),
    (
        "close",
        &[("meta", "metadata"), ("date", "date"), ("account", "str")],
    ),
    ("amount", &[("number", "decimal"), ("currency", "str")]),
    ("position", &[("units", "amount"), ("cost", "cost")]),
    (
        "cost",
        &[
            ("number", "decimal"),
            ("currency", "str"),
            ("date", "date"),
            ("label", "str"),
        ],
    ),
    ("date", &[("year", "int"), ("month", "int"), ("day", "int")]),
];

/// The attributes of the structured type `type_name`, or `None` when the
/// type is not structured.
fn struct_attributes(type_name: &str) -> Option<&'static [(&'static str, &'static str)]> {
    STRUCTURED_TYPES
        .iter()
        .find(|(name, _)| *name == type_name)
        .map(|(_, attributes)| *attributes)
}

/// bean-query's compile error for an attribute its structure lacks.
///
/// As bean-query's `structured type has no attribute "naration"`, naming the type and,
/// when it is one of [`STRUCTURED_TYPES`], the attributes it has.
fn no_such_attribute(type_name: &str, name: &str) -> QueryError {
    let known = struct_attributes(type_name).map_or_else(String::new, |attributes| {
        let mut names: Vec<&str> = attributes.iter().map(|(n, _)| *n).collect();
        names.sort_unstable();
        format!("; its attributes are {}", names.join(", "))
    });
    QueryError::Type(format!(
        "structured type {type_name} has no attribute '{name}'{known}"
    ))
}

/// The declared types of a row source's columns, as far as they are known
/// before any row is read.
pub(super) enum ColumnTypes<'q> {
    /// A table's columns: the default postings table or a system table.
    Table(&'static [super::ColumnInfo]),
    /// A subquery's: each target's type, under its alias or column name.
    Subquery(&'q crate::ast::SelectQuery),
}

impl<'q> ColumnTypes<'q> {
    /// The column types of the row source a `FROM` clause names: the
    /// postings table without one, a system table, or a subquery. `None` for
    /// a table `CREATE TABLE` made, whose columns are typed by their rows.
    pub(super) fn of(from: Option<&'q crate::ast::FromClause>) -> Option<Self> {
        match from {
            Some(from) => match (&from.subquery, &from.table_name) {
                (Some(subquery), _) => Some(Self::Subquery(subquery)),
                (None, Some(table)) => super::system_table_columns(table).map(Self::Table),
                (None, None) => Some(Self::Table(super::POSTING_COLUMNS)),
            },
            None => Some(Self::Table(super::POSTING_COLUMNS)),
        }
    }

    /// The type of column `name` (any case), if known. A subquery's column
    /// is typed once per check, whatever the number of references to it
    /// ([`TypeMemo`]).
    fn get(&self, name: &str, memo: &TypeMemo) -> Option<&'static str> {
        match self {
            Self::Table(columns) => columns
                .iter()
                .find(|c| c.name.eq_ignore_ascii_case(name))
                .map(|c| c.type_name),
            Self::Subquery(subquery) => {
                let target =
                    subquery
                        .targets
                        .iter()
                        .find(|target| match (&target.alias, &target.expr) {
                            (Some(alias), _) => alias.eq_ignore_ascii_case(name),
                            (None, Expr::Column(column)) => column.eq_ignore_ascii_case(name),
                            (None, _) => false,
                        })?;
                let columns = Self::of(subquery.from.as_ref())?;
                static_type(
                    &target.expr,
                    &Typing {
                        columns: &columns,
                        memo,
                    },
                )
            }
        }
    }
}

/// The column types of a check ([`check_static_types`]) with the types
/// already found in it.
struct Typing<'c, 'q> {
    /// The row source's column types.
    columns: &'c ColumnTypes<'q>,
    /// Each expression's type, once found.
    memo: &'c TypeMemo,
}

/// The [`static_type`] and [`comparison_type`] of each expression a check
/// has typed, by address, so each is found once per check.
///
/// Each node's type reads its operands' types, and the check judges every
/// node (operands first), so without it a chain of N operations typed its
/// operands N times over (quadratic), and a subquery column referenced N
/// times typed the subquery's target N times. The expressions are borrowed
/// for the whole check, so an address names one node throughout.
#[derive(Default)]
struct TypeMemo {
    static_types: std::cell::RefCell<std::collections::HashMap<*const Expr, Option<&'static str>>>,
    comparison_types:
        std::cell::RefCell<std::collections::HashMap<*const Expr, Option<&'static str>>>,
}

impl TypeMemo {
    /// The type `types` holds for `expr`, found by `find` the first time.
    fn remember(
        &self,
        types: &std::cell::RefCell<std::collections::HashMap<*const Expr, Option<&'static str>>>,
        expr: &Expr,
        find: impl FnOnce() -> Option<&'static str>,
    ) -> Option<&'static str> {
        let key = std::ptr::from_ref(expr);
        if let Some(found) = types.borrow().get(&key) {
            return *found;
        }
        // Not borrowed while `find` runs: it types the operands first.
        let found = find();
        types.borrow_mut().insert(key, found);
        found
    }
}

/// The type of `expr` as far as it is known before any row is read: a
/// column of `columns` (its declared type), an attribute of a structured
/// type, or a function call whose result type is known
/// ([`comparison_type`]). `None` for anything else.
fn static_type(expr: &Expr, typing: &Typing<'_, '_>) -> Option<&'static str> {
    typing.memo.remember(&typing.memo.static_types, expr, || {
        static_type_of(expr, typing)
    })
}

/// [`static_type`], not remembered.
fn static_type_of(expr: &Expr, typing: &Typing<'_, '_>) -> Option<&'static str> {
    match expr {
        Expr::Column(name) => typing.columns.get(name, typing.memo),
        Expr::Attribute { operand, name } => struct_attributes(static_type(operand, typing)?)?
            .iter()
            .find(|(attribute, _)| attribute.eq_ignore_ascii_case(name))
            .map(|(_, ty)| *ty),
        Expr::Paren(inner) => static_type(inner, typing),
        // A call's type from the function registry (#3581), so
        // `units(position).nope` is refused as `amount` has no `nope`.
        Expr::Function(_) => comparison_type(expr, typing),
        _ => None,
    }
}

/// The static type of each of `query`'s targets, as bean-query's compiler
/// gives it ([`comparison_type`]): `object` for a metadata value, `inventory`
/// for `convert(sum(position), 'USD')`, `None` where it is not known before
/// any row is read. `None` for the whole query when its columns are not its
/// targets one for one: a `*` target, or a `PIVOT BY`.
///
/// What the text and CSV writers pick each column's renderer by, as
/// bean-query picks it by the column's type, not by its first value's
/// (#3622).
pub(super) fn target_types(query: &crate::ast::SelectQuery) -> Option<Vec<Option<&'static str>>> {
    if query.pivot_by.is_some()
        || query
            .targets
            .iter()
            .any(|target| matches!(target.expr, Expr::Wildcard))
    {
        return None;
    }
    let columns = ColumnTypes::of(query.from.as_ref()).unwrap_or(ColumnTypes::Table(&[]));
    let memo = TypeMemo::default();
    let typing = Typing {
        columns: &columns,
        memo: &memo,
    };
    Some(
        query
            .targets
            .iter()
            .map(|target| comparison_type(&target.expr, &typing))
            .collect(),
    )
}

/// Refuse an attribute its structured operand does not have, before any
/// row is read, as bean-query's compiler does (Q-6 of the deliberate
/// differences, now gone).
///
/// `entry.naration` was a NULL in every row, so a misspelled attribute hid;
/// it is now `structured type transaction has no attribute 'naration'`,
/// even when no row matches. `columns` are the row source's column types:
/// the operand's type is known when it is one of them (a subquery's column
/// included: `SELECT e.naration FROM (SELECT entry AS e)`), or an attribute
/// of a known structured type (`entry.date.yr`, `open.nope`). Anything else
/// (most function results, a metadata map) is left to
/// [`Executor::eval_attribute`]. An attribute that exists but holds nothing
/// (a transaction with no payee) is NULL, not an error, as there.
///
/// A comparison or a `BETWEEN` bean-query has no operator for is refused
/// here too, see [`refuse_comparison`] and [`refuse_between`], and so is a
/// `*` argument to any function but `count`: bean-query's grammar takes
/// `fname '(' '*' ')'` for every function and only `count(*)` has a
/// signature for it, so `sum(*)` is `no function matches "sum(*)" name and
/// argument types` (#2880). A window call (an rledger extension) takes `*`
/// only for `count` too.
///
/// So is a call bean-query has no function for, see [`refuse_call`]: an
/// unknown name, a number of arguments the function does not take, or
/// arguments of types it does not take.
///
/// The expressions are judged as bean-query compiles them, each one's
/// operands before it, so a query wrong in two places fails with the error
/// bean-query reports: `(date = 'x') = TRUE` names `equal(date, str)`, not
/// the outer `equal(bool, bool)`.
///
/// # Errors
///
/// [`QueryError::Type`] for an attribute its operand's structured type
/// lacks, [`QueryError::OperatorNotSupported`] or
/// [`QueryError::BetweenNotSupported`] for a comparison between types that
/// cannot be compared, [`QueryError::UnknownFunction`] naming a call such as
/// `sum(*)` or `dect(int)` (its name lower-cased): the first of these.
pub(super) fn check_static_types<'e>(
    exprs: impl IntoIterator<Item = &'e Expr>,
    columns: &ColumnTypes<'_>,
) -> Result<(), QueryError> {
    let memo = TypeMemo::default();
    let typing = &Typing {
        columns,
        memo: &memo,
    };
    let mut refused = None;
    let mut note = |expr: &Expr| {
        if refused.is_some() {
            return;
        }
        let call = match expr {
            Expr::Function(call) => Some((&call.name, &call.args)),
            Expr::Window(call) => Some((&call.name, &call.args)),
            _ => None,
        };
        if let Some((name, args)) = call
            && !name.eq_ignore_ascii_case("count")
            && args.iter().any(|a| matches!(a, Expr::Wildcard))
        {
            refused = Some(super::signatures::no_function_matches(name, ["*"]));
        } else if let Expr::Function(call) = expr {
            refused = refuse_call(call, typing);
        } else if let Expr::Attribute { operand, name } = expr
            && let Some(type_name) = static_type(operand, typing)
            && let Some(attributes) = struct_attributes(type_name)
            && !attributes
                .iter()
                .any(|(attribute, _)| attribute.eq_ignore_ascii_case(name))
        {
            refused = Some(no_such_attribute(type_name, name));
        } else if let Expr::BinaryOp(op) = expr {
            refused = refuse_comparison(op, typing).or_else(|| arithmetic_type(op, typing).err());
        } else if let Expr::UnaryOp(op) = expr {
            refused = negation_type(op, typing).err();
        } else if let Expr::Between { value, low, high } = expr {
            refused = refuse_between(value, low, high, typing);
        }
    };
    for expr in exprs {
        super::visit_expr_post_order(expr, &mut note);
    }
    refused.map_or(Ok(()), Err)
}

/// bean-query's name of an arithmetic operator (its AST class,
/// lower-cased), or `None` for an operator that is not arithmetic.
const fn arithmetic_name(op: BinaryOperator) -> Option<&'static str> {
    Some(match op {
        BinaryOperator::Add => "add",
        BinaryOperator::Sub => "sub",
        BinaryOperator::Mul => "mul",
        BinaryOperator::Div => "div",
        BinaryOperator::Mod => "mod",
        _ => return None,
    })
}

/// The type of an arithmetic operation (`+ - * / %`) before any row is read,
/// as bean-query's compiler gives it ([`super::signatures::binary_operator_type`],
/// #3583): `number * 2` is a `decimal`, so `number * 2 = 'x'` is refused as
/// `number = 'x'` is. `Ok(None)` when `op` is no arithmetic operation, or an
/// operand's type is not known here ([`comparison_type`]), which leaves it to
/// run.
///
/// # Errors
///
/// [`QueryError::OperatorNotSupported`] for an operation bean-query has no
/// signature for, naming its operand types as it does: `TRUE + 1` is
/// `operator "add(bool, int)" not supported`, `number + NULL` is
/// `add(decimal, NULL)`. Here these failed per row ("arithmetic requires
/// numeric values") or, with a NULL, answered NULL.
fn arithmetic_type(
    op: &crate::ast::BinaryOp,
    typing: &Typing<'_, '_>,
) -> Result<Option<&'static str>, QueryError> {
    let Some(name) = arithmetic_name(op.op) else {
        return Ok(None);
    };
    let (Some(left), Some(right)) = (
        comparison_type(&op.left, typing),
        comparison_type(&op.right, typing),
    ) else {
        return Ok(None);
    };
    super::signatures::binary_operator_type(name, left, right)
        .map(Some)
        .map_err(|(left, right)| QueryError::OperatorNotSupported {
            op: name.to_string(),
            left: left.to_string(),
            right: right.to_string(),
        })
}

/// The type of `-x` before any row is read, as bean-query's compiler gives
/// it ([`super::signatures::unary_operator_type`], #3583): `x`'s, an `int`
/// for a `bool`. `Ok(None)` when `op` is no negation or `x`'s type is not
/// known here.
///
/// # Errors
///
/// [`QueryError::UnaryOperatorNotSupported`] for a negation of any other
/// type, as bean-query refuses it: `-'x'` is `operator "neg(str)" not
/// supported`, and so are `-NULL` (`neg(NULL)`) and the negation of a
/// metadata value, which it does not cast (`neg(object)`).
fn negation_type(
    op: &crate::ast::UnaryOp,
    typing: &Typing<'_, '_>,
) -> Result<Option<&'static str>, QueryError> {
    if op.op != crate::ast::UnaryOperator::Neg {
        return Ok(None);
    }
    let Some(operand) = comparison_type(&op.operand, typing) else {
        return Ok(None);
    };
    super::signatures::unary_operator_type("neg", operand)
        .map(Some)
        .ok_or_else(|| QueryError::UnaryOperatorNotSupported {
            op: "neg".to_string(),
            operand: operand.to_string(),
        })
}

/// bean-query's name of a comparison operator (its AST class, lower-cased),
/// or `None` for an operator that is no comparison.
const fn comparison_name(op: BinaryOperator) -> Option<&'static str> {
    Some(match op {
        BinaryOperator::Eq => "equal",
        BinaryOperator::Ne => "notequal",
        BinaryOperator::Lt => "less",
        BinaryOperator::Le => "lesseq",
        BinaryOperator::Gt => "greater",
        BinaryOperator::Ge => "greatereq",
        _ => return None,
    })
}

/// Whether `expr` is a value with no type of its own until a row is read:
/// one metadata value, which may be a string on one entry and a number on
/// the next. bean-query types these `object`: a call every signature of
/// which (for its number of arguments) gives one in the function registry
/// ([`super::signatures::returns_object`]: `meta`, `entry_meta`,
/// `any_meta`, `getitem`, the two-argument `open_meta` / `commodity_meta` /
/// `currency_meta`, rledger's `posting_meta` and `get`), and a subscript,
/// which is `getitem`. So is `first`, `last`, `min` or `max` of one, whose
/// type there is its argument's.
///
/// The one test both halves of the comparison rule use: the compile-time
/// refusal ([`refuse_comparison`]) lets such an operand meet any type it
/// can be cast to, and [`Executor::binary_op_on_operands`] casts it, so the
/// two cannot disagree about which operands those are.
///
/// The evaluator asks this of both operands of every comparison and
/// arithmetic operation on every row, so the answer for the operands most
/// are made of (a column, a literal, another operation) is inlined into it,
/// and a call's is read off a filter of the function names
/// (`may_be_untyped` in `signatures.rs`) before any signature is. Always
/// inlined: out of line, its call cost more than the answer (it recurses
/// through [`is_untyped_call`], which `#[inline]` alone did not cross).
#[allow(clippy::inline_always)]
#[inline(always)]
pub(super) fn is_untyped(expr: &Expr) -> bool {
    match expr {
        // Nearly every call, answered without reading a signature.
        Expr::Function(call) if !super::signatures::may_be_untyped(&call.name) => false,
        Expr::Paren(_) | Expr::Subscript { .. } | Expr::Function(_) => is_untyped_call(expr),
        _ => false,
    }
}

/// [`is_untyped`] of a parenthesized expression, a subscript or a call.
fn is_untyped_call(expr: &Expr) -> bool {
    use super::signatures::{returns_first_argument, returns_object};
    match expr {
        Expr::Paren(inner) => is_untyped(inner),
        Expr::Subscript { .. } => true,
        Expr::Function(call) => match call.args.as_slice() {
            [arg] if returns_first_argument(&call.name, 1) => is_untyped(arg),
            args => returns_object(&call.name, args.len()),
        },
        _ => false,
    }
}

/// The type bean-query's compiler gives `expr` when it picks a comparison
/// operator, as far as it is known before any row is read: `object` for an
/// untyped metadata value ([`is_untyped`]), a literal's type (`NULL` for
/// `NULL`), `bool` for a comparison or a logical operation, a column's or an
/// attribute's declared type ([`static_type`]), and a function's result
/// type as bean-query's function registry gives it for its arguments' types
/// ([`super::signatures::function_type`], #3581), and an arithmetic
/// operation's as bean-query's operator registry gives it
/// ([`arithmetic_type`], [`negation_type`], #3583). `None` when it is not
/// known here (a function result that depends on an argument whose type is
/// not known, arithmetic on one), which leaves the comparison to run.
///
/// Not `id`: its type is `int` here and `str` there (a hash), so judging it
/// would refuse `id = 'x'`, which bean-query runs. Not a double-quoted
/// string either: it may name a column (`"date"`, #2596), which is only
/// settled once the row source is.
fn comparison_type(expr: &Expr, typing: &Typing<'_, '_>) -> Option<&'static str> {
    typing
        .memo
        .remember(&typing.memo.comparison_types, expr, || {
            comparison_type_of(expr, typing)
        })
}

/// [`comparison_type`], not remembered.
fn comparison_type_of(expr: &Expr, typing: &Typing<'_, '_>) -> Option<&'static str> {
    use crate::ast::{QuoteStyle, UnaryOperator};
    if is_untyped(expr) {
        return Some("object");
    }
    match expr {
        Expr::Literal(literal) => Some(match literal {
            Literal::String(s) if s.quote() == Some(QuoteStyle::Double) => return None,
            Literal::String(_) => "str",
            Literal::Integer(_) => "int",
            Literal::Number(_) => "decimal",
            Literal::Date(_) => "date",
            Literal::Boolean(_) => "bool",
            Literal::Null => "NULL",
        }),
        Expr::Paren(inner) => comparison_type(inner, typing),
        Expr::UnaryOp(op) => match op.op {
            UnaryOperator::Neg => negation_type(op, typing).ok().flatten(),
            UnaryOperator::Not | UnaryOperator::IsNull | UnaryOperator::IsNotNull => Some("bool"),
        },
        Expr::BinaryOp(op) if arithmetic_name(op.op).is_some() => {
            arithmetic_type(op, typing).ok().flatten()
        }
        Expr::BinaryOp(op) => matches!(
            op.op,
            BinaryOperator::Eq
                | BinaryOperator::Ne
                | BinaryOperator::Lt
                | BinaryOperator::Le
                | BinaryOperator::Gt
                | BinaryOperator::Ge
                | BinaryOperator::Regex
                | BinaryOperator::NotRegex
                | BinaryOperator::In
                | BinaryOperator::NotIn
                | BinaryOperator::And
                | BinaryOperator::Or
        )
        .then_some("bool"),
        Expr::Between { .. } => Some("bool"),
        Expr::Function(call) => {
            let args: Vec<Option<&'static str>> = call
                .args
                .iter()
                .map(|arg| match arg {
                    Expr::Wildcard => Some("*"),
                    arg => comparison_type(arg, typing),
                })
                .collect();
            super::signatures::function_type(&call.name, &args)
        }
        Expr::Column(name) if name.eq_ignore_ascii_case("id") => None,
        _ => static_type(expr, typing),
    }
}

/// Refuse a call bean-query has no function for, before any row is read,
/// as its compiler does (`_function`): `no function matches "dect(bool,
/// bool)" name and argument types`
/// ([`super::signatures::no_function_matches`]), naming each argument's
/// static type ([`comparison_type`]).
///
/// Refused: a name [`super::signatures::FUNCTIONS`] does not have, a number
/// of arguments the function does not take
/// ([`super::signatures::takes_argument_count`]), and arguments of types
/// none of its signatures takes ([`super::signatures::has_signature`]),
/// rledger's own (`number(position)`, `joinstr(str, int)`) included. Each
/// argument's type must be known here; a call with one that is not (a
/// column of a created table, `id`) is left to run, where the evaluator
/// refuses it in the same words
/// ([`Executor::evaluate_function_on_values`]).
///
/// Not refused: a call of a number of arguments the function takes, one of
/// them `NULL` or an untyped metadata value (`object`). bean-query refuses
/// these (`length(nonetype)`, `sum(object)`); rledger reads such an
/// argument by its value on each row, so `sum(meta('n'))` sums the numbers
/// and `length(NULL)` is NULL (compatibility.md Q-42).
///
/// `test_static_call_refusals_are_refused_by_the_evaluator` holds the
/// evaluator to this: every count and every combination of argument types it
/// samples that this refuses, the evaluator refuses too, so a metadata value
/// of a refused type is refused when its row is read.
fn refuse_call(call: &crate::ast::FunctionCall, typing: &Typing<'_, '_>) -> Option<QueryError> {
    use super::signatures::{has_signature, no_function_matches, takes_argument_count};
    let takes_count = takes_argument_count(&call.name, call.args.len());
    let args = call
        .args
        .iter()
        .map(|arg| comparison_type(arg, typing))
        .collect::<Option<Vec<&'static str>>>()?;
    if takes_count && args.iter().any(|ty| matches!(*ty, "NULL" | "object")) {
        return None;
    }
    (!has_signature(&call.name, &args)).then(|| no_function_matches(&call.name, args))
}

/// Refuse a comparison bean-query has no operator for, before any row is
/// read, as its compiler does (#3507).
///
/// bean-query 0.2.0 defines `=`, `!=`, `<`, `<=`, `>` and `>=` on exactly
/// these pairs of types (`query_compile.py`, `_intypes`): `int` and
/// `decimal` in any combination, `date` with `date`, `str` with `str`. Any
/// other pair is refused, two of the same type included: `date =
/// '2024-03-01'` is `operator "equal(date, str)" not supported` there, and
/// `(number > 0) = TRUE` is `operator "equal(bool, bool)" not supported`.
/// Here the first answered FALSE on every row (and `!=` TRUE), so a quoted
/// date silently matched nothing; equality on two amounts, positions,
/// inventories, sets or maps was FALSE even for a value and itself, as
/// `values_equal` has no arm for them.
///
/// An untyped metadata value (`object`) meets a `str`, `int`, `decimal` or
/// `date`: bean-query casts it to that type (`compiler.py`, `_binaryop`),
/// which [`Executor::binary_op_on_operands`] does when the row is read. Its
/// cast to `bool` leaves a `bool` pair, refused under that name (`equal(bool,
/// bool)`), and a type with no cast (an amount, a position, `NULL`, another
/// metadata value) is refused as `object`: `operator "equal(object,
/// position)" not supported`.
///
/// An operand whose type is not known here ([`comparison_type`]) is left to
/// [`Executor::values_equal`] and [`Executor::compare_values`], which judge
/// by value. `IN` is not checked at all: bean-query does not check it
/// either, and `date IN ('2024-03-01', 'x')` is FALSE there.
fn refuse_comparison(op: &crate::ast::BinaryOp, typing: &Typing<'_, '_>) -> Option<QueryError> {
    let name = comparison_name(op.op)?;
    let left = comparison_type(&op.left, typing)?;
    let right = comparison_type(&op.right, typing)?;
    let refuse = |left: &str, right: &str| {
        Some(QueryError::OperatorNotSupported {
            op: name.to_string(),
            left: left.to_string(),
            right: right.to_string(),
        })
    };
    match (left, right) {
        ("object", "object") => refuse(left, right),
        ("object", "bool") | ("bool", "object") => refuse("bool", "bool"),
        ("object", other) | (other, "object")
            if matches!(other, "str" | "int" | "decimal" | "date") =>
        {
            None
        }
        ("object", _) | (_, "object") => refuse(left, right),
        _ if comparable(&[left, right]) => None,
        _ => refuse(left, right),
    }
}

/// Whether bean-query compares values of `types` with one another: all
/// numbers (`int` and `decimal` in any mix), all dates, or all strings
/// (`query_compile.py`, `_intypes` and `_comparable`).
fn comparable(types: &[&str]) -> bool {
    let all = |ok: &dyn Fn(&str) -> bool| types.iter().all(|t| ok(t));
    all(&|t| matches!(t, "int" | "decimal")) || all(&|t| t == "date") || all(&|t| t == "str")
}

/// Refuse a `BETWEEN` bean-query has no operator for, before any row is
/// read: its three operands must all be numbers, all dates or all strings
/// (`_comparable`), so `date BETWEEN '2024-01-01' AND '2024-12-31'` is
/// `operator "date BETWEEN str AND str" not supported` there. It failed here
/// per row with `cannot compare values`.
///
/// Deliberately more lenient than bean-query on one point: an untyped
/// metadata value is cast to the other operands' type per row
/// ([`Executor::between_operands`]), as in a comparison, where bean-query's
/// `_between` does no cast and refuses `entry_meta('n') BETWEEN 1 AND 10`
/// (`object BETWEEN int AND int`). `x BETWEEN a AND b` is `x >= a AND x <=
/// b`, and those two comparisons cast the metadata value there, so this
/// answers what they answer (compatibility.md Q-31). The metadata operands
/// meet only a type they can be cast to; the others must still be
/// comparable, and three metadata values are refused as there. An operand
/// whose type is not known here is left to run.
fn refuse_between(
    value: &Expr,
    low: &Expr,
    high: &Expr,
    typing: &Typing<'_, '_>,
) -> Option<QueryError> {
    let types = [
        comparison_type(value, typing)?,
        comparison_type(low, typing)?,
        comparison_type(high, typing)?,
    ];
    let typed: Vec<&str> = types.iter().copied().filter(|t| *t != "object").collect();
    // Every comparable type is one a metadata value can be cast to; three
    // metadata values have no type to be cast to, as two do not in a
    // comparison.
    let allowed = !typed.is_empty() && comparable(&typed);
    (!allowed).then(|| QueryError::BetweenNotSupported {
        value: types[0].to_string(),
        low: types[1].to_string(),
        high: types[2].to_string(),
    })
}

/// Columns a `FROM` filter can read with one value per transaction: the
/// entry's own, which every posting row of a transaction shares.
///
/// An allowlist on purpose. A filter reading only these is evaluated once per
/// transaction and keeps or drops it whole; any other filter is evaluated per
/// posting and filters rows. Leaving an entry column off this list only costs
/// an evaluation per posting, with the same answer; putting a posting column
/// on it brings back #2414, where the first posting answered for all of them.
/// `filename`, `lineno` and `meta` are absent: on a posting row they are the
/// posting's. `from_filter_column_lists_match_the_executor` checks this list
/// against the row evaluator's columns.
pub(super) const FROM_ENTRY_COLUMNS: &[&str] = &[
    "date",
    "year",
    "month",
    "day",
    "flag",
    "payee",
    "narration",
    "description",
    "tags",
    "links",
    "accounts",
    "type",
    "id",
    "entry",
];

/// Does this `FROM` filter read anything that differs between the postings of
/// one transaction (#2414)?
///
/// beanquery compiles the `FROM` expression into the `WHERE` clause
/// (`compiler.py`, `_select`: `c_where = EvalAnd([c_from_expr, c_where])`), so
/// on the posting sources a posting column in it filters rows, after
/// `OPEN` / `CLOSE` / `CLEAR` have rewritten the stream. A filter that reads
/// only entry columns gives every row of a transaction the same answer, which
/// is why evaluating it once per transaction is the same thing.
pub(super) fn from_filter_reads_postings(expr: &Expr) -> bool {
    match expr {
        Expr::Column(name) => !FROM_ENTRY_COLUMNS
            .iter()
            .any(|c| c.eq_ignore_ascii_case(name)),
        Expr::Function(func) => match func.name.to_uppercase().as_str() {
            // Asks about the whole entry; its argument is a pattern, and a
            // bare word there is the pattern, not a column.
            "HAS_ACCOUNT" => false,
            // Read the row's posting metadata (`ENTRY_META` reads the entry's).
            "META" | "POSTING_META" | "ANY_META" => true,
            _ => func.args.iter().any(from_filter_reads_postings),
        },
        Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
            from_filter_reads_postings(operand)
        }
        Expr::BinaryOp(op) => {
            from_filter_reads_postings(&op.left) || from_filter_reads_postings(&op.right)
        }
        Expr::UnaryOp(op) => from_filter_reads_postings(&op.operand),
        Expr::Paren(inner) => from_filter_reads_postings(inner),
        Expr::Between { value, low, high } => {
            from_filter_reads_postings(value)
                || from_filter_reads_postings(low)
                || from_filter_reads_postings(high)
        }
        Expr::Set(items) => items.iter().any(from_filter_reads_postings),
        Expr::Literal(_) => false,
        // Neither belongs in a FROM filter; answering per posting is the
        // reading that cannot be wrong.
        Expr::Wildcard | Expr::Window(_) => true,
    }
}

/// Columns of a posting row that the entries `PRINT` prints do not have:
/// beanquery's `postings` columns that its `entries` table lacks, plus
/// rledger's own posting columns. Checked by the same test as
/// [`FROM_ENTRY_COLUMNS`].
pub(super) const POSTING_ONLY_COLUMNS: &[&str] = &[
    "account",
    "other_accounts",
    "position",
    "units",
    "cost",
    "weight",
    "balance",
    "account_balance",
    "number",
    "currency",
    "posting_flag",
    "cost_number",
    "cost_currency",
    "cost_date",
    "cost_label",
    "price",
    "has_cost",
    "location",
    "entry",
];

/// The first posting-only column this `PRINT` `FROM` filter reads, if any.
///
/// `PRINT` returns whole entries, and a posting predicate does not say which
/// entries to print, so both bean-query versions reject it: beanquery 0.2
/// compiles `PRINT`'s `FROM` against its `entries` table (`column "account"
/// not found in table "entries"`), beancount v2 against its FROM context. This
/// used to read the entry's first posting instead (#2414).
pub(super) fn print_filter_posting_column(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Column(name) => POSTING_ONLY_COLUMNS
            .iter()
            .any(|c| c.eq_ignore_ascii_case(name))
            .then_some(name.as_str()),
        Expr::Function(func) => {
            if func.name.eq_ignore_ascii_case("HAS_ACCOUNT") {
                None
            } else {
                func.args.iter().find_map(print_filter_posting_column)
            }
        }
        Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
            print_filter_posting_column(operand)
        }
        Expr::BinaryOp(op) => {
            print_filter_posting_column(&op.left).or_else(|| print_filter_posting_column(&op.right))
        }
        Expr::UnaryOp(op) => print_filter_posting_column(&op.operand),
        Expr::Paren(inner) => print_filter_posting_column(inner),
        Expr::Between { value, low, high } => print_filter_posting_column(value)
            .or_else(|| print_filter_posting_column(low))
            .or_else(|| print_filter_posting_column(high)),
        Expr::Set(items) => items.iter().find_map(print_filter_posting_column),
        Expr::Window(call) => call.args.iter().find_map(print_filter_posting_column),
        Expr::Literal(_) | Expr::Wildcard => None,
    }
}
