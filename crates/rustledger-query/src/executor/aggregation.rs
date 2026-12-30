//! Aggregation and grouping functions.

use rustc_hash::FxHashMap as HashMap;

use rust_decimal::Decimal;
use rustledger_core::{Amount, BookingMethod, Inventory, Position, Transaction};

use crate::ast::{Expr, Literal, Target};
use crate::error::QueryError;

use super::Executor;
use super::types::{KeyIndex, PostingContext, Row, TableRow, Value};

impl<'a> Executor<'a> {
    /// Whether `query` aggregates: a target holds an aggregate, or it has a
    /// `GROUP BY` or `HAVING`. Its rows are then groups, not one per source
    /// row.
    pub(super) fn is_aggregate_query(query: &crate::ast::SelectQuery) -> bool {
        query
            .targets
            .iter()
            .any(|t| Self::is_aggregate_expr(&t.expr))
            || query.group_by.is_some()
            || query.having.is_some()
    }

    /// Refuse an aggregate in a `WHERE` or `FROM` filter, as bean-query's
    /// compiler does (beanquery 0.2.0, `compiler.py`): `aggregates are not
    /// allowed in WHERE clause`. `WHERE count(*) > 1` answered an empty
    /// result (#2827).
    ///
    /// # Errors
    ///
    /// [`QueryError::Aggregation`] naming `clause`.
    pub(super) fn refuse_aggregate_in(expr: &Expr, clause: &str) -> Result<(), QueryError> {
        if Self::is_aggregate_expr(expr) {
            return Err(QueryError::Aggregation(format!(
                "aggregates are not allowed in {clause} clause"
            )));
        }
        Ok(())
    }

    /// Refuse an aggregate of an aggregate in a target, as bean-query's
    /// `_compile_targets` does (#2827).
    ///
    /// # Errors
    ///
    /// [`QueryError::Aggregation`].
    pub(super) fn refuse_aggregate_of_aggregate(expr: &Expr) -> Result<(), QueryError> {
        if Self::has_aggregate_of_aggregate(expr) {
            return Err(QueryError::Aggregation(
                "aggregates of aggregates are not allowed".to_string(),
            ));
        }
        Ok(())
    }

    /// Refuse a GROUP BY item that is an aggregate, or a reference (ordinal
    /// or name) to an aggregate target, as bean-query's `_compile_group_by`
    /// does. `GROUP BY count(*)` answered one row (#2827).
    ///
    /// # Errors
    ///
    /// [`QueryError::Aggregation`] naming the item.
    pub(super) fn refuse_aggregate_group(
        query: &crate::ast::SelectQuery,
        column: &Expr,
    ) -> Result<(), QueryError> {
        // A reference to a target, by 1-based position or by name. An
        // out-of-range position is reported where it is resolved.
        let referenced = match column {
            Expr::Literal(Literal::Integer(n)) => usize::try_from(*n)
                .ok()
                .and_then(|n| n.checked_sub(1))
                .and_then(|i| query.targets.get(i))
                .map(|t| &t.expr),
            Expr::Column(name) => query
                .targets
                .iter()
                // The last target of that name, as a map of names keeps it.
                .rfind(|t| {
                    t.alias
                        .as_ref()
                        .is_some_and(|alias| alias.to_uppercase() == name.to_uppercase())
                })
                .map(|t| &t.expr),
            _ => None,
        };
        let refuse = |message: String| Err(QueryError::Aggregation(message));
        match referenced {
            Some(target) if Self::is_aggregate_expr(target) => refuse(format!(
                "GROUP-BY expressions may not reference aggregates: \"{column}\""
            )),
            Some(_) => Ok(()),
            None if Self::is_aggregate_expr(column) => refuse(format!(
                "GROUP-BY expressions may not be aggregates: \"{column}\""
            )),
            None => Ok(()),
        }
    }

    /// Refuse an aggregate query that computes a non-aggregate expression
    /// that is not one of its groups, as bean-query's compiler does
    /// (beanquery 0.2.0, `_select` after `_compile_order_by`). Such a column
    /// has no one value per group: rledger showed the group's first row's,
    /// so `SELECT account, sum(position) GROUP BY year` labelled each year's
    /// total with one of its accounts (#3570).
    ///
    /// Judged from the query alone, before any row is read, as bean-query
    /// compiles it. The targets are the SELECT columns, a `*` expanded to
    /// `wildcard_columns` (the row source's wildcard columns); each GROUP BY
    /// item resolves to one of them as in `_compile_group_by`: an integer is
    /// a 1-based index, a name that is a target's name exactly is that
    /// target (the last of that name, bean-query's dict of names), anything
    /// else the first target computing the same expression
    /// ([`super::same_expression`]), or a new, invisible target. An ORDER BY
    /// item resolves the same way, except that its new target may be an
    /// aggregate. Every non-aggregate target, visible or not, must then be a
    /// group. With no GROUP BY, the groups are the non-aggregate SELECT
    /// columns (implicit grouping, #575), so only an ORDER BY can miss.
    ///
    /// An expression it compiles that reads a column the row source lacks
    /// (`is_column` says which it has) is refused as unknown, as bean-query's
    /// compiler refuses it, rather than as a target missing from GROUP BY:
    /// `SELECT account AS "Acct" ... GROUP BY Acct` names no target and no
    /// column. An ORDER BY index out of range is left to the sort, which
    /// reports it.
    ///
    /// # Errors
    ///
    /// [`QueryError::UnknownColumn`] for a column the row source lacks,
    /// [`QueryError::GroupByInvalidIndex`] for a GROUP BY index that is no
    /// SELECT column, [`QueryError::GroupByMissingTargets`] naming every
    /// target missing from the groups.
    pub(super) fn check_group_by_coverage<C: AsRef<str>>(
        &self,
        query: &crate::ast::SelectQuery,
        wildcard_columns: &[C],
        is_column: impl Fn(&str) -> bool,
    ) -> Result<(), QueryError> {
        if !Self::is_aggregate_query(query) {
            return Ok(());
        }
        let known = |expr: &Expr| {
            let mut unknown = None;
            super::visit_expr(expr, &mut |e| {
                if let Expr::Column(name) = e
                    && unknown.is_none()
                    && !is_column(name)
                {
                    unknown = Some(name.clone());
                }
            });
            unknown.map_or(Ok(()), |name| Err(QueryError::UnknownColumn(name)))
        };
        // (expression, name, aggregate), the visible targets first. A
        // wildcard column is the column itself, named by it.
        let mut targets: Vec<(Expr, Option<String>, bool)> = Vec::new();
        for target in &query.targets {
            if matches!(target.expr, Expr::Wildcard) {
                targets.extend(
                    wildcard_columns
                        .iter()
                        .map(|c| c.as_ref().to_string())
                        .map(|c| (Expr::Column(c.clone()), Some(c), false)),
                );
            } else {
                let name = target
                    .alias
                    .clone()
                    .unwrap_or_else(|| self.target_header(target));
                known(&target.expr)?;
                let aggregate = Self::is_aggregate_expr(&target.expr);
                Self::refuse_mixed_target(&target.expr)?;
                targets.push((target.expr.clone(), Some(name), aggregate));
            }
        }
        let visible = targets.len();
        // A name is the last visible target of that name, as bean-query's
        // `{target.name: index ...}` keeps the last.
        let by_name = |targets: &[(Expr, Option<String>, bool)], name: &str| {
            targets[..visible]
                .iter()
                .rposition(|(_, n, _)| n.as_deref() == Some(name))
        };
        // The first target computing `expr`, appended as an invisible one if
        // none does.
        let by_expression = |targets: &mut Vec<(Expr, Option<String>, bool)>, expr: &Expr| {
            known(expr)?;
            Ok::<_, QueryError>(
                targets
                    .iter()
                    .position(|(e, _, _)| super::same_expression(e, expr))
                    .unwrap_or_else(|| {
                        targets.push((expr.clone(), None, Self::is_aggregate_expr(expr)));
                        targets.len() - 1
                    }),
            )
        };

        let mut groups: Vec<usize> = Vec::new();
        if let Some(group_by) = &query.group_by {
            for item in group_by {
                let index = match item {
                    Expr::Literal(Literal::Integer(n)) => usize::try_from(*n)
                        .ok()
                        .and_then(|n| n.checked_sub(1))
                        .filter(|&i| i < visible)
                        .ok_or_else(|| QueryError::GroupByInvalidIndex(n.to_string()))?,
                    Expr::Column(name) => match by_name(&targets, name) {
                        Some(i) => i,
                        None => by_expression(&mut targets, item)?,
                    },
                    _ => by_expression(&mut targets, item)?,
                };
                groups.push(index);
            }
        } else {
            groups.extend((0..visible).filter(|&i| !targets[i].2));
        }
        if let Some(having) = &query.having {
            self.check_having(having, &targets[..visible], &known, &is_column)?;
        }
        for spec in query.order_by.iter().flatten() {
            match &spec.expr {
                Expr::Literal(Literal::Integer(n)) => {
                    if !usize::try_from(*n).is_ok_and(|n| (1..=visible).contains(&n)) {
                        return Ok(());
                    }
                }
                Expr::Column(name) if by_name(&targets, name).is_some() => {}
                expr => {
                    by_expression(&mut targets, expr)?;
                }
            }
        }

        let missing: Vec<String> = targets
            .iter()
            .enumerate()
            .filter(|(i, (_, _, aggregate))| !aggregate && !groups.contains(i))
            .map(|(_, (_, name, _))| name.clone().unwrap_or_else(|| "None".to_string()))
            .collect();
        if missing.is_empty() {
            Ok(())
        } else {
            Err(QueryError::GroupByMissingTargets(missing))
        }
    }

    /// Refuse a HAVING clause that is not an aggregate expression, as
    /// bean-query's compiler does (`_compile_group_by`, `the HAVING clause
    /// must be an aggregate expression`), and one that reads a column
    /// outside its aggregates that is not a SELECT column, which bean-query
    /// runs (#3573).
    ///
    /// `targets` are the visible targets of [`Self::check_group_by_coverage`]
    /// (expression, name, aggregate), whose non-aggregates are all groups by
    /// now.
    ///
    /// A column outside the aggregates is read the way the HAVING evaluator
    /// reads it (`evaluate_having_expr`): a name that is a SELECT column, its
    /// alias or its name, is that column's value for the group, so an alias
    /// of an aggregate (`COUNT(*) AS cnt ... HAVING cnt > 1`, an rledger
    /// extension: bean-query has no such column) makes the clause an
    /// aggregate one. Under a non-aggregate function (`length(account)`) the
    /// evaluator reads the column off the group's first row instead, so there
    /// it must be a SELECT column that is that column itself, a group.
    ///
    /// Stricter than bean-query, deliberately: it evaluates such a column on
    /// the last row its scan read, the last posting of the whole table (even
    /// one WHERE dropped), for every group alike: `value = c_expr(context)`
    /// after the scan in `query_execute.py`. So the HAVING clause
    /// `sum(number) > number` compares every group with one arbitrary
    /// posting, and a test
    /// `account = 'Assets:B'` beside an aggregate keeps every group or none,
    /// by what the ledger's last posting is. That answer depends on row
    /// order, so rledger refuses the column rather than copying it
    /// (compatibility.md Q-29, `aggregate_target_having_rules_test.rs`).
    ///
    /// # Errors
    ///
    /// [`QueryError::UnknownColumn`] for a column that is neither a SELECT
    /// column nor one of the row source's, [`QueryError::Aggregation`] for
    /// the two refusals.
    fn check_having(
        &self,
        having: &Expr,
        targets: &[(Expr, Option<String>, bool)],
        known: &impl Fn(&Expr) -> Result<(), QueryError>,
        is_column: &impl Fn(&str) -> bool,
    ) -> Result<(), QueryError> {
        let target = |name: &str| {
            targets
                .iter()
                .rfind(|(_, n, _)| n.as_deref().is_some_and(|n| n.eq_ignore_ascii_case(name)))
        };
        let mut aggregate = false;
        let mut stray = None;
        for (name, under_call) in Self::columns_outside_aggregates(having) {
            match target(name) {
                Some((_, _, true)) if !under_call => aggregate = true,
                Some((Expr::Column(column), _, false)) if column.eq_ignore_ascii_case(name) => {}
                Some(_) if !under_call => {}
                _ if !is_column(name) => return Err(QueryError::UnknownColumn(name.to_string())),
                _ => {
                    stray.get_or_insert(name);
                }
            }
        }
        let mut aggregates = Vec::new();
        Self::collect_top_aggregates(having, &mut aggregates);
        for call in &aggregates {
            known(call)?;
        }
        if !aggregate && aggregates.is_empty() {
            return Err(QueryError::Aggregation(
                "the HAVING clause must be an aggregate expression".to_string(),
            ));
        }
        match stray {
            Some(name) => Err(QueryError::Aggregation(format!(
                "HAVING reads \"{name}\" outside an aggregate, and it is not a SELECT column: \
                 it has no one value per group"
            ))),
            None => Ok(()),
        }
    }

    /// Refuse a target that reads a column beside an aggregate (`number +
    /// sum(number)`): it has no one value per group, and rledger read the
    /// group's first row (#3573). bean-query refuses it as it compiles each
    /// target (`_compile_targets`), a constant beside an aggregate
    /// (`sum(number) + 1`) being fine.
    ///
    /// Called target by target where the targets' other compile-time checks
    /// run (`execute_select_with_origins`), so an earlier target's refusal
    /// comes before a later target's, and before the WHERE clause's, as
    /// there; and by [`Self::check_group_by_coverage`].
    ///
    /// # Errors
    ///
    /// [`QueryError::Aggregation`] for a mixed target.
    pub(super) fn refuse_mixed_target(expr: &Expr) -> Result<(), QueryError> {
        if Self::is_aggregate_expr(expr) && !Self::columns_outside_aggregates(expr).is_empty() {
            return Err(QueryError::Aggregation(
                "mixed aggregates and non-aggregates are not allowed".to_string(),
            ));
        }
        Ok(())
    }

    /// The columns `expr` reads outside its aggregates, each with whether a
    /// non-aggregate function call encloses it, as bean-query's
    /// `get_columns_and_aggregates` collects them: nothing under an
    /// aggregate call counts. `number + sum(number)` reads `number`;
    /// `sum(number) + 1` reads nothing.
    fn columns_outside_aggregates(expr: &Expr) -> Vec<(&str, bool)> {
        fn walk<'e>(expr: &'e Expr, under_call: bool, found: &mut Vec<(&'e str, bool)>) {
            match expr {
                Expr::Column(name) => found.push((name, under_call)),
                Expr::Function(func) if Executor::is_aggregate_function(&func.name) => {}
                Expr::Function(func) => func.args.iter().for_each(|a| walk(a, true, found)),
                Expr::Window(call) => {
                    let partition = call.over.partition_by.iter().flatten();
                    let order = call.over.order_by.iter().flatten().map(|o| &o.expr);
                    call.args
                        .iter()
                        .chain(partition)
                        .chain(order)
                        .for_each(|a| walk(a, true, found));
                }
                Expr::BinaryOp(op) => {
                    walk(&op.left, under_call, found);
                    walk(&op.right, under_call, found);
                }
                Expr::UnaryOp(op) => walk(&op.operand, under_call, found),
                Expr::Paren(inner) => walk(inner, under_call, found),
                Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
                    walk(operand, under_call, found);
                }
                Expr::Between { value, low, high } => {
                    for e in [value, low, high] {
                        walk(e, under_call, found);
                    }
                }
                Expr::Set(items) => items.iter().for_each(|i| walk(i, under_call, found)),
                Expr::Wildcard | Expr::Literal(_) => {}
            }
        }
        let mut found = Vec::new();
        walk(expr, false, &mut found);
        found
    }

    /// The aggregate calls in `expr` that no other aggregate encloses.
    fn collect_top_aggregates<'e>(expr: &'e Expr, found: &mut Vec<&'e Expr>) {
        match expr {
            Expr::Function(func) if Self::is_aggregate_function(&func.name) => found.push(expr),
            Expr::Function(func) => func
                .args
                .iter()
                .for_each(|a| Self::collect_top_aggregates(a, found)),
            Expr::BinaryOp(op) => {
                Self::collect_top_aggregates(&op.left, found);
                Self::collect_top_aggregates(&op.right, found);
            }
            Expr::UnaryOp(op) => Self::collect_top_aggregates(&op.operand, found),
            Expr::Paren(inner) => Self::collect_top_aggregates(inner, found),
            Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
                Self::collect_top_aggregates(operand, found);
            }
            Expr::Between { value, low, high } => {
                for e in [value, low, high] {
                    Self::collect_top_aggregates(e, found);
                }
            }
            Expr::Set(items) => items
                .iter()
                .for_each(|i| Self::collect_top_aggregates(i, found)),
            Expr::Column(_) | Expr::Wildcard | Expr::Literal(_) | Expr::Window(_) => {}
        }
    }

    /// Whether an aggregate in `expr` (not under another aggregate) has an
    /// aggregate among its arguments, as `sum(cost(sum(position)))` does.
    /// bean-query collects a target's top-level aggregates the same way
    /// (`get_columns_and_aggregates`) and refuses a nested one.
    fn has_aggregate_of_aggregate(expr: &Expr) -> bool {
        match expr {
            Expr::Function(func) if Self::is_aggregate_function(&func.name) => {
                func.args.iter().any(Self::is_aggregate_expr)
            }
            Expr::Function(func) => func.args.iter().any(Self::has_aggregate_of_aggregate),
            Expr::BinaryOp(op) => {
                Self::has_aggregate_of_aggregate(&op.left)
                    || Self::has_aggregate_of_aggregate(&op.right)
            }
            Expr::UnaryOp(op) => Self::has_aggregate_of_aggregate(&op.operand),
            Expr::Paren(inner) => Self::has_aggregate_of_aggregate(inner),
            Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
                Self::has_aggregate_of_aggregate(operand)
            }
            Expr::Between { value, low, high } => [value, low, high]
                .into_iter()
                .any(|e| Self::has_aggregate_of_aggregate(e)),
            Expr::Set(elements) => elements.iter().any(Self::has_aggregate_of_aggregate),
            _ => false,
        }
    }

    /// The aggregate functions, by name.
    pub(super) fn is_aggregate_function(name: &str) -> bool {
        matches!(
            name.to_uppercase().as_str(),
            "SUM" | "COUNT" | "MIN" | "MAX" | "FIRST" | "LAST" | "AVG"
        )
    }

    pub(super) fn is_aggregate_expr(expr: &Expr) -> bool {
        match expr {
            Expr::Function(func) => {
                // Check if this function itself is an aggregate
                if Self::is_aggregate_function(&func.name) {
                    return true;
                }
                // Also check if any argument contains an aggregate (e.g., units(sum(position)))
                func.args.iter().any(Self::is_aggregate_expr)
            }
            Expr::BinaryOp(op) => {
                Self::is_aggregate_expr(&op.left) || Self::is_aggregate_expr(&op.right)
            }
            Expr::UnaryOp(op) => Self::is_aggregate_expr(&op.operand),
            Expr::Paren(inner) => Self::is_aggregate_expr(inner),
            // A postfix access over an aggregate (first(entry).payee) is
            // itself aggregate — without this the query is misrouted down
            // the per-row path and silently returns NULL rows (#1800 review).
            Expr::Attribute { operand, .. } | Expr::Subscript { operand, .. } => {
                Self::is_aggregate_expr(operand)
            }
            // `number BETWEEN 0 AND count(*)`, `number IN (count(*), 2)`: the
            // aggregate is an operand like any other, so WHERE refuses it
            // with bean-query's reason rather than failing to compare, or
            // matching nothing (#2827).
            Expr::Between { value, low, high } => [value, low, high]
                .into_iter()
                .any(|e| Self::is_aggregate_expr(e)),
            Expr::Set(elements) => elements.iter().any(Self::is_aggregate_expr),
            _ => false,
        }
    }

    /// Extract non-aggregate expressions from SELECT targets for implicit GROUP BY.
    ///
    /// When aggregate functions are mixed with non-aggregated columns and no explicit
    /// GROUP BY is provided, Python beancount implicitly groups by the non-aggregated
    /// columns. This function extracts those columns.
    ///
    /// For example, in `SELECT sum(number), currency, account`:
    /// - `sum(number)` is an aggregate
    /// - `currency` and `account` are non-aggregates that should be grouped by
    ///
    /// Duplicate expressions are filtered out to avoid redundant evaluation during
    /// grouping and unnecessarily larger group keys.
    pub(super) fn extract_implicit_group_by_exprs(targets: &[Target]) -> Vec<Expr> {
        let mut non_aggregate_exprs = Vec::new();
        for target in targets {
            // Skip wildcard - it expands to all columns, not useful for grouping
            if matches!(target.expr, Expr::Wildcard) {
                continue;
            }
            // Only include non-aggregate expressions, and deduplicate
            if !Self::is_aggregate_expr(&target.expr) && !non_aggregate_exprs.contains(&target.expr)
            {
                non_aggregate_exprs.push(target.expr.clone());
            }
        }
        non_aggregate_exprs
    }
    /// Resolve GROUP BY expressions by substituting SELECT aliases.
    ///
    /// If a GROUP BY expression is a column name that matches a SELECT alias,
    /// replace it with the aliased expression. For example, in:
    ///   `SELECT month(date) AS m, COUNT(*) GROUP BY m`
    /// the GROUP BY `m` is resolved to `month(date)`.
    ///
    /// The alias must match exactly, as bean-query's `_compile_group_by`
    /// looks a name up in a dict of target names: the parser has folded an
    /// unquoted name to lower case and kept a quoted alias as written, so
    /// `GROUP BY Acct` (`acct`) does not name `AS "Acct"` (#3568).
    pub(super) fn resolve_group_by_aliases(
        group_exprs: &[Expr],
        targets: &[Target],
    ) -> Result<Vec<Expr>, QueryError> {
        let alias_map: HashMap<String, Expr> = targets
            .iter()
            .filter_map(|t| t.alias.as_ref().map(|a| (a.clone(), t.expr.clone())))
            .collect();

        group_exprs
            .iter()
            .map(|expr| {
                // Positional ordinal: `GROUP BY 1` groups by the 1st SELECT
                // column (1-based, beanquery/SQL semantics). Without this the
                // integer is grouped on as a constant, collapsing every row
                // into one group. An out-of-range position is an error, with
                // bean-query's wording, rather than silently collapsing
                // (`check_group_by_coverage` refuses it first, the same way).
                if let Expr::Literal(Literal::Integer(n)) = expr {
                    return usize::try_from(*n)
                        .ok()
                        .and_then(|i| i.checked_sub(1))
                        .and_then(|i| targets.get(i))
                        .map(|t| t.expr.clone())
                        .ok_or_else(|| QueryError::GroupByInvalidIndex(n.to_string()));
                }
                if let Expr::Column(name) = expr
                    && let Some(target_expr) = alias_map.get(name)
                {
                    Ok(target_expr.clone())
                } else {
                    Ok(expr.clone())
                }
            })
            .collect()
    }

    pub(super) fn group_postings<'b>(
        &self,
        postings: &'b [PostingContext<'a>],
        group_by: Option<&Vec<Expr>>,
    ) -> Result<Vec<(Vec<Value>, Vec<&'b PostingContext<'a>>)>, QueryError> {
        if let Some(group_exprs) = group_by {
            // The groups in first-seen order, so results without ORDER BY are
            // deterministic across runs, and an index finding a key among
            // them by `Value::same_value`, the equivalence DISTINCT uses too
            // (#3512). A group keeps its first key, as bean-query's dict
            // does: of `1.0` and `1.00` the group shows the first seen.
            let mut groups: Vec<(Vec<Value>, Vec<&PostingContext<'a>>)> = Vec::new();
            let mut index = KeyIndex::default();

            for ctx in postings {
                let mut key_values = Vec::with_capacity(group_exprs.len());
                for expr in group_exprs {
                    key_values.push(self.evaluate_expr(expr, ctx)?);
                }
                match index.find_or_insert(&key_values, groups.len(), |i| &groups[i].0) {
                    Some(i) => groups[i].1.push(ctx),
                    None => groups.push((key_values, vec![ctx])),
                }
            }

            // Groups in insertion order for deterministic results
            Ok(groups)
        } else {
            // No GROUP BY — pure aggregate. Always return exactly one group
            // so that COUNT(*) returns 0 and SUM/AVG return NULL on empty input,
            // rather than producing an empty result set.
            Ok(vec![(Vec::new(), postings.iter().collect())])
        }
    }
    pub(super) fn evaluate_aggregate_row(
        &self,
        targets: &[Target],
        group: &[&PostingContext],
    ) -> Result<Row, QueryError> {
        let mut row = Vec::new();
        for target in targets {
            row.push(self.evaluate_aggregate_expr(&target.expr, group)?);
        }
        Ok(row)
    }

    /// True when every posting in `group` belongs to a single account that
    /// books with AVERAGE, its own method or else the ledger's. Such a group's
    /// sum is realized through booking and presented as weighted-average pools
    /// ([`Self::realize_average_group`]). Returns false for empty/mixed-account
    /// groups, so non-aggregated-by-account sums are unaffected.
    fn group_is_single_average_account(&self, group: &[&PostingContext]) -> bool {
        let mut account: Option<&str> = None;
        for ctx in group {
            let a = ctx.transaction.postings[ctx.posting_index].account.as_str();
            match account {
                None => account = Some(a),
                Some(prev) if prev != a => return false,
                _ => {}
            }
        }
        account.is_some_and(|a| self.account_is_average(a))
    }

    /// Is `account` booked AVERAGE? `SUM(position)` then realizes its
    /// positions through booking, and a row-filtered `BALANCES`
    /// (`scan_postings`) presents a partly selected one the same way.
    ///
    /// The same resolution as `BookingEngine::register_account_methods` and
    /// `method_for`: the `open`'s method when it parses, else the ledger's.
    /// Only the open's was read here, so under a global
    /// `option "booking_method" "AVERAGE"` a sale's lot was left dangling
    /// beside the lots it sold from.
    pub(super) fn account_is_average(&self, account: &str) -> bool {
        self.account_info
            .get(account)
            .and_then(|info| info.booking.as_deref())
            .and_then(|b| b.parse::<BookingMethod>().ok())
            .unwrap_or(self.booking_method)
            == BookingMethod::Average
    }

    /// `group`'s postings, all of one AVERAGE account, realized the way
    /// `BALANCES` realizes an account and then presented as one pool per
    /// side ([`Inventory::merge_average`]).
    ///
    /// This used to sum the postings and pool every cost-bearing lot of a
    /// commodity. A sum holds each sale as a negative lot, and so does a
    /// short, so on an account holding both a long and a short the pool netted
    /// one into the other and printed a lot nobody held: `-2 X {101 USD}` and
    /// `3 X {102 USD}` came out as `1 X {104 USD}` (#2394). Nothing that looks
    /// only at the sum can tell the two apart; booking can. So the group is
    /// replayed through `BookingEngine::replay_transaction`, the canonical
    /// walk `BALANCES` and `account_balance` use, which takes each sale from
    /// its pool and leaves a short as a short.
    ///
    /// A group is a filtered subset of the account's postings, and replaying
    /// one is what `replay_transaction` is for (#1985): each transaction
    /// contributes only its postings in the group, in their order, and the
    /// pool is the one those postings alone would build.
    ///
    /// `None` when booking cannot realize the subset, such as a sale of more
    /// units than the group holds; the caller then keeps the plain sum.
    ///
    /// # Errors
    ///
    /// A pool outside `Decimal`'s range.
    fn realize_average_group(group: &[&PostingContext]) -> Result<Option<Inventory>, QueryError> {
        let mut subsets = Vec::new();
        let mut rest = group;
        while let Some(first) = rest.first() {
            let txn: &Transaction = &first.transaction;
            // A transaction's postings are consecutive in the group: the scan
            // emits them together, in posting order.
            let run = rest
                .iter()
                .take_while(|ctx| {
                    std::ptr::eq(std::ptr::from_ref::<Transaction>(&ctx.transaction), txn)
                })
                .count();
            let mut subset = Transaction::new(txn.date, txn.narration.clone());
            subset.postings = rest[..run]
                .iter()
                .map(|ctx| txn.postings[ctx.posting_index].clone())
                .collect();
            subsets.push(subset);
            rest = &rest[run..];
        }
        realize_average_subsets(&subsets)
    }

    pub(super) fn evaluate_aggregate_expr(
        &self,
        expr: &Expr,
        group: &[&PostingContext],
    ) -> Result<Value, QueryError> {
        match expr {
            Expr::Attribute { operand, name } => {
                Self::eval_attribute(self.evaluate_aggregate_expr(operand, group)?, name)
            }
            Expr::Subscript { operand, key } => {
                Self::eval_subscript(&self.evaluate_aggregate_expr(operand, group)?, key)
            }
            Expr::Function(func) => {
                match super::UpperName::new(&func.name).as_str() {
                    "COUNT" => {
                        if func.args.len() > 1 {
                            return Err(QueryError::InvalidArguments(
                                "COUNT".to_string(),
                                "expected 0 or 1 argument".to_string(),
                            ));
                        }
                        // SQL semantics (matching beanquery): COUNT(*) counts
                        // every row in the group, but COUNT(expr) counts only
                        // rows where expr is non-NULL — so e.g. COUNT(payee)
                        // skips payee-less transactions rather than counting all.
                        let count = match func.args.first() {
                            None | Some(Expr::Wildcard) => group.len(),
                            Some(arg) => {
                                let mut c = 0usize;
                                for ctx in group {
                                    if !matches!(self.evaluate_expr(arg, ctx)?, Value::Null) {
                                        c += 1;
                                    }
                                }
                                c
                            }
                        };
                        Ok(Value::Integer(count as i64))
                    }
                    "SUM" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "SUM".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        // Track whether we're summing plain numbers or amounts/positions
                        let mut total_inventory = Inventory::new();
                        let mut total_number = Decimal::ZERO;
                        let mut has_positions = false;
                        let mut has_numbers = false;
                        let mut has_booleans = false;

                        // `sum(position)` adds each posting's lot with the
                        // exact total the posting carries, as booking does, so
                        // `cost()` of the sum reads what each lot cost, not
                        // `units × per-unit` rounded (#2430). The `Position`
                        // value has only the rounded per-unit cost; the
                        // posting still has a `{{T}}` lot's total. Only the
                        // bare column: any other argument is a value.
                        let from_postings = Self::is_position_column(func);

                        for ctx in group {
                            let val = self.evaluate_expr(&func.args[0], ctx)?;
                            match val {
                                Value::Amount(amt) => {
                                    let pos = Position::simple(amt);
                                    total_inventory
                                        .add(pos)
                                        .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                                    has_positions = true;
                                }
                                Value::Position(pos) => {
                                    let total = from_postings
                                        .then(|| {
                                            rustledger_booking::posting_lot_total(
                                                &ctx.transaction.postings[ctx.posting_index],
                                                &pos.units,
                                            )
                                        })
                                        .flatten();
                                    total_inventory
                                        .add_with_total(*pos, total)
                                        .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                                    has_positions = true;
                                }
                                Value::Number(n) => {
                                    // Python scale semantics, not `+=` — see
                                    // `rustledger_core::add_python_scale`. A
                                    // running total that passes through zero
                                    // otherwise drops its scale and the column
                                    // renders `0` where bean-query renders
                                    // `0.00`.
                                    total_number =
                                        rustledger_core::add_python_scale(total_number, n);
                                    has_numbers = true;
                                }
                                Value::Integer(i) => {
                                    total_number = rustledger_core::add_python_scale(
                                        total_number,
                                        Decimal::from(i),
                                    );
                                    has_numbers = true;
                                }
                                // Python sums booleans as integers, so
                                // `sum(number > 0)` is a count of the rows
                                // where the comparison holds (#2214). Tracked
                                // apart from `has_numbers` so
                                // an all-boolean sum can come back as an
                                // Integer rather than a Decimal.
                                Value::Boolean(b) => {
                                    total_number = rustledger_core::add_python_scale(
                                        total_number,
                                        Decimal::from(u8::from(b)),
                                    );
                                    has_booleans = true;
                                }
                                Value::Null => {}
                                _ => {
                                    return Err(QueryError::Type(
                                        "SUM requires numeric or position value".to_string(),
                                    ));
                                }
                            }
                        }

                        // Return appropriate type based on what was summed
                        if has_positions {
                            // If we have any amounts/positions, return as inventory
                            // (also add any plain numbers as __NUMBER__ currency)
                            if has_numbers && !total_number.is_zero() {
                                total_inventory
                                    .add(Position::simple(Amount::new(
                                        total_number,
                                        "__NUMBER__".to_string(),
                                    )))
                                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                            }
                            // Realize an AVERAGE-booked account through
                            // booking, as one weighted-average pool per side:
                            // the journal keeps the real per-lot costs, but
                            // the account's balance pools them (matching its
                            // booking method). Only the bare column, whose
                            // values are the postings' own positions.
                            //
                            // When booking cannot realize the subset (a WHERE
                            // that keeps a sale but not enough of what it
                            // sold from), the plain sum stands, unmerged:
                            // exactly what the postings add up to, rather
                            // than a pool that netted a sale into a short.
                            if from_postings
                                && self.group_is_single_average_account(group)
                                && let Some(realized) = Self::realize_average_group(group)?
                            {
                                total_inventory = realized;
                            }
                            Ok(Value::Inventory(std::sync::Arc::new(total_inventory)))
                        } else if has_numbers {
                            // Pure number sum - return as Number
                            Ok(Value::Number(total_number))
                        } else if has_booleans {
                            // An all-boolean sum is a count, so it is an
                            // Integer. bean-query computes the same number but
                            // PRINTS it as `TRUE`: its result column is typed
                            // from the argument, so the integer goes through
                            // the boolean formatter. We match the value and not
                            // the rendering (#2214).
                            use rust_decimal::prelude::ToPrimitive;
                            Ok(total_number
                                .to_i64()
                                .map_or(Value::Number(total_number), Value::Integer))
                        } else {
                            // No values summed (all nulls)
                            Ok(Value::Null)
                        }
                    }
                    "FIRST" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "FIRST".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        // Find chronologically first posting (by transaction date).
                        //
                        // Deliberately stricter than Python: see beanquery#279.
                        // beanquery's `balance` column MUTATES a shared
                        // accumulator each time it is evaluated
                        // (`sources/beancount.py`), and its `FIRST.update`
                        // evaluates the operand only on a group's first row —
                        // so the postings after it never reach the accumulator
                        // and every later group reads a stale balance. The
                        // symptom is that the same `FIRST(balance)` returns
                        // different numbers depending on what ELSE is in the
                        // SELECT list, because adding `LAST(balance)` forces
                        // evaluation on every row and repairs the accumulator.
                        //
                        // rledger cannot have that bug by construction: the
                        // running balance is materialized onto each row during
                        // the scan (`execution.rs`, `track_balance`), so column
                        // reads are pure and no aggregate can change what
                        // another aggregate sees. Evaluating the operand once,
                        // here, is therefore safe.
                        //
                        // One genuine semantic difference remains, independent
                        // of that bug: "first" here means the chronologically
                        // earliest posting, where beanquery means the first row
                        // it happened to scan. So reordering entries that have
                        // DIFFERENT dates cannot change our answer, but it can
                        // change beanquery's.
                        //
                        // Ties are NOT broken by this: `min_by_key` keeps the
                        // earliest-scanned of several postings sharing the
                        // minimum date, so a same-date reorder moves our answer
                        // too. That is deterministic for a given input (rows
                        // arrive in `booking_sort_key` order) and matches what
                        // Python does with a tie, so it is left alone rather
                        // than invented here — BQL has no defined tie-break and
                        // picking one would be a divergence with no upstream
                        // behavior to compare against.
                        //
                        // Not masked in the BQL compat suite: its
                        // `first-balance-by-month` query selects
                        // `LAST(balance)` too, which makes beanquery evaluate
                        // `balance` on every row, and the two tools then agree
                        // (see that query in
                        // tests/compatibility/bql-queries.toml). The bug
                        // itself is re-verifiable via
                        // scripts/verify-first-balance-divergence.py.
                        //
                        // NULLs are skipped, as beanquery's `First.update`
                        // keeps its store empty until a non-NULL value
                        // arrives: `first(payee)` over a group whose earliest
                        // transaction has no payee is the first payee, not
                        // NULL (#2828). The stable sort keeps scan order among
                        // same-date postings, the tie rule above.
                        let mut ordered: Vec<_> = group.iter().collect();
                        ordered.sort_by_key(|c| c.transaction.date);
                        for ctx in ordered {
                            let value = self.evaluate_expr(&func.args[0], ctx)?;
                            if !matches!(value, Value::Null) {
                                return Ok(value);
                            }
                        }
                        Ok(Value::Null)
                    }
                    "LAST" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "LAST".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        // Find chronologically last posting (by transaction date)
                        if let Some(ctx) = group.iter().max_by_key(|c| c.transaction.date) {
                            self.evaluate_expr(&func.args[0], ctx)
                        } else {
                            Ok(Value::Null)
                        }
                    }
                    "MIN" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "MIN".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut min_val: Option<Value> = None;
                        for ctx in group {
                            let val = self.evaluate_expr(&func.args[0], ctx)?;
                            if matches!(val, Value::Null) {
                                continue;
                            }
                            min_val = Some(match min_val {
                                None => val,
                                Some(current) => {
                                    if self.value_less_than(&val, &current)? {
                                        val
                                    } else {
                                        current
                                    }
                                }
                            });
                        }
                        Ok(min_val.unwrap_or(Value::Null))
                    }
                    "MAX" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "MAX".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut max_val: Option<Value> = None;
                        for ctx in group {
                            let val = self.evaluate_expr(&func.args[0], ctx)?;
                            if matches!(val, Value::Null) {
                                continue;
                            }
                            max_val = Some(match max_val {
                                None => val,
                                Some(current) => {
                                    if self.value_less_than(&current, &val)? {
                                        val
                                    } else {
                                        current
                                    }
                                }
                            });
                        }
                        Ok(max_val.unwrap_or(Value::Null))
                    }
                    "AVG" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "AVG".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut sum = Decimal::ZERO;
                        let mut count = 0i64;
                        for ctx in group {
                            let val = self.evaluate_expr(&func.args[0], ctx)?;
                            match val {
                                Value::Number(n) => {
                                    // Python scale semantics, same as SUM. The
                                    // accumulator and the division below are
                                    // one fix: #2046 landed this half alone,
                                    // found it changed nothing observable
                                    // because the division re-normalized, and
                                    // reverted it rather than ship a half-fix.
                                    sum = rustledger_core::add_python_scale(sum, n);
                                    count += 1;
                                }
                                Value::Integer(i) => {
                                    sum = rustledger_core::add_python_scale(sum, Decimal::from(i));
                                    count += 1;
                                }
                                Value::Null => {}
                                _ => {
                                    return Err(QueryError::Type(
                                        "AVG expects numeric values".to_string(),
                                    ));
                                }
                            }
                        }
                        if count == 0 {
                            Ok(Value::Null)
                        } else {
                            // Python's ideal-exponent rule — see
                            // `rustledger_core::checked_div_python_scale`.
                            // `rust_decimal` misses it in both directions:
                            // `0.00 / 4` loses the scale, `7 / 2` gains a
                            // trailing zero. `count` is non-zero here (the
                            // branch above returns NULL otherwise), so the
                            // `None` arm is unreachable in practice; map it to
                            // NULL rather than panicking on a future change.
                            Ok(
                                rustledger_core::checked_div_python_scale(
                                    sum,
                                    Decimal::from(count),
                                )
                                .map_or(Value::Null, Value::Number),
                            )
                        }
                    }
                    _ => {
                        // Wildcard (*) is only valid as an argument to COUNT;
                        // reject it for any other function.
                        if func.args.iter().any(|a| matches!(a, Expr::Wildcard)) {
                            return Err(QueryError::InvalidArguments(
                                func.name.clone(),
                                "wildcard (*) is only allowed with COUNT".to_string(),
                            ));
                        }
                        // Non-aggregate function — check if any argument contains
                        // an aggregate (SUM, COUNT, etc.). If not, evaluate the whole
                        // expression with the first posting context, which preserves
                        // access to metadata, account info, etc.
                        // `evaluate_aggregate_table_expr` (the `FROM #table`
                        // path) mirrors this arm; keep the two in step (#3478).
                        let has_aggregate_arg = func.args.iter().any(Self::is_aggregate_expr);
                        if !has_aggregate_arg {
                            if let Some(ctx) = group.first() {
                                return self.evaluate_expr(expr, ctx);
                            }
                            return Ok(Value::Null);
                        }
                        // At least one arg contains an aggregate — evaluate all args
                        // in aggregate mode, then apply function to pre-evaluated values.
                        let mut evaluated_args = Vec::with_capacity(func.args.len());
                        for arg in &func.args {
                            evaluated_args.push(self.evaluate_aggregate_expr(arg, group)?);
                        }
                        self.evaluate_function_on_values(&func.name, &evaluated_args)
                    }
                }
            }
            Expr::Column(_) => {
                // A non-aggregate column of an aggregate query: the group's
                // first row's, which is every row's, as a SELECT column is
                // one of the groups (`check_group_by_coverage`, #3570).
                // Outside one (in HAVING, or beside an aggregate in a target)
                // it is the first row's alone.
                if let Some(ctx) = group.first() {
                    self.evaluate_expr(expr, ctx)
                } else {
                    Ok(Value::Null)
                }
            }
            Expr::BinaryOp(op) => {
                let left = self.evaluate_aggregate_expr(&op.left, group)?;
                if let Some(value) = self.short_circuit(op.op, &left)? {
                    return Ok(value);
                }
                let right = self.evaluate_aggregate_expr(&op.right, group)?;
                // Re-evaluate with computed values
                self.binary_op_on_operands(op, &left, &right)
            }
            Expr::UnaryOp(op) => {
                let val = self.evaluate_aggregate_expr(&op.operand, group)?;
                self.unary_op_on_value(op.op, &val)
            }
            Expr::Paren(inner) => self.evaluate_aggregate_expr(inner, group),
            Expr::Between { value, low, high } => {
                let val = self.evaluate_aggregate_expr(value, group)?;
                let low_val = self.evaluate_aggregate_expr(low, group)?;
                let high_val = self.evaluate_aggregate_expr(high, group)?;
                self.between_operands([&**value, &**low, &**high], &val, &low_val, &high_val)
            }
            _ => {
                // For other expressions (Literal, Wildcard, Window), evaluate on first row.
                // When the group is empty (e.g. the WHERE clause matched zero rows), we
                // still evaluate bare literals so that queries of the form
                // `CONVERT(SUM(position), 'USD')` don't silently replace the 'USD'
                // argument with NULL and produce a misleading error downstream
                // (issue #902).
                //
                // We deliberately match only `Expr::Literal` here rather than calling
                // `evaluate_literal_expr` (which also handles `DATE(...)`, parenthesized,
                // and negated literals). That wider helper can surface real evaluation
                // errors (e.g. `DATE('bogus')`) that we would not want to swallow into
                // `NULL`. A bare literal is the only case where emptiness must not
                // mask the user's input, and it cannot fail to evaluate.
                if let Some(ctx) = group.first() {
                    self.evaluate_expr(expr, ctx)
                } else if let Expr::Literal(lit) = expr {
                    self.evaluate_literal(lit)
                } else {
                    Ok(Value::Null)
                }
            }
        }
    }
    pub(super) fn evaluate_having_filter(
        &self,
        having_expr: &Expr,
        row: &[Value],
        column_names: &[String],
        targets: &[Target],
        group: &[&PostingContext],
    ) -> Result<bool, QueryError> {
        // Build a map of column name -> index for quick lookup
        let col_map: HashMap<String, usize> = column_names
            .iter()
            .enumerate()
            .map(|(i, name)| (name.to_uppercase(), i))
            .collect();

        // Also map aliases
        let alias_map: HashMap<String, usize> = targets
            .iter()
            .enumerate()
            .filter_map(|(i, t)| t.alias.as_ref().map(|a| (a.to_uppercase(), i)))
            .collect();

        let val = self.evaluate_having_expr(having_expr, row, &col_map, &alias_map, group)?;

        match val {
            Value::Boolean(b) => Ok(b),
            Value::Null => Ok(false), // NULL is treated as false in HAVING
            _ => Err(QueryError::Type(
                "HAVING clause must evaluate to boolean".to_string(),
            )),
        }
    }
    pub(super) fn evaluate_having_expr(
        &self,
        expr: &Expr,
        row: &[Value],
        col_map: &HashMap<String, usize>,
        alias_map: &HashMap<String, usize>,
        group: &[&PostingContext],
    ) -> Result<Value, QueryError> {
        match expr {
            Expr::Attribute { operand, name } => Self::eval_attribute(
                self.evaluate_having_expr(operand, row, col_map, alias_map, group)?,
                name,
            ),
            Expr::Subscript { operand, key } => Self::eval_subscript(
                &self.evaluate_having_expr(operand, row, col_map, alias_map, group)?,
                key,
            ),
            Expr::Column(name) => {
                let upper_name = name.to_uppercase();
                // Try alias first, then column name
                if let Some(&idx) = alias_map.get(&upper_name) {
                    Ok(row.get(idx).cloned().unwrap_or(Value::Null))
                } else if let Some(&idx) = col_map.get(&upper_name) {
                    Ok(row.get(idx).cloned().unwrap_or(Value::Null))
                } else {
                    Err(QueryError::Evaluation(format!(
                        "Column '{name}' not found in SELECT clause for HAVING"
                    )))
                }
            }
            Expr::Literal(lit) => self.evaluate_literal(lit),
            Expr::Function(_) => {
                // Re-evaluate aggregate function on group
                self.evaluate_aggregate_expr(expr, group)
            }
            Expr::BinaryOp(op) => {
                let left = self.evaluate_having_expr(&op.left, row, col_map, alias_map, group)?;
                if let Some(value) = self.short_circuit(op.op, &left)? {
                    return Ok(value);
                }
                let right = self.evaluate_having_expr(&op.right, row, col_map, alias_map, group)?;
                self.binary_op_on_operands(op, &left, &right)
            }
            Expr::UnaryOp(op) => {
                let val = self.evaluate_having_expr(&op.operand, row, col_map, alias_map, group)?;
                self.unary_op_on_value(op.op, &val)
            }
            Expr::Paren(inner) => self.evaluate_having_expr(inner, row, col_map, alias_map, group),
            Expr::Wildcard => Err(QueryError::Evaluation(
                "Wildcard not allowed in HAVING clause".to_string(),
            )),
            Expr::Window(_) => Err(QueryError::Evaluation(
                "Window functions not allowed in HAVING clause".to_string(),
            )),
            Expr::Between { value, low, high } => {
                let val = self.evaluate_having_expr(value, row, col_map, alias_map, group)?;
                let low_val = self.evaluate_having_expr(low, row, col_map, alias_map, group)?;
                let high_val = self.evaluate_having_expr(high, row, col_map, alias_map, group)?;
                self.between_operands([&**value, &**low, &**high], &val, &low_val, &high_val)
            }
            Expr::Set(elements) => {
                // Evaluate all elements and collect as Set (supports any value types)
                let mut values = Vec::with_capacity(elements.len());
                for elem in elements {
                    let val = self.evaluate_having_expr(elem, row, col_map, alias_map, group)?;
                    if !matches!(val, Value::Null) {
                        values.push(val);
                    }
                }
                Ok(Value::Set(values))
            }
        }
    }

    /// Evaluate an aggregate expression against a group of generic table rows.
    ///
    /// This mirrors [`Self::evaluate_aggregate_expr`] but operates on `&[TableRow]` (table rows)
    /// rather than `&[&PostingContext]`. Column values are resolved by name via `column_map`.
    pub(super) fn evaluate_aggregate_table_expr(
        &self,
        expr: &Expr,
        group: &[TableRow<'_>],
        column_map: &rustc_hash::FxHashMap<String, usize>,
    ) -> Result<Value, QueryError> {
        match expr {
            Expr::Attribute { operand, name } => Self::eval_attribute(
                self.evaluate_aggregate_table_expr(operand, group, column_map)?,
                name,
            ),
            Expr::Subscript { operand, key } => Self::eval_subscript(
                &self.evaluate_aggregate_table_expr(operand, group, column_map)?,
                key,
            ),
            Expr::Function(func) => {
                match super::UpperName::new(&func.name).as_str() {
                    "COUNT" => {
                        if func.args.len() > 1 {
                            return Err(QueryError::InvalidArguments(
                                "COUNT".to_string(),
                                "expected 0 or 1 argument".to_string(),
                            ));
                        }
                        // SQL semantics (matching beanquery): COUNT(*) counts
                        // every row; COUNT(col) counts only non-NULL values.
                        // Mirrors the posting-stream path in `evaluate_aggregate_row`.
                        let count = match func.args.first() {
                            None | Some(Expr::Wildcard) => group.len(),
                            Some(arg) => {
                                let mut c = 0usize;
                                for &row in group {
                                    let v = self.evaluate_subquery_expr(arg, row, column_map)?;
                                    if !matches!(v, Value::Null) {
                                        c += 1;
                                    }
                                }
                                c
                            }
                        };
                        Ok(Value::Integer(count as i64))
                    }
                    "SUM" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "SUM".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut total_inventory = Inventory::new();
                        let mut total_number = Decimal::ZERO;
                        let mut has_positions = false;
                        let mut has_numbers = false;
                        let mut has_booleans = false;

                        // A row read from a posting keeps it (`RowOrigin`,
                        // #2442), so `sum()` of a column holding the posting's
                        // `position` records the lot's exact total as the
                        // default FROM does (#2430). Any other column adds the
                        // value alone.
                        let column = match func.args.as_slice() {
                            [Expr::Column(column)] => Some(column.as_str()),
                            _ => None,
                        };

                        for &row in group {
                            let val =
                                self.evaluate_subquery_expr(&func.args[0], row, column_map)?;
                            match val {
                                Value::Amount(amt) => {
                                    total_inventory
                                        .add(Position::simple(amt))
                                        .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                                    has_positions = true;
                                }
                                Value::Position(pos) => {
                                    let total = column
                                        .and_then(|c| self.row_posting(row, column_map, c))
                                        .and_then(|posting| {
                                            rustledger_booking::posting_lot_total(
                                                posting, &pos.units,
                                            )
                                        });
                                    total_inventory
                                        .add_with_total(*pos, total)
                                        .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                                    has_positions = true;
                                }
                                Value::Number(n) => {
                                    // Python scale semantics, not `+=` — see
                                    // `rustledger_core::add_python_scale`. A
                                    // running total that passes through zero
                                    // otherwise drops its scale and the column
                                    // renders `0` where bean-query renders
                                    // `0.00`.
                                    total_number =
                                        rustledger_core::add_python_scale(total_number, n);
                                    has_numbers = true;
                                }
                                Value::Integer(i) => {
                                    total_number = rustledger_core::add_python_scale(
                                        total_number,
                                        Decimal::from(i),
                                    );
                                    has_numbers = true;
                                }
                                // Python sums booleans as integers, so
                                // `sum(number > 0)` is a count of the rows
                                // where the comparison holds (#2214). Tracked
                                // apart from `has_numbers` so
                                // an all-boolean sum can come back as an
                                // Integer rather than a Decimal.
                                Value::Boolean(b) => {
                                    total_number = rustledger_core::add_python_scale(
                                        total_number,
                                        Decimal::from(u8::from(b)),
                                    );
                                    has_booleans = true;
                                }
                                Value::Null => {}
                                _ => {
                                    return Err(QueryError::Type(
                                        "SUM requires numeric or position value".to_string(),
                                    ));
                                }
                            }
                        }

                        if has_positions {
                            if has_numbers && !total_number.is_zero() {
                                total_inventory
                                    .add(Position::simple(Amount::new(
                                        total_number,
                                        "__NUMBER__".to_string(),
                                    )))
                                    .map_err(|e| QueryError::Evaluation(e.to_string()))?;
                            }
                            Ok(Value::Inventory(std::sync::Arc::new(total_inventory)))
                        } else if has_numbers {
                            Ok(Value::Number(total_number))
                        } else if has_booleans {
                            // An all-boolean sum is a count, so it is an
                            // Integer. bean-query computes the same number but
                            // PRINTS it as `TRUE`: its result column is typed
                            // from the argument, so the integer goes through
                            // the boolean formatter. We match the value and not
                            // the rendering (#2214).
                            use rust_decimal::prelude::ToPrimitive;
                            Ok(total_number
                                .to_i64()
                                .map_or(Value::Number(total_number), Value::Integer))
                        } else {
                            Ok(Value::Null)
                        }
                    }
                    "FIRST" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "FIRST".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        // The first non-NULL value, as beanquery's
                        // `First.update` keeps (#2828).
                        for &row in group {
                            let value =
                                self.evaluate_subquery_expr(&func.args[0], row, column_map)?;
                            if !matches!(value, Value::Null) {
                                return Ok(value);
                            }
                        }
                        Ok(Value::Null)
                    }
                    "LAST" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "LAST".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        if let Some(&row) = group.last() {
                            self.evaluate_subquery_expr(&func.args[0], row, column_map)
                        } else {
                            Ok(Value::Null)
                        }
                    }
                    "MIN" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "MIN".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut min_val: Option<Value> = None;
                        for &row in group {
                            let val =
                                self.evaluate_subquery_expr(&func.args[0], row, column_map)?;
                            if matches!(val, Value::Null) {
                                continue;
                            }
                            min_val = Some(match min_val {
                                None => val,
                                Some(current) => {
                                    if self.value_less_than(&val, &current)? {
                                        val
                                    } else {
                                        current
                                    }
                                }
                            });
                        }
                        Ok(min_val.unwrap_or(Value::Null))
                    }
                    "MAX" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "MAX".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut max_val: Option<Value> = None;
                        for &row in group {
                            let val =
                                self.evaluate_subquery_expr(&func.args[0], row, column_map)?;
                            if matches!(val, Value::Null) {
                                continue;
                            }
                            max_val = Some(match max_val {
                                None => val,
                                Some(current) => {
                                    if self.value_less_than(&current, &val)? {
                                        val
                                    } else {
                                        current
                                    }
                                }
                            });
                        }
                        Ok(max_val.unwrap_or(Value::Null))
                    }
                    "AVG" => {
                        if func.args.len() != 1 {
                            return Err(QueryError::InvalidArguments(
                                "AVG".to_string(),
                                "expected 1 argument".to_string(),
                            ));
                        }
                        let mut sum = Decimal::ZERO;
                        let mut count = 0i64;
                        for &row in group {
                            let val =
                                self.evaluate_subquery_expr(&func.args[0], row, column_map)?;
                            match val {
                                Value::Number(n) => {
                                    // Python scale semantics, same as SUM. The
                                    // accumulator and the division below are
                                    // one fix: #2046 landed this half alone,
                                    // found it changed nothing observable
                                    // because the division re-normalized, and
                                    // reverted it rather than ship a half-fix.
                                    sum = rustledger_core::add_python_scale(sum, n);
                                    count += 1;
                                }
                                Value::Integer(i) => {
                                    sum = rustledger_core::add_python_scale(sum, Decimal::from(i));
                                    count += 1;
                                }
                                Value::Null => {}
                                _ => {
                                    return Err(QueryError::Type(
                                        "AVG expects numeric values".to_string(),
                                    ));
                                }
                            }
                        }
                        if count == 0 {
                            Ok(Value::Null)
                        } else {
                            // Python's ideal-exponent rule — see
                            // `rustledger_core::checked_div_python_scale`.
                            // `rust_decimal` misses it in both directions:
                            // `0.00 / 4` loses the scale, `7 / 2` gains a
                            // trailing zero. `count` is non-zero here (the
                            // branch above returns NULL otherwise), so the
                            // `None` arm is unreachable in practice; map it to
                            // NULL rather than panicking on a future change.
                            Ok(
                                rustledger_core::checked_div_python_scale(
                                    sum,
                                    Decimal::from(count),
                                )
                                .map_or(Value::Null, Value::Number),
                            )
                        }
                    }
                    _ => {
                        // Wildcard (*) is only valid as an argument to COUNT;
                        // reject it for any other function.
                        if func.args.iter().any(|a| matches!(a, Expr::Wildcard)) {
                            return Err(QueryError::InvalidArguments(
                                func.name.clone(),
                                "wildcard (*) is only allowed with COUNT".to_string(),
                            ));
                        }
                        // Non-aggregate function with no aggregate in its
                        // arguments: evaluate the whole call on the group's
                        // first row, as a bare column is. The row keeps what
                        // the value dispatcher below cannot see: the metadata
                        // functions read the row's metadata columns, and
                        // `entry_meta('kind')` there was NULL for every group,
                        // so `GROUP BY entry_meta('kind')` partitioned on the
                        // real values and then showed NULL keys (#3478). Every
                        // row of a group gives a GROUP BY expression the same
                        // value, so this projects the value the group was
                        // partitioned by.
                        //
                        // Mirrors the same arm of `evaluate_aggregate_expr`
                        // (the posting-stream path, fc6f21c3), which this
                        // table path was written alongside without; keep the
                        // two in step. `tests/grouped_table_projection_parity.rs` pins
                        // them together.
                        if !func.args.iter().any(Self::is_aggregate_expr) {
                            return match group.first() {
                                Some(&row) => self.evaluate_subquery_expr(expr, row, column_map),
                                None => Ok(Value::Null),
                            };
                        }
                        // An argument holds an aggregate (`year(max(date))`):
                        // evaluate the arguments over the group, then apply
                        // the function to their values.
                        let mut evaluated_args = Vec::with_capacity(func.args.len());
                        for arg in &func.args {
                            evaluated_args
                                .push(self.evaluate_aggregate_table_expr(arg, group, column_map)?);
                        }
                        self.evaluate_function_on_values(&func.name, &evaluated_args)
                    }
                }
            }
            Expr::BinaryOp(op) => {
                let left = self.evaluate_aggregate_table_expr(&op.left, group, column_map)?;
                if let Some(value) = self.short_circuit(op.op, &left)? {
                    return Ok(value);
                }
                let right = self.evaluate_aggregate_table_expr(&op.right, group, column_map)?;
                self.binary_op_on_operands(op, &left, &right)
            }
            Expr::UnaryOp(op) => {
                let val = self.evaluate_aggregate_table_expr(&op.operand, group, column_map)?;
                self.unary_op_on_value(op.op, &val)
            }
            Expr::Paren(inner) => self.evaluate_aggregate_table_expr(inner, group, column_map),
            Expr::Between { value, low, high } => {
                let val = self.evaluate_aggregate_table_expr(value, group, column_map)?;
                let low_val = self.evaluate_aggregate_table_expr(low, group, column_map)?;
                let high_val = self.evaluate_aggregate_table_expr(high, group, column_map)?;
                self.between_operands([&**value, &**low, &**high], &val, &low_val, &high_val)
            }
            _ => {
                // For non-aggregate expressions (Column, Literal, Wildcard, etc.),
                // evaluate on the first row of the group. This matches the behavior of
                // evaluate_aggregate_expr: GROUP BY correctness ensures all rows in a group
                // have the same value for the GROUP BY key columns.
                if let Some(&row) = group.first() {
                    self.evaluate_subquery_expr(expr, row, column_map)
                } else {
                    Ok(Value::Null)
                }
            }
        }
    }

    /// Evaluate a HAVING clause expression against a group of table rows.
    ///
    /// Mirrors [`Self::evaluate_having_expr`] but dispatches aggregate function calls to
    /// [`Self::evaluate_aggregate_table_expr`] instead of [`Self::evaluate_aggregate_expr`].
    pub(super) fn evaluate_having_table_expr(
        &self,
        expr: &Expr,
        row: &[Value],
        col_map: &HashMap<String, usize>,
        alias_map: &HashMap<String, usize>,
        group: &[TableRow<'_>],
        column_map: &rustc_hash::FxHashMap<String, usize>,
    ) -> Result<Value, QueryError> {
        match expr {
            Expr::Attribute { operand, name } => Self::eval_attribute(
                self.evaluate_having_table_expr(
                    operand, row, col_map, alias_map, group, column_map,
                )?,
                name,
            ),
            Expr::Subscript { operand, key } => Self::eval_subscript(
                &self.evaluate_having_table_expr(
                    operand, row, col_map, alias_map, group, column_map,
                )?,
                key,
            ),
            Expr::Column(name) => {
                let upper_name = name.to_uppercase();
                if let Some(&idx) = alias_map.get(&upper_name) {
                    Ok(row.get(idx).cloned().unwrap_or(Value::Null))
                } else if let Some(&idx) = col_map.get(&upper_name) {
                    Ok(row.get(idx).cloned().unwrap_or(Value::Null))
                } else {
                    Err(QueryError::Evaluation(format!(
                        "Column '{name}' not found in SELECT clause for HAVING"
                    )))
                }
            }
            Expr::Literal(lit) => self.evaluate_literal(lit),
            Expr::Function(_) => {
                // Re-evaluate aggregate function on the group of table rows
                self.evaluate_aggregate_table_expr(expr, group, column_map)
            }
            Expr::BinaryOp(op) => {
                let left = self.evaluate_having_table_expr(
                    &op.left, row, col_map, alias_map, group, column_map,
                )?;
                if let Some(value) = self.short_circuit(op.op, &left)? {
                    return Ok(value);
                }
                let right = self.evaluate_having_table_expr(
                    &op.right, row, col_map, alias_map, group, column_map,
                )?;
                self.binary_op_on_operands(op, &left, &right)
            }
            Expr::UnaryOp(op) => {
                let val = self.evaluate_having_table_expr(
                    &op.operand,
                    row,
                    col_map,
                    alias_map,
                    group,
                    column_map,
                )?;
                self.unary_op_on_value(op.op, &val)
            }
            Expr::Paren(inner) => {
                self.evaluate_having_table_expr(inner, row, col_map, alias_map, group, column_map)
            }
            Expr::Wildcard => Err(QueryError::Evaluation(
                "Wildcard not allowed in HAVING clause".to_string(),
            )),
            Expr::Window(_) => Err(QueryError::Evaluation(
                "Window functions not allowed in HAVING clause".to_string(),
            )),
            Expr::Between { value, low, high } => {
                let val = self.evaluate_having_table_expr(
                    value, row, col_map, alias_map, group, column_map,
                )?;
                let low_val = self
                    .evaluate_having_table_expr(low, row, col_map, alias_map, group, column_map)?;
                let high_val = self
                    .evaluate_having_table_expr(high, row, col_map, alias_map, group, column_map)?;
                self.between_operands([&**value, &**low, &**high], &val, &low_val, &high_val)
            }
            Expr::Set(elements) => {
                let mut values = Vec::with_capacity(elements.len());
                for elem in elements {
                    let val = self.evaluate_having_table_expr(
                        elem, row, col_map, alias_map, group, column_map,
                    )?;
                    if !matches!(val, Value::Null) {
                        values.push(val);
                    }
                }
                Ok(Value::Set(values))
            }
        }
    }
}

/// One AVERAGE account's selected postings, each transaction's as one
/// transaction of only those postings, in order, realized through booking and
/// presented as one pool per side: what `SUM(position)` shows for them
/// ([`Executor::realize_average_group`]), and what a filtered `BALANCES`
/// shows for a partly selected account (`scan_postings`, #2630).
///
/// `None` when booking cannot realize the subset, such as a sale of more
/// units than it holds; the caller then keeps the plain sum.
///
/// # Errors
///
/// A pool outside `Decimal`'s range.
pub(super) fn realize_average_subsets(
    subsets: &[Transaction],
) -> Result<Option<Inventory>, QueryError> {
    let mut engine = rustledger_booking::BookingEngine::with_method(BookingMethod::Average);
    for subset in subsets {
        if engine.replay_transaction(subset).is_err() {
            return Ok(None);
        }
    }
    let mut realized = engine
        .into_inventories()
        .into_values()
        .next()
        .unwrap_or_default();
    rustledger_booking::present_inventory(BookingMethod::Average, &mut realized)
        .map_err(|e| QueryError::Evaluation(e.to_string()))?;
    Ok(Some(realized))
}
