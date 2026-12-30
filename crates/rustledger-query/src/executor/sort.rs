//! Sorting and pivoting functions.

use rustc_hash::FxHashMap as HashMap;

use crate::ast::{Expr, Literal, OrderSpec, SortDirection, Target};
use crate::error::QueryError;

use super::Executor;
use super::types::{KeyIndex, QueryResult, Row, Value, hash_single_value};

/// Find a result column by name, exact match first, then case-insensitively.
///
/// Result headers became mixed-case with #2164: a bare column or a user alias
/// is lowercased (`SELECT DATE` heads `date`), while a function target keeps
/// its source spelling (`SUM(number)`). Meanwhile an ORDER BY / PIVOT BY
/// reference carries whatever the query wrote, and the synthetic hidden
/// columns from `find_hidden_order_by_targets` are named by the expression's
/// source text. Those three conventions disagree on case, so an exact match
/// alone fails in every direction -- `ORDER BY DATE` against a `date` header,
/// and `ORDER BY MIN(date)` against the `min(date)` hidden column.
///
/// Exact first so an exact hit always wins when two columns differ only by
/// case.
fn find_column(columns: &[String], name: &str) -> Option<usize> {
    if let Some(i) = columns.iter().position(|c| c == name) {
        return Some(i);
    }
    // `to_lowercase`, not `eq_ignore_ascii_case`: the headers were produced by
    // Unicode `to_lowercase` in `target_header` and the alias path, so an
    // ASCII-only comparison here would disagree with them. `SELECT date AS
    // DÄTE ORDER BY DÄTE` heads the result `däte` and then failed to find it
    // (#2164 review).
    let lower = name.to_lowercase();
    columns.iter().position(|c| c.to_lowercase() == lower)
}

/// Whether `a` and `b` are the same expression to bean-query, which compares
/// compiled expressions: parentheses around either aside, and a function
/// named in any case (`year(date)` is `YEAR(date)`; the parser keeps a
/// function name's spelling for the header).
fn same_expression(a: &Expr, b: &Expr) -> bool {
    match (super::unparenthesized(a), super::unparenthesized(b)) {
        (Expr::Function(f), Expr::Function(g)) => {
            f.name.eq_ignore_ascii_case(&g.name)
                && f.args.len() == g.args.len()
                && f.args
                    .iter()
                    .zip(&g.args)
                    .all(|(x, y)| same_expression(x, y))
        }
        (a, b) => a == b,
    }
}

impl Executor<'_> {
    pub(super) fn sort_results(
        &self,
        result: &mut QueryResult,
        order_by: &[OrderSpec],
        // The SELECT targets, which an ORDER BY expression resolves to by
        // expression (`order_by_name`), not by its spelling (#3558).
        targets: &[Target],
        // Number of user-visible SELECT columns. `result.columns` may have
        // trailing hidden ORDER BY columns appended (stripped after sorting),
        // so positional ordinals must be range-checked against this, not
        // `result.columns.len()`, or `ORDER BY <n>` could address a hidden
        // column instead of erroring.
        visible_cols: usize,
    ) -> Result<(), QueryError> {
        if order_by.is_empty() {
            return Ok(());
        }

        // Resolve ORDER BY expressions to column indices
        let mut sort_specs: Vec<(usize, bool)> = Vec::new();
        for spec in order_by {
            // Try to resolve the expression to a column index
            let idx = match &spec.expr {
                // Positional ORDER BY: `ORDER BY 1` sorts by the first SELECT
                // column (1-based), matching beanquery / SQL. Without this the
                // integer is treated as a constant expression and silently
                // no-ops the sort.
                Expr::Literal(Literal::Integer(n)) => {
                    let n = *n;
                    if n < 1 || (n as usize) > visible_cols {
                        return Err(QueryError::Evaluation(format!(
                            "ORDER BY position {n} is out of range (1..={visible_cols})"
                        )));
                    }
                    (n as usize) - 1
                }
                // Case-insensitive fallback: result headers are the column's
                // own (lowercase) name since #2164, so `ORDER BY DATE` must
                // still find the `date` column. bean-query accepts this.
                Expr::Column(name) => find_column(&result.columns, name)
                    .ok_or_else(|| QueryError::UnknownColumn(name.clone()))?,
                Expr::Function(func) => {
                    // First try to find a column with the function name (e.g., "sum" for sum(amount))
                    // Then try the full expression string (e.g., "account_sortkey(account)")
                    //
                    // `header_name`, not `Display`, for the same reason as the
                    // arm below: `Display` parenthesizes a binary argument, so
                    // `abs(number + 1)` looked for `abs((number + 1))` against
                    // an `abs(number + 1)` header. `abs(number)` worked, which
                    // is why the bug hid here -- an argument has to be compound
                    // before the two spellings part company (#2177 review).
                    let expr_str = self.order_by_name(&spec.expr, targets);
                    find_column(&result.columns, &func.name)
                        .or_else(|| find_column(&result.columns, &expr_str))
                        .ok_or_else(|| {
                            QueryError::Evaluation(format!(
                                "ORDER BY expression not found in SELECT: {expr_str}"
                            ))
                        })?
                }
                _ => {
                    // For other expression kinds (binary ops, literals, etc.),
                    // look up by the name the HEADER uses.
                    //
                    // `Display` is not that name and never was: it parenthesizes,
                    // so `ORDER BY number + 1` looked for `(number + 1)` while the
                    // header said `number + 1`, and the sort failed on a query
                    // bean-query answers. Before #2175 the header was `col0`, so
                    // the lookup missed for a different reason -- the query has
                    // never worked (#2177).
                    //
                    // `find_column`'s case-insensitive fallback cannot bridge it:
                    // the two spellings differ by punctuation, not case.
                    //
                    // The name is the header of the target holding the same
                    // expression when there is one, which is the query's own
                    // text (`SELECT number*2 ORDER BY number * 2`, #3558).
                    let expr_str = self.order_by_name(&spec.expr, targets);
                    find_column(&result.columns, &expr_str).ok_or_else(|| {
                        QueryError::Evaluation(format!(
                            "ORDER BY expression not found in SELECT: {expr_str}"
                        ))
                    })?
                }
            };
            let ascending = spec.direction != SortDirection::Desc;
            sort_specs.push((idx, ascending));
        }

        // An inventory sorts by its positions sorted, compared in turn (#2445).
        // Sorting them inside the comparison would sort each row's inventory
        // O(log n) times; `ORDER BY balance` over the example ledger took
        // twice as long. So when a sort column holds inventories, prepare
        // every row's keys once and sort the row indices by them.
        let sorts_inventories = sort_specs.iter().any(|(idx, _)| {
            result
                .rows
                .iter()
                .any(|row| matches!(row.get(*idx), Some(Value::Inventory(_))))
        });
        if sorts_inventories {
            enum Key {
                Positions(Vec<rustledger_core::Position>),
                Value(Value),
                Missing,
            }
            let keys: Vec<Vec<Key>> = result
                .rows
                .iter()
                .map(|row| {
                    sort_specs
                        .iter()
                        .map(|(idx, _)| match row.get(*idx) {
                            Some(Value::Inventory(inv)) => Key::Positions(
                                Self::sorted_positions(inv).into_iter().cloned().collect(),
                            ),
                            Some(value) => Key::Value(value.clone()),
                            None => Key::Missing,
                        })
                        .collect()
                })
                .collect();
            result.sort_by_row_index(|i, j| {
                for (k, (_, ascending)) in sort_specs.iter().enumerate() {
                    let ord = match (&keys[i][k], &keys[j][k]) {
                        (Key::Positions(a), Key::Positions(b)) => Self::position_lists_order(a, b),
                        (Key::Value(a), Key::Value(b)) => self.compare_values_for_sort(a, b),
                        // NULL sorts before an inventory, as before any value;
                        // anything else against one is unordered.
                        (Key::Value(Value::Null), Key::Positions(_)) => std::cmp::Ordering::Less,
                        (Key::Positions(_), Key::Value(Value::Null)) => std::cmp::Ordering::Greater,
                        _ => std::cmp::Ordering::Equal,
                    };
                    if ord != std::cmp::Ordering::Equal {
                        return if *ascending { ord } else { ord.reverse() };
                    }
                }
                std::cmp::Ordering::Equal
            });
            return Ok(());
        }

        // Sort the rows. Use `QueryResult::sort_by` (not `result.rows.sort_by`)
        // so the per-row `row_group_keys` sidecar stays in lockstep — without
        // this, the renderer would apply a row's currency hint to a different
        // row's content after sort.
        result.sort_by(|a, b| {
            for (idx, ascending) in &sort_specs {
                if *idx >= a.len() || *idx >= b.len() {
                    continue;
                }
                let ord = self.compare_values_for_sort(&a[*idx], &b[*idx]);
                if ord != std::cmp::Ordering::Equal {
                    return if *ascending { ord } else { ord.reverse() };
                }
            }
            std::cmp::Ordering::Equal
        });

        Ok(())
    }
    /// The order PIVOT BY lays its values out in: ORDER BY's ascending
    /// comparison, NULL first, with ties between distinct values (amounts
    /// in different currencies, values of different types) broken by
    /// their rendering, so the order depends on the values alone (#2440).
    fn pivot_order(&self, a: &Value, b: &Value) -> std::cmp::Ordering {
        self.compare_values_for_sort(a, b)
            .then_with(|| Self::value_to_string(a).cmp(&Self::value_to_string(b)))
    }

    /// Apply the PIVOT BY transformation, matching bean-query semantics
    /// (issue #1034).
    ///
    /// **Syntax**: `PIVOT BY <row_key_col>, <spread_col>` — exactly two
    /// columns. The FIRST column is kept as the row key; the SECOND column's
    /// distinct values become the new column headers (matching bean-query's
    /// `test_pivot_one_column`). All other columns become "value" cells,
    /// populated at the intersection of (`row_key_col` value, `spread_col`
    /// value).
    ///
    /// **Validation** (rules 1–3 match `_compile_pivot_by` in
    /// `beanquery/compiler.py`; rule 4 is rledger-specific):
    /// - exactly two pivot columns (`PivotWrongArity` otherwise)
    /// - the two columns must differ (`PivotSameColumn` otherwise)
    /// - the second column must be a GROUP BY target
    ///   (`PivotSecondNotInGroupBy` otherwise)
    /// - PIVOT BY requires an explicit `GROUP BY` clause
    ///   (`PivotWithoutGroupBy` otherwise). Bean-query reaches the
    ///   same outcome through grammar — the second-must-be-in-GROUP-BY
    ///   rule is only checked when GROUP BY exists, but their parser
    ///   typically rejects PIVOT-without-GROUP-BY queries earlier.
    ///   rledger's parser is more permissive, so we surface the case
    ///   with a specific error rather than the misleading "second
    ///   column not in GROUP BY".
    ///
    /// **Input contract**: callers should provide `result` with at most
    /// one row per `(key_col, pivot_value_col)` pair — the typical
    /// guarantee from `GROUP BY <key>, <pivot_value>`. If the input has
    /// duplicate `(key, pivot_value)` rows, only the first one in row
    /// order contributes its value cells; later duplicates are silently
    /// ignored. Validator-rejected aggregate queries always satisfy
    /// this; non-aggregate queries with PIVOT would need the caller to
    /// enforce uniqueness.
    ///
    /// **Pipeline ordering**: this runs AFTER `sort_results` and the
    /// hidden-column strip (`execute_select`), so `result.columns`
    /// holds only the visible select targets in the user-requested
    /// sort order. That contract is what makes the strip+pivot
    /// interaction (item #4 of #1034) cleanly disappear.
    ///
    /// **Axis order** (#2440): the new COLUMNS are the spread values sorted
    /// by value, as bean-query's `sorted(keys)` and `DuckDB`'s `PIVOT` order
    /// them, whatever the ORDER BY: a column layout that followed the rows'
    /// first appearance moved whenever the data did. The ROWS keep the
    /// query's ORDER BY (`ordered`), which bean-query sorts away by the key
    /// column; with no ORDER BY they are sorted by that key, as there.
    pub(super) fn apply_pivot(
        &self,
        result: &QueryResult,
        pivot_exprs: &[Expr],
        group_by: &Option<Vec<Expr>>,
        targets: &[Target],
        ordered: bool,
    ) -> Result<QueryResult, QueryError> {
        // The parser uses `at_least(1)` for the PIVOT BY clause and
        // execute_select only calls this fn inside `if let Some(pivot_exprs)`,
        // so an empty slice is unreachable. Belt-and-suspenders.
        debug_assert!(
            !pivot_exprs.is_empty(),
            "apply_pivot called with empty pivot_exprs (parser invariant violated)"
        );

        // Validation #1: arity. Bean-query requires exactly two columns.
        if pivot_exprs.len() != 2 {
            return Err(QueryError::PivotWrongArity(pivot_exprs.len()));
        }

        // Validation #2: PIVOT BY requires an explicit GROUP BY clause.
        // Implicit grouping (aggregates without GROUP BY) produces a
        // single-row result whose key dimension is undefined — PIVOT
        // can't identify a row key from such a result. Reject early
        // so the user gets a specific error, not the misleading
        // "second column not in GROUP BY".
        let Some(gb) = group_by.as_ref() else {
            return Err(QueryError::PivotWithoutGroupBy);
        };

        // `PIVOT BY <row_key>, <spread>`: the FIRST column stays as the row key;
        // the SECOND column's distinct values become the new columns (matching
        // beanquery — previously these two roles were reversed, which inverted
        // the output axes).
        let key_col_idx = self.resolve_pivot_by(result, &pivot_exprs[0], targets)?;
        let pivot_value_col_idx = self.resolve_pivot_by(result, &pivot_exprs[1], targets)?;

        // Validation #3: the two columns must differ.
        if pivot_value_col_idx == key_col_idx {
            return Err(QueryError::PivotSameColumn);
        }

        // Validation #4: the second column (the one spread into new columns)
        // must be a GROUP BY target. Resolve each GROUP BY item to its
        // result column as bean-query does and check membership.
        let pivot_in_group_by = gb
            .iter()
            .any(|item| self.group_by_item_names(item, result, targets, pivot_value_col_idx));
        if !pivot_in_group_by {
            return Err(QueryError::PivotSecondNotInGroupBy);
        }

        // Collect unique pivot values, the same by `Value::same_value` as
        // GROUP BY counts them (#3512); a hash hit is confirmed with it, so a
        // bare 64-bit collision does not merge two values.
        let mut pivot_values: Vec<Value> = Vec::new();
        let mut pivot_index = KeyIndex::default();
        for row in &result.rows {
            let v = row.get(pivot_value_col_idx).cloned().unwrap_or(Value::Null);
            if pivot_index
                .find_or_insert(std::slice::from_ref(&v), pivot_values.len(), |i| {
                    std::slice::from_ref(&pivot_values[i])
                })
                .is_none()
            {
                pivot_values.push(v);
            }
        }
        // Then sort them by value, so the column layout is a property of
        // the values alone (#2440): it used to be their first appearance
        // in the sorted rows, so an ORDER BY on anything else, or none,
        // laid the columns out in ledger order, and one new transaction
        // could reorder them. bean-query sorts them the same way, but
        // crashes on a NULL among them (`'<' not supported between
        // 'str' and 'NoneType'`); here NULL sorts first, as ORDER BY
        // puts it.
        pivot_values.sort_by(|a, b| self.pivot_order(a, b));

        // The "value" cells to place at each (key, pivot_value)
        // intersection are EVERY OTHER column that's not the pivot and
        // not the key. Today the typical query has exactly one such
        // column (the aggregate), but the design generalizes.
        let value_col_idxs: Vec<usize> = (0..result.columns.len())
            .filter(|i| *i != pivot_value_col_idx && *i != key_col_idx)
            .collect();

        // Build new column names. Layout: [key_col, <value_col × pivot_value>...].
        //
        // Naming follows bean-query's `EvalPivot` (`query_compile.py`), which
        // sets these names in the EVALUATOR and exposes them through its API —
        // they are part of the result's structure, not something its renderer
        // decorates. That is why this one is matched where the `BALANCES` /
        // `JOURNAL` names (#2221) and the inventory slot layout (#2222) are
        // deliberately not: those are a name-less query template and a column
        // renderer respectively, so reproducing them would mean reproducing an
        // artifact.
        //
        // Each of the three parts is also the better answer on its own terms
        // (#2217):
        //
        // * The key column is `<key>/<spread>`, e.g. `account/year`. The
        //   pivot key genuinely spans two source columns; naming it after
        //   only the first drops the spread column's name.
        // * A value column is `<pivot_value>/<value_col>`, e.g.
        //   `2024/sum(number)`. Columns are emitted grouped by pivot value
        //   (the loop below is pivot-value-outer, matching bean-query's
        //   `product(keys, other(columns))`), so leading with the pivot value
        //   is what the column ORDER already does. Naming it the other way
        //   round described the layout backwards.
        // * No spaces around the separator.
        //
        // Single-value-column case (the typical SUM(number) shape) keeps just
        // the pivot value as the header, which bean-query also does — its
        // `nother > 1` branch is the only one that qualifies with a column
        // name. A single-aggregate header like `USD` is what users expect
        // from the typical pivot, and both tools agree on it.
        let mut new_columns: Vec<String> =
            Vec::with_capacity(1 + value_col_idxs.len() * pivot_values.len());
        new_columns.push(format!(
            "{}/{}",
            result.columns[key_col_idx], result.columns[pivot_value_col_idx]
        ));
        for pv in &pivot_values {
            let pv_str = Self::pivot_header(pv);
            if value_col_idxs.len() == 1 {
                new_columns.push(pv_str);
            } else {
                for &vci in &value_col_idxs {
                    new_columns.push(format!("{pv_str}/{}", result.columns[vci]));
                }
            }
        }

        let mut new_result = QueryResult::new(new_columns);

        // Group rows by their key-column value, preserving first-seen
        // order so the post-sort row order survives into the pivot. Keys
        // are the same by `Value::same_value`, as GROUP BY counts them
        // (#3512); a hash hit is confirmed with it, so a bare 64-bit
        // collision does not merge two keys.
        let mut groups: Vec<(Value, Vec<&Row>)> = Vec::new();
        let mut group_index = KeyIndex::default();
        for row in &result.rows {
            let key = row.get(key_col_idx).cloned().unwrap_or(Value::Null);
            match group_index.find_or_insert(std::slice::from_ref(&key), groups.len(), |i| {
                std::slice::from_ref(&groups[i].0)
            }) {
                Some(idx) => groups[idx].1.push(row),
                None => groups.push((key, vec![row])),
            }
        }
        // With no ORDER BY, the rows are the row keys sorted by value, as
        // bean-query sorts them. With one, they keep it: bean-query sorts
        // the rows by key regardless and drops the ORDER BY it accepted,
        // which is a bug not to copy (#2440).
        if !ordered {
            groups.sort_by(|a, b| self.pivot_order(&a.0, &b.0));
        }

        // Build pivoted rows.
        for (key, group_rows) in groups {
            let mut new_row: Vec<Value> =
                Vec::with_capacity(1 + value_col_idxs.len() * pivot_values.len());
            new_row.push(key);

            // For each pivot value, find the input row in this group
            // whose pivot column is the same value (`Value::same_value`,
            // the equivalence `pivot_values` was deduplicated by); pull the
            // value-column cell. A hash hit is confirmed with it, as above.
            //
            // If multiple input rows share the same `(key, pivot_value)`
            // pair, only the first one wins — see "Input contract" in
            // the function docstring.
            let mut pivot_lookup: HashMap<u64, Vec<&Row>> = HashMap::default();
            for &row in &group_rows {
                let pv = row.get(pivot_value_col_idx).unwrap_or(&Value::Null);
                pivot_lookup
                    .entry(hash_single_value(pv))
                    .or_default()
                    .push(row);
            }

            for pv in &pivot_values {
                let pv_hash = hash_single_value(pv);
                let matched = pivot_lookup.get(&pv_hash).and_then(|bucket| {
                    bucket.iter().find(|row| {
                        row.get(pivot_value_col_idx)
                            .unwrap_or(&Value::Null)
                            .same_value(pv)
                    })
                });
                for &vci in &value_col_idxs {
                    let cell = matched
                        .and_then(|row| row.get(vci))
                        .cloned()
                        .unwrap_or(Value::Null);
                    new_row.push(cell);
                }
            }

            new_result.add_row(new_row);
        }

        Ok(new_result)
    }
    /// A spread value as a PIVOT BY column header: Python's `str()` of it,
    /// as bean-query's `EvalPivot` names the column (`f'{key}'`).
    ///
    /// The BQL `str()` rendering ([`Self::value_to_str`]), so a header reads
    /// as the value converts: a position is `10 HOOL {10 USD, 2024-01-02}`,
    /// with no space inside the braces, and a number is `1E-7` for
    /// `0.0000001` (#3543). This was the cell-grouping string
    /// [`Self::value_to_string`], which writes `{ 10 USD, …}` (#3520). Two
    /// values differ from `str()`, because bean-query's `str()` special-cases
    /// them and its header does not: a boolean is `True` / `False` (`str()`
    /// gives `TRUE` / `FALSE`), and NULL is `None` (`str()` gives NULL).
    pub(super) fn pivot_header(val: &Value) -> String {
        match val {
            Value::Boolean(b) => if *b { "True" } else { "False" }.to_string(),
            Value::Null => "None".to_string(),
            _ => match Self::value_to_str(val) {
                Ok(Value::String(s)) => s,
                _ => Self::value_to_string(val),
            },
        }
    }

    /// The result column a `PIVOT BY` item names.
    ///
    /// A name (an unquoted one, which the parser has folded to lower case, or
    /// a double-quoted one, kept as written) must be a column header exactly,
    /// as bean-query's `_compile_pivot_by` looks it up in a dict of target
    /// names: `PIVOT BY "YEAR"` does not name the column `year`, and
    /// `PIVOT BY "acct"` does not name `AS "Acct"` (#3564). Other items (an
    /// index; an unquoted expression, which bean-query's grammar rejects and
    /// rledger takes as an extension) resolve as [`Self::find_pivot_column`]
    /// does.
    fn resolve_pivot_by(
        &self,
        result: &QueryResult,
        pivot_expr: &Expr,
        targets: &[Target],
    ) -> Result<usize, QueryError> {
        let Expr::Column(name) = pivot_expr else {
            return self.find_pivot_column(result, pivot_expr, targets);
        };
        if let Some(idx) = result.columns.iter().position(|c| c == name) {
            return Ok(idx);
        }
        let hint = find_column(&result.columns, name).map_or_else(String::new, |i| {
            format!(
                " (names are case-sensitive here: did you mean \"{}\"?)",
                result.columns[i]
            )
        });
        Err(QueryError::Evaluation(format!(
            "PIVOT BY column '{name}' not found in SELECT{hint}"
        )))
    }

    /// Whether GROUP BY item `item` names result column `col`, resolved as
    /// bean-query's `_compile_group_by` resolves it (#3568): an index
    /// (1-based); a name that is a column header exactly (a target name);
    /// otherwise an expression, naming the target that computes the same
    /// expression. So `SELECT year AS y ... GROUP BY year PIVOT BY 1, y`
    /// finds `year` in the target headed `y`.
    ///
    /// The target of a column is known positionally only without a `*`,
    /// which expands to several columns; with one, an expression item falls
    /// back to [`Self::find_pivot_column`].
    fn group_by_item_names(
        &self,
        item: &Expr,
        result: &QueryResult,
        targets: &[Target],
        col: usize,
    ) -> bool {
        if let Expr::Literal(Literal::Integer(n)) = item {
            return usize::try_from(*n).ok().and_then(|n| n.checked_sub(1)) == Some(col);
        }
        if let Expr::Column(name) = item
            && let Some(i) = result.columns.iter().position(|c| c == name)
        {
            return i == col;
        }
        if targets.iter().any(|t| matches!(t.expr, Expr::Wildcard)) {
            return self.find_pivot_column(result, item, targets).ok() == Some(col);
        }
        targets
            .get(col)
            .is_some_and(|t| same_expression(&t.expr, item))
    }

    /// The result column `pivot_expr` names, a name matched regardless of
    /// case: for a `PIVOT BY` item that is not a name (an index, an
    /// expression), and for a GROUP BY item of a `SELECT *` query in the
    /// membership check ([`Self::group_by_item_names`]). A `PIVOT BY` name
    /// goes through [`Self::resolve_pivot_by`], which matches it exactly.
    pub(super) fn find_pivot_column(
        &self,
        result: &QueryResult,
        pivot_expr: &Expr,
        targets: &[Target],
    ) -> Result<usize, QueryError> {
        match pivot_expr {
            Expr::Column(name) => {
                let upper_name = name.to_uppercase();
                result
                    .columns
                    .iter()
                    .position(|c| c.to_uppercase() == upper_name)
                    .ok_or_else(|| {
                        QueryError::Evaluation(format!(
                            "PIVOT BY column '{name}' not found in SELECT"
                        ))
                    })
            }
            // 1-based, as bean-query's `_compile_pivot_by` takes it, with
            // its wording: `0` is invalid there, not the first column
            // (#3568).
            Expr::Literal(Literal::Integer(n)) => usize::try_from(*n)
                .ok()
                .and_then(|n| n.checked_sub(1))
                .filter(|&idx| idx < result.columns.len())
                .ok_or_else(|| QueryError::PivotInvalidIndex(n.to_string())),
            Expr::Literal(Literal::Number(n)) => {
                // Defensive: literal whole numbers parse as Integer (issue #938),
                // so this arm is only reachable for fractional literals like `1.0`.
                use rust_decimal::prelude::ToPrimitive;
                n.to_usize()
                    .and_then(|n| n.checked_sub(1))
                    .filter(|&idx| idx < result.columns.len())
                    .ok_or_else(|| QueryError::PivotInvalidIndex(n.to_string()))
            }
            Expr::Function(func) => {
                // Two-tier resolution matching `sort_results`'s ORDER BY
                // logic: try the bare function name first (e.g.
                // `YEAR(date)` → column `year`), then fall back to the
                // full expression string (e.g. column literally named
                // `YEAR(date)`). Same convention as bean-query's column
                // naming.
                //
                // Without this, `PIVOT BY YEAR(date), account` would
                // fail at find_pivot_column AND `GROUP BY YEAR(date)`
                // would silently be skipped from the membership check
                // — misreporting `PivotSecondNotInGroupBy` for valid
                // queries (Copilot review on PR #1037).
                let expr_str = self.order_by_name(pivot_expr, targets);
                let upper_func = func.name.to_uppercase();
                result
                    .columns
                    .iter()
                    .position(|c| c.to_uppercase() == upper_func)
                    .or_else(|| find_column(&result.columns, &expr_str))
                    .ok_or_else(|| {
                        QueryError::Evaluation(format!(
                            "PIVOT BY expression '{expr_str}' not found in SELECT"
                        ))
                    })
            }
            _ => {
                // For other expression kinds (binary ops, literals,
                // etc.) try the full expression string against column
                // names — matches the hidden-column alias convention
                // used by `find_hidden_order_by_targets`.
                // A target holding the same expression is found by its
                // header, the query's text, as ORDER BY finds it (#3558).
                let expr_str = self.order_by_name(pivot_expr, targets);
                find_column(&result.columns, &expr_str).ok_or_else(|| {
                    QueryError::Evaluation(format!(
                        "PIVOT BY expression '{expr_str}' not found in SELECT"
                    ))
                })
            }
        }
    }

    /// Convert a value to string for display/grouping.
    pub(super) fn value_to_string(val: &Value) -> String {
        match val {
            Value::String(s) => s.clone(),
            Value::Number(n) => n.to_string(),
            Value::Integer(i) => i.to_string(),
            Value::Date(d) => d.to_string(),
            Value::Boolean(b) => b.to_string(),
            Value::Amount(a) => format!("{} {}", a.number, a.currency),
            Value::Position(p) => p.to_string(),
            Value::Inventory(inv) => inv.to_string(),
            Value::StringSet(ss) => ss.join(", "),
            Value::Set(values) => {
                // Format set elements as comma-separated values
                let strs: Vec<String> = values.iter().map(Self::value_to_string).collect();
                format!("({})", strs.join(", "))
            }
            Value::Metadata(meta) => {
                // Render each metadata value through the same Value path as
                // every other cell, so a string shows as `good` rather than
                // the Debug form `String("good")`.
                let pairs: Vec<String> = meta
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "{k}: {}",
                            Self::value_to_string(&Self::meta_value_to_value(Some(v)))
                        )
                    })
                    .collect();
                format!("{{{}}}", pairs.join(", "))
            }
            Value::Interval(i) => format!("{} {:?}", i.count, i.unit),
            // `str(meta)` on a per-type table prints its location keys too,
            // as bean-query's `str()` of that dict does (#3517).
            Value::Object(obj) | Value::TableMeta(obj) => {
                // Format object as {key: value, ...}
                let pairs: Vec<String> = obj
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", Self::value_to_string(v)))
                    .collect();
                format!("{{{}}}", pairs.join(", "))
            }
            Value::Null => "NULL".to_string(),
        }
    }
}
