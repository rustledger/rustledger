//! Print a parsed BQL query back as BQL that parses to the same tree.
//!
//! `Expr`'s `Display` is no such printer: it brackets every binary node,
//! which reads back with `Paren` nodes the tree did not have. This one
//! prints each node as the grammar reads it: binary operators unbracketed
//! (the tree already holds a `Paren` wherever the source grouped against
//! precedence), the quote a string was written with, a decimal's scale, and
//! every alias quoted (an unquoted one was folded to lower case already).
//!
//! It returns `None` for the few trees whose text it cannot make
//! unambiguous: a column or function named like a keyword (`not`, `from`,
//! `distinct`, ...), whose reading depends on spacing the tree does not
//! keep, and a FROM filter that starts with a modifier's word.

use rustledger_query::ast::{
    BinaryOperator, Expr, FromClause, InsertSource, Literal, OrderSpec, Query, QuoteStyle,
    SelectQuery, SortDirection, UnaryOperator, WindowSpec,
};

/// Words whose reading as a column or function name depends on context.
const KEYWORDS: &[&str] = &[
    "and",
    "as",
    "asc",
    "at",
    "between",
    "by",
    "clear",
    "close",
    "create",
    "desc",
    "distinct",
    "false",
    "from",
    "group",
    "having",
    "in",
    "insert",
    "into",
    "is",
    "limit",
    "not",
    "null",
    "on",
    "open",
    "or",
    "order",
    "over",
    "partition",
    "pivot",
    "select",
    "table",
    "true",
    "values",
    "where",
];

fn is_keyword(name: &str) -> bool {
    KEYWORDS.iter().any(|k| name.eq_ignore_ascii_case(k))
}

/// `query`'s tree as `Debug` writes it, with every target's source text
/// ([`Target::text`](rustledger_query::ast::Target::text)) dropped: what a
/// round trip compares.
///
/// The text is what the query wrote, spacing and comments included, so it
/// names the column as bean-query does (#3558). The printer writes its own
/// spacing, so the text cannot survive a round trip and is no part of the
/// tree it checks, as `Target`'s `PartialEq` leaves it out.
pub fn tree(query: &Query) -> String {
    fn select(s: &mut SelectQuery) {
        for target in &mut s.targets {
            target.text = None;
        }
        from(s.from.as_mut());
    }
    fn from(f: Option<&mut FromClause>) {
        if let Some(sub) = f.and_then(|f| f.subquery.as_deref_mut()) {
            select(sub);
        }
    }
    let mut query = query.clone();
    match &mut query {
        Query::Select(s) => select(s),
        Query::Journal(j) => from(j.from.as_mut()),
        Query::Balances(b) => from(b.from.as_mut()),
        Query::Print(p) => from(p.from.as_mut()),
        Query::CreateTable(c) => {
            if let Some(s) = c.as_select.as_deref_mut() {
                select(s);
            }
        }
        Query::Insert(i) => {
            if let InsertSource::Select(s) = &mut i.source {
                select(s);
            }
        }
    }
    format!("{query:?}")
}

/// `query` as BQL, or `None` if it cannot be printed unambiguously.
pub fn query(query: &Query) -> Option<String> {
    let mut out = String::new();
    match query {
        Query::Select(select) => print_select(select, &mut out)?,
        Query::Journal(journal) => {
            out.push_str("JOURNAL");
            if !journal.account_pattern.is_empty() {
                out.push(' ');
                out.push_str(&string(&journal.account_pattern));
            }
            if let Some(at) = &journal.at_function {
                out.push_str(" AT ");
                out.push_str(at);
            }
            if let Some(from) = &journal.from {
                print_from(from, &mut out)?;
            }
        }
        Query::Balances(balances) => {
            out.push_str("BALANCES");
            if let Some(at) = &balances.at_function {
                out.push_str(" AT ");
                out.push_str(at);
            }
            if let Some(from) = &balances.from {
                print_from(from, &mut out)?;
            }
            if let Some(filter) = &balances.where_clause {
                out.push_str(" WHERE ");
                print_expr(filter, &mut out)?;
            }
        }
        Query::Print(print) => {
            out.push_str("PRINT");
            if let Some(from) = &print.from {
                print_from(from, &mut out)?;
            }
        }
        Query::CreateTable(create) => {
            out.push_str("CREATE TABLE ");
            out.push_str(&create.table_name);
            if !create.columns.is_empty() {
                let columns: Vec<String> = create
                    .columns
                    .iter()
                    .map(|c| match &c.type_hint {
                        Some(t) => format!("{} {t}", c.name),
                        None => c.name.clone(),
                    })
                    .collect();
                out.push_str(&format!(" ({})", columns.join(", ")));
            }
            if let Some(select) = &create.as_select {
                out.push_str(" AS ");
                print_select(select, &mut out)?;
            }
        }
        Query::Insert(insert) => {
            out.push_str("INSERT INTO ");
            out.push_str(&insert.table_name);
            if let Some(columns) = &insert.columns {
                out.push_str(&format!(" ({})", columns.join(", ")));
            }
            out.push(' ');
            match &insert.source {
                InsertSource::Values(rows) => {
                    out.push_str("VALUES ");
                    for (i, row) in rows.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        print_list("(", row, ")", &mut out)?;
                    }
                }
                InsertSource::Select(select) => print_select(select, &mut out)?,
            }
        }
    }
    Some(out)
}

fn print_select(select: &SelectQuery, out: &mut String) -> Option<()> {
    out.push_str("SELECT ");
    if select.distinct {
        out.push_str("DISTINCT ");
    }
    for (i, target) in select.targets.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        print_expr(&target.expr, out)?;
        if let Some(alias) = &target.alias {
            out.push_str(&format!(" AS \"{}\"", alias.replace('"', "\"\"")));
        }
    }
    if let Some(from) = &select.from {
        print_from(from, out)?;
    }
    if let Some(filter) = &select.where_clause {
        out.push_str(" WHERE ");
        print_expr(filter, out)?;
    }
    if let Some(group_by) = &select.group_by {
        print_list(" GROUP BY ", group_by, "", out)?;
    }
    if let Some(having) = &select.having {
        out.push_str(" HAVING ");
        print_expr(having, out)?;
    }
    if let Some(order_by) = &select.order_by {
        out.push_str(" ORDER BY ");
        print_order(order_by, out)?;
    }
    if let Some(pivot_by) = &select.pivot_by {
        print_list(" PIVOT BY ", pivot_by, "", out)?;
    }
    if let Some(limit) = select.limit {
        out.push_str(&format!(" LIMIT {limit}"));
    }
    Some(())
}

/// ` FROM ...`: a subquery, a table, or the filter (first, as beanquery
/// writes it) and the modifiers.
fn print_from(from: &FromClause, out: &mut String) -> Option<()> {
    out.push_str(" FROM ");
    if let Some(subquery) = &from.subquery {
        out.push('(');
        print_select(subquery, out)?;
        out.push(')');
        return Some(());
    }
    if let Some(table) = &from.table_name {
        out.push_str(table);
        return Some(());
    }
    let mut parts = Vec::new();
    if let Some(filter) = &from.filter {
        let mut text = String::new();
        print_expr(filter, &mut text)?;
        let first = text
            .split(|c: char| !c.is_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        if ["open", "close", "clear"]
            .iter()
            .any(|w| first.eq_ignore_ascii_case(w))
        {
            return None;
        }
        // A filter printed as one bare word reads back as a table name when
        // a clause keyword, `)`, `;` or the end follows it (the parser's
        // `table_from`): a column (`FROM account WHERE`), and the literals
        // `TRUE`, `FALSE` and `NULL` (`FROM TRUE ORDER BY`, #3151). A unary
        // `+`, which the tree does not keep, makes it an expression; a
        // `(...)` would too, but reads back with a `Paren` node the tree
        // did not have.
        if is_bare_word(&text) {
            text.insert(0, '+');
        }
        parts.push(text);
    }
    if let Some(date) = from.open_on {
        parts.push(format!("OPEN ON {date}"));
    }
    if from.close {
        parts.push(match from.close_on {
            Some(date) => format!("CLOSE ON {date}"),
            None => "CLOSE".to_string(),
        });
    }
    if from.clear {
        parts.push("CLEAR".to_string());
    }
    out.push_str(&parts.join(" "));
    Some(())
}

/// `text` is one identifier-shaped word (`account`, `TRUE`, `café`), the
/// shape the parser's table name takes.
fn is_bare_word(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c.is_alphanumeric())
}

fn print_order(specs: &[OrderSpec], out: &mut String) -> Option<()> {
    for (i, spec) in specs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        print_expr(&spec.expr, out)?;
        out.push_str(match spec.direction {
            SortDirection::Asc => " ASC",
            SortDirection::Desc => " DESC",
        });
    }
    Some(())
}

fn print_list(open: &str, items: &[Expr], close: &str, out: &mut String) -> Option<()> {
    out.push_str(open);
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        print_expr(item, out)?;
    }
    out.push_str(close);
    Some(())
}

/// A string literal with `value`: in double quotes unless it holds one, in
/// which case it came from single quotes, where every `'` it holds is
/// doubled already (`''` is kept verbatim).
fn string(value: &str) -> String {
    if value.contains('"') {
        format!("'{value}'")
    } else {
        format!("\"{value}\"")
    }
}

fn print_literal(literal: &Literal, out: &mut String) {
    match literal {
        Literal::String(s) => {
            let q = s.quote().unwrap_or(QuoteStyle::Double).char();
            out.push_str(&format!("{q}{}{q}", s.value()));
        }
        // A decimal with no fractional digits reads back as an integer
        // unless written with its point (`5.`).
        Literal::Number(n) if n.scale() == 0 => out.push_str(&format!("{n}.")),
        Literal::Number(n) => out.push_str(&n.to_string()),
        Literal::Integer(n) => out.push_str(&n.to_string()),
        Literal::Date(d) => out.push_str(&d.to_string()),
        Literal::Boolean(true) => out.push_str("TRUE"),
        Literal::Boolean(false) => out.push_str("FALSE"),
        Literal::Null => out.push_str("NULL"),
    }
}

fn print_expr(expr: &Expr, out: &mut String) -> Option<()> {
    match expr {
        Expr::Wildcard => out.push('*'),
        Expr::Column(name) => {
            if is_keyword(name) {
                return None;
            }
            out.push_str(name);
        }
        Expr::Literal(literal) => print_literal(literal, out),
        Expr::Function(call) => {
            if is_keyword(&call.name) {
                return None;
            }
            out.push_str(&call.name);
            print_list("(", &call.args, ")", out)?;
        }
        Expr::Window(window) => {
            if is_keyword(&window.name) {
                return None;
            }
            out.push_str(&window.name);
            print_list("(", &window.args, ")", out)?;
            out.push_str(" OVER (");
            print_window(&window.over, out)?;
            out.push(')');
        }
        Expr::BinaryOp(op) => {
            print_expr(&op.left, out)?;
            out.push(' ');
            out.push_str(match op.op {
                BinaryOperator::NotIn => "NOT IN",
                other => return print_binary_rest(other, &op.right, out),
            });
            out.push(' ');
            print_expr(&op.right, out)?;
        }
        Expr::UnaryOp(op) => match op.op {
            UnaryOperator::Not => {
                out.push_str("NOT ");
                print_expr(&op.operand, out)?;
            }
            UnaryOperator::Neg => {
                out.push('-');
                print_expr(&op.operand, out)?;
            }
            UnaryOperator::IsNull => {
                print_expr(&op.operand, out)?;
                out.push_str(" IS NULL");
            }
            UnaryOperator::IsNotNull => {
                print_expr(&op.operand, out)?;
                out.push_str(" IS NOT NULL");
            }
        },
        Expr::Paren(inner) => {
            out.push('(');
            print_expr(inner, out)?;
            out.push(')');
        }
        Expr::Between { value, low, high } => {
            print_expr(value, out)?;
            out.push_str(" BETWEEN ");
            print_expr(low, out)?;
            out.push_str(" AND ");
            print_expr(high, out)?;
        }
        Expr::Set(items) => {
            print_list("(", items, "", out)?;
            // One element needs its trailing comma to be a set.
            out.push_str(if items.len() == 1 { ",)" } else { ")" });
        }
        // A space before the `.`: `5.y` would read as the decimal `5.`.
        Expr::Attribute { operand, name } => {
            print_expr(operand, out)?;
            out.push_str(" .");
            out.push_str(name);
        }
        Expr::Subscript { operand, key } => {
            print_expr(operand, out)?;
            out.push_str(" [");
            out.push_str(&string(key));
            out.push(']');
        }
    }
    Some(())
}

fn print_binary_rest(op: BinaryOperator, right: &Expr, out: &mut String) -> Option<()> {
    out.push_str(&op.to_string());
    out.push(' ');
    print_expr(right, out)
}

fn print_window(spec: &WindowSpec, out: &mut String) -> Option<()> {
    if let Some(partition_by) = &spec.partition_by {
        print_list("PARTITION BY ", partition_by, "", out)?;
        if spec.order_by.is_some() {
            out.push(' ');
        }
    }
    if let Some(order_by) = &spec.order_by {
        out.push_str("ORDER BY ");
        print_order(order_by, out)?;
    }
    Some(())
}
