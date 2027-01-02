//! The BQL grammar: a hand-written backtracking recursive descent over
//! [`Input`].
//!
//! Each rule is a method that reads what it matches and returns it, or
//! returns `Err(())` with the reason recorded in the input. Alternatives are
//! tried in order ([`Input::choice`]), optional parts are read with
//! [`Input::opt`], and lists with [`Input::separated`]; each rewinds what a
//! failed attempt read. The order of the alternatives decides the errors
//! reported, so it is kept as written.
//!
//! Recursion happens only at a bracket (a parenthesized expression, a
//! call's arguments, a set, a subquery), and every recursive descent passes
//! through [`Input::expr`] or [`Input::select`], which count it against
//! [`MAX_RECURSION`].

use rust_decimal::Decimal;
use std::str::FromStr;

use super::input::{Input, PResult, Pattern, chars, is_ws};
use super::{
    MAX_NESTING_DEPTH, SIGN_AFTER_PLUS, STAR_IS_NOT_A_VALUE, STAR_STANDS_ALONE, note_literal_parsed,
};
use crate::ast::{
    BalancesQuery, BinaryOperator, ColumnDef, CreateTableStmt, Expr, FromClause, FunctionCall,
    InsertSource, InsertStmt, JournalQuery, Literal, OrderSpec, PrintQuery, Query, QuoteStyle,
    QuotedString, SelectQuery, SortDirection, Target, UnaryOperator, WindowFunction, WindowSpec,
};
use rustledger_core::NaiveDate;

/// How many [`Input::expr`] and [`Input::select`] may be open at once.
///
/// The statement opens one (`select` for a SELECT, or the first `expr` of
/// any other), and after that the grammar recurses only at a bracket, each
/// opening one more: a subquery's `(` a `select`, any other `(` an `expr`.
/// The innermost `select` opens one `expr` for its clauses. So a query
/// within [`MAX_NESTING_DEPTH`] brackets, which `parse` checks before the
/// grammar runs, opens at most `MAX_NESTING_DEPTH + 2`, and the bound
/// refuses nothing the pre-scan accepts
/// (`test_parse_deepest_nesting_fits_a_small_stack` parses each shape at the
/// limit). It bounds the grammar's recursion on its own, whatever reaches it,
/// so no input can overflow the stack: past it the parse fails with the
/// nesting error.
pub(super) const MAX_RECURSION: usize = MAX_NESTING_DEPTH + 2;

/// The characters an operator (or the postfix `.` and `[`) after an operand
/// in `expr` starts with. Kept beside the operators' definitions by hand
/// (`multiplicative`, `additive`, `comparison_op` and `postfix`);
/// `test_star_before_every_operator_is_named` pins it.
pub(super) const OPERATOR_STARTS: &str = ".[*/%+-=<>!~";

/// [`OPERATOR_STARTS`] as a set for [`Input::one_of`].
const OPERATOR_START_SET: [Pattern; 12] =
    chars(['.', '[', '*', '/', '%', '+', '-', '=', '<', '>', '!', '~']);

/// A rule, for [`Input::choice`].
type Rule<'r, 'a, T> = &'r dyn Fn(&mut Input<'a>) -> PResult<T>;

/// Which statement a query is, for `statement_errors`.
#[derive(Clone, Copy)]
pub(super) enum Statement {
    Select,
    CreateTable,
    Insert,
    Journal,
    Balances,
    Print,
}

impl<'a> Input<'a> {
    // ---------------------------------------------------------------
    // Combinators
    // ---------------------------------------------------------------

    /// The first of `rules` that matches, each tried from the same place.
    fn choice<T>(&mut self, rules: &[Rule<'_, 'a, T>]) -> PResult<T> {
        let checkpoint = self.save();
        for rule in rules {
            match rule(self) {
                Ok(out) => return Ok(out),
                Err(()) => self.rewind(checkpoint),
            }
        }
        Err(())
    }

    /// `item`s separated by commas (whitespace allowed around them): at
    /// least `at_least`, and with `allow_trailing` a comma after the last.
    fn separated<T>(
        &mut self,
        at_least: usize,
        allow_trailing: bool,
        item: impl Fn(&mut Self) -> PResult<T>,
    ) -> PResult<Vec<T>> {
        let mut out = Vec::new();
        loop {
            let before_separator = self.save();
            if !out.is_empty() {
                let comma: PResult<()> = (|| {
                    self.ws();
                    self.char(',')?;
                    self.ws();
                    Ok(())
                })();
                if comma.is_err() {
                    self.rewind(before_separator);
                    return if out.len() < at_least {
                        Err(())
                    } else {
                        Ok(out)
                    };
                }
            }
            let before_item = self.save();
            match item(self) {
                Ok(value) => out.push(value),
                Err(()) if out.len() < at_least => {
                    self.rewind(before_separator);
                    return Err(());
                }
                Err(()) => {
                    self.rewind(if allow_trailing {
                        before_item
                    } else {
                        before_separator
                    });
                    return Ok(out);
                }
            }
        }
    }

    /// Read a keyword, in any case: an identifier that is `keyword`.
    fn kw(&mut self, keyword: &'static str) -> PResult<()> {
        let start = self.pos;
        if self.ident()?.eq_ignore_ascii_case(keyword) {
            Ok(())
        } else {
            self.refuse(start, format!("expected keyword '{keyword}'"));
            Err(())
        }
    }

    /// Enter a recursive rule, counting it against [`MAX_RECURSION`]. Past
    /// it, the place is kept in `too_deep` (the parse then reports the
    /// nesting error, whatever else failed) and every recursive rule fails
    /// at once, so the alternatives tried on the way out cost no more than
    /// one level each.
    const fn enter(&mut self) -> PResult<()> {
        if self.too_deep.is_some() {
            return Err(());
        }
        if self.depth >= MAX_RECURSION {
            self.too_deep = Some(self.pos);
            return Err(());
        }
        self.depth += 1;
        Ok(())
    }

    // ---------------------------------------------------------------
    // Statements
    // ---------------------------------------------------------------

    /// A whole query: leading whitespace, one statement, and an optional
    /// `;`. What may follow is the caller's to check.
    pub(super) fn query(&mut self) -> PResult<Query> {
        self.ws();
        let query = self.choice(&[
            &|p| p.create_table().map(Query::CreateTable),
            &|p| p.insert().map(Query::Insert),
            &|p| p.select().map(|s| Query::Select(Box::new(s))),
            &|p| p.journal().map(Query::Journal),
            &|p| p.balances().map(Query::Balances),
            &|p| p.print().map(Query::Print),
        ])?;
        self.ws();
        self.opt(|p| p.char(';'));
        Ok(query)
    }

    /// Only `statement`, read as [`Self::query`] reads it, to the end.
    pub(super) fn statement_to_end(&mut self, statement: Statement) -> PResult<()> {
        self.ws();
        match statement {
            Statement::Select => self.select().map(drop),
            Statement::CreateTable => self.create_table().map(drop),
            Statement::Insert => self.insert().map(drop),
            Statement::Journal => self.journal().map(drop),
            Statement::Balances => self.balances().map(drop),
            Statement::Print => self.print().map(drop),
        }?;
        self.ws();
        self.opt(|p| p.char(';'));
        self.ws();
        self.end()?;
        self.end()
    }

    /// A SELECT, which may hold a subquery.
    pub(super) fn select(&mut self) -> PResult<SelectQuery> {
        self.enter()?;
        let out = self.select_body();
        self.depth -= 1;
        out
    }

    fn select_body(&mut self) -> PResult<SelectQuery> {
        self.kw("SELECT")?;
        self.ws1()?;
        let distinct = self
            .opt(|p| {
                p.kw("DISTINCT")?;
                p.ws();
                Ok(())
            })
            .is_some();
        let targets = self.separated(1, false, Self::target)?;
        let from =
            self.opt(|p| p.choice(&[&Self::subquery_from, &Self::table_from, &Self::clause_from]));
        let where_clause = self.opt(Self::where_clause);
        let group_by = self.opt(|p| p.by_clause("GROUP"));
        let having = self.opt(|p| p.keyword_clause("HAVING"));
        // Clause order matches bean-query (#1034): ORDER BY before PIVOT BY.
        let order_by = self.opt(|p| {
            p.ws1()?;
            p.kw("ORDER")?;
            p.ws1()?;
            p.kw("BY")?;
            p.ws1()?;
            p.separated(1, false, Self::order_spec)
        });
        let pivot_by = self.opt(|p| p.by_clause("PIVOT"));
        let limit = self.opt(|p| {
            p.ws1()?;
            p.kw("LIMIT")?;
            p.ws1()?;
            p.integer()
        });
        Ok(SelectQuery {
            distinct,
            targets,
            from,
            where_clause,
            group_by,
            having,
            pivot_by,
            order_by,
            #[allow(clippy::cast_sign_loss)] // `integer` reads digits only
            limit: limit.map(|n| n as u64),
        })
    }

    /// `FROM (SELECT ...)`.
    fn subquery_from(&mut self) -> PResult<FromClause> {
        self.ws1()?;
        self.kw("FROM")?;
        self.ws1()?;
        self.char('(')?;
        self.ws();
        let query = self.select()?;
        self.ws();
        self.char(')')?;
        Ok(FromClause::from_subquery(query))
    }

    /// `FROM <table>`: a table name (`#prices`, `mytable`), which a clause
    /// keyword or the end of the query must follow.
    fn table_from(&mut self) -> PResult<FromClause> {
        self.ws1()?;
        self.kw("FROM")?;
        self.ws1()?;
        let start = self.pos;
        let name = self.table_identifier()?;
        // Table names cannot contain ':', which accounts have; system tables
        // starting with '#' are always valid.
        if !name.starts_with('#') && name.contains(':') {
            self.refuse(
                start,
                "table names cannot contain ':' - this looks like an account filter expression",
            );
            return Err(());
        }
        // The FROM modifiers are keywords, as in beanquery's grammar. Read
        // as a table, `FROM CLEAR` / `FROM CLOSE` failed with "table 'CLEAR'
        // does not exist" (#2406).
        if ["OPEN", "CLOSE", "CLEAR"]
            .iter()
            .any(|kw| name.eq_ignore_ascii_case(kw))
        {
            self.refuse(start, "a FROM modifier, not a table name");
            return Err(());
        }
        // Must be followed by a clause keyword or the end of the query: the
        // input's end, the `)` closing a subquery, or a `;` (#2435).
        self.lookahead(|p| {
            p.ws();
            p.choice(&[
                &|p| p.kw("WHERE"),
                &|p| p.kw("GROUP"),
                &|p| p.kw("ORDER"),
                &|p| p.kw("HAVING"),
                &|p| p.kw("LIMIT"),
                &|p| p.kw("PIVOT"),
                &|p| p.char(')'),
                &|p| p.char(';'),
                &Self::end,
            ])
        })?;
        Ok(FromClause::from_table(name))
    }

    /// `FROM` and its modifiers and filter.
    fn clause_from(&mut self) -> PResult<FromClause> {
        self.ws1()?;
        self.kw("FROM")?;
        self.ws1()?;
        self.modifiers_and_filter()
    }

    /// `WHERE <expr>`.
    fn where_clause(&mut self) -> PResult<Expr> {
        self.keyword_clause("WHERE")
    }

    /// `<keyword> <expr>`, after whitespace.
    fn keyword_clause(&mut self, keyword: &'static str) -> PResult<Expr> {
        self.ws1()?;
        self.kw(keyword)?;
        self.ws1()?;
        self.expr()
    }

    /// `<keyword> BY <expr>, ...`, after whitespace.
    fn by_clause(&mut self, keyword: &'static str) -> PResult<Vec<Expr>> {
        self.ws1()?;
        self.kw(keyword)?;
        self.ws1()?;
        self.kw("BY")?;
        self.ws1()?;
        self.separated(1, false, Self::expr)
    }

    /// One `ORDER BY` item: an expression and an optional direction.
    fn order_spec(&mut self) -> PResult<OrderSpec> {
        let expr = self.expr()?;
        let direction = self.opt(Self::direction).unwrap_or_default();
        Ok(OrderSpec { expr, direction })
    }

    /// ` ASC` or ` DESC`.
    fn direction(&mut self) -> PResult<SortDirection> {
        self.ws1()?;
        self.choice(&[&|p| p.kw("ASC").map(|()| SortDirection::Asc), &|p| {
            p.kw("DESC").map(|()| SortDirection::Desc)
        }])
    }

    /// One target: `*`, or an expression, with an optional `AS` alias.
    ///
    /// A `*` target is bean-query's whole target list (`SELECT *`); rledger
    /// also takes it beside other targets (`SELECT *, account`), an
    /// extension. It is read here, before an expression, because `*` is no
    /// operand (see [`Self::atom`]): a `*` that an operator, a sign, `.` or
    /// `[` follows (`* * 2`, `*.x`) is not a target but a `*` used as a
    /// value, and falls through to `expr` to be refused there by name
    /// (#2871).
    fn target(&mut self) -> PResult<Target> {
        let start = self.pos;
        let expr = self.choice(&[
            &|p| {
                p.char('*')?;
                p.not(Self::operator_follows)?;
                Ok(Expr::Wildcard)
            },
            &Self::expr,
        ])?;
        let end = self.pos;
        let alias = self.opt(|p| {
            p.ws1()?;
            p.kw("AS")?;
            p.alias_identifier()
        });
        let text = (!matches!(expr, Expr::Wildcard)).then(|| self.target_text(&expr, start, end));
        Ok(Target { expr, alias, text })
    }

    /// The text of `expr`, read from `start` to `end`, as bean-query names
    /// the target (see [`Target::text`]): from its first token to its last,
    /// without the parentheses around the whole of it, cut from the query as
    /// written so a comment inside it stays.
    ///
    /// The bounds are found in [`Input::src`], where a comment is blanks, so
    /// a comment before the first token or after the last is trimmed as
    /// whitespace is: bean-query's tokenizer skips both before a token, and
    /// its `get_target_name` strips the text. The two strings have the same
    /// offsets, so a bound found in one cuts the other.
    fn target_text(&self, expr: &Expr, start: usize, end: usize) -> String {
        let trim = |start: usize, end: usize| {
            let s = &self.src[start..end];
            let lead = s.len() - s.trim_start_matches(is_ws).len();
            let trail = s.len() - s.trim_end_matches(is_ws).len();
            (start + lead, (end - trail).max(start + lead))
        };
        let (mut start, mut end) = trim(start, end);
        let mut expr = expr;
        // A `Paren` is read as `(`, the inner expression and `)` (see
        // `atom`), so its text starts with its `(` and ends with its `)`.
        while let Expr::Paren(inner) = expr
            && end - start >= 2
            && self.src[start..end].starts_with('(')
            && self.src[start..end].ends_with(')')
        {
            (start, end) = trim(start + 1, end - 1);
            expr = inner;
        }
        self.original[start..end].to_string()
    }

    /// What may follow an operand in `expr`: the symbols in
    /// [`OPERATOR_STARTS`] and these keywords. A new operator in `expr`
    /// belongs here too, with its row in
    /// `test_star_before_every_operator_is_named`.
    fn operator_follows(&mut self) -> PResult<()> {
        self.choice(&[
            &|p| {
                p.ws();
                p.one_of(&OPERATOR_START_SET).map(drop)
            },
            &|p| {
                p.ws1()?;
                p.choice(&[
                    &|p| p.kw("AND"),
                    &|p| p.kw("OR"),
                    &|p| p.kw("IN"),
                    &|p| p.kw("IS"),
                    &|p| p.kw("NOT"),
                    &|p| p.kw("BETWEEN"),
                ])
            },
        ])
    }

    /// The FROM modifiers (`OPEN ON`, `CLOSE [ON]`, `CLEAR`) and the filter.
    ///
    /// beanquery's grammar (`bql.ebnf`, `from`) puts the filter FIRST:
    /// `FROM <expr> [OPEN ON d] [CLOSE [ON d]] [CLEAR]`, or the modifiers
    /// alone; rledger used to take only the modifiers and then the filter.
    /// Both orders parse (#2407): modifiers, the filter, modifiers again, in
    /// one sequence (a modifiers-first alternative would succeed on
    /// `year = 2024` and leave ` OPEN ON ...` unparsed; a filter-first one
    /// would read `OPEN` as a column). A modifier given on both sides of the
    /// filter is refused.
    ///
    /// Each modifier reads the whitespace BEFORE it and never after, so the
    /// space before a following clause is left for that clause's own.
    fn modifiers_and_filter(&mut self) -> PResult<FromClause> {
        let start = self.pos;
        let (open1, close1, clear1) = self.modifiers(false);
        let filter = self.opt(Self::filter_after_from);
        let (open2, close2, clear2) = self.modifiers(true);
        if (open1.is_some() && open2.is_some())
            || (close1.is_some() && close2.is_some())
            || (clear1 && clear2)
        {
            // Emitted, not a failure, so the error names what is wrong rather
            // than the token the FROM clause would otherwise fail at.
            let end = self.pos;
            self.emit(
                start,
                end,
                "a FROM modifier (OPEN ON, CLOSE, CLEAR) is given twice",
            );
        }
        let close = close1.or(close2);
        Ok(FromClause {
            open_on: open1.or(open2),
            close_on: close.flatten(),
            close: close.is_some(),
            clear: clear1 || clear2,
            filter,
            subquery: None,
            table_name: None,
        })
    }

    /// `[OPEN ON <date>] [CLOSE [[ON] <date>]] [CLEAR]`; `OPEN` after
    /// whitespace when `leading_ws`. `CLOSE` alone is `Some(None)`.
    // `Some(None)` is a bare CLOSE, as `FromClause` distinguishes it.
    #[allow(clippy::type_complexity, clippy::option_option)]
    fn modifiers(
        &mut self,
        leading_ws: bool,
    ) -> (Option<NaiveDate>, Option<Option<NaiveDate>>, bool) {
        let open = self.opt(|p| {
            if leading_ws {
                p.ws1()?;
            }
            p.kw("OPEN")?;
            p.ws1()?;
            p.kw("ON")?;
            p.ws1()?;
            p.date_literal()
        });
        // `CLOSE [ON] <date>` is one all-or-nothing unit: were the separator
        // outside it, a failed `ON` would leave the date unparsed and
        // `CLOSE 2024-03-01` would read as a bare CLOSE with a date filter.
        let close = self.opt(|p| {
            p.ws();
            p.kw("CLOSE")?;
            Ok(p.opt(|p| {
                p.ws1()?;
                p.opt(|p| {
                    p.kw("ON")?;
                    p.ws1()
                });
                p.date_literal()
            }))
        });
        let clear = self
            .opt(|p| {
                p.ws();
                p.kw("CLEAR")
            })
            .is_some();
        (open, close, clear)
    }

    /// The FROM filter: an expression after whitespace, which must not start
    /// with a following clause's keyword, so that the optional filter does
    /// not read the `ORDER` of `FROM CLOSE ON <date> ORDER BY ...` as a
    /// column.
    fn filter_after_from(&mut self) -> PResult<Expr> {
        self.ws();
        self.not(|p| {
            p.choice(&[
                &|p| p.kw("WHERE"),
                &|p| p.kw("GROUP"),
                &|p| p.kw("ORDER"),
                &|p| p.kw("HAVING"),
                &|p| p.kw("LIMIT"),
                &|p| p.kw("PIVOT"),
            ])
        })?;
        self.expr()
    }

    /// `JOURNAL ["pattern"] [AT <function>] [FROM ...]`.
    fn journal(&mut self) -> PResult<JournalQuery> {
        self.kw("JOURNAL")?;
        let account_pattern = self.opt(|p| {
            p.ws1()?;
            p.string_literal()
        });
        let at_function = self.opt(Self::at_function);
        let from = self.opt(Self::clause_from);
        Ok(JournalQuery {
            account_pattern: account_pattern.unwrap_or_default(),
            at_function,
            from,
        })
    }

    /// `BALANCES [AT <function>] [FROM ...] [WHERE ...]`.
    fn balances(&mut self) -> PResult<BalancesQuery> {
        self.kw("BALANCES")?;
        // Looked ahead for, so a clause that is not there leaves the
        // whitespace the next one needs.
        let at_function = self.opt(|p| {
            p.lookahead(|p| {
                p.ws1()?;
                p.kw("AT")
            })?;
            p.at_function()
        });
        let from = self.opt(|p| {
            p.lookahead(|p| {
                p.ws1()?;
                p.kw("FROM")
            })?;
            p.clause_from()
        });
        let where_clause = self.opt(Self::where_clause);
        Ok(BalancesQuery {
            at_function,
            from,
            where_clause,
        })
    }

    /// `PRINT [FROM ...]`.
    fn print(&mut self) -> PResult<PrintQuery> {
        self.kw("PRINT")?;
        let from = self.opt(Self::clause_from);
        Ok(PrintQuery { from })
    }

    /// ` AT <function>`; the function is kept as written (`AtMode` matches it
    /// case-insensitively).
    fn at_function(&mut self) -> PResult<String> {
        self.ws1()?;
        self.kw("AT")?;
        self.ws1()?;
        Ok(self.ident()?.to_string())
    }

    /// `CREATE TABLE name [(col [type], ...)] [AS SELECT ...]`.
    fn create_table(&mut self) -> PResult<CreateTableStmt> {
        self.kw("CREATE")?;
        self.ws1()?;
        self.kw("TABLE")?;
        self.ws1()?;
        let table_name = self.identifier()?;
        let columns = self.opt(|p| {
            p.ws();
            p.bracketed_list(|p| {
                let name = p.identifier()?;
                let type_hint = p.opt(|p| {
                    p.ws();
                    p.identifier()
                });
                Ok(ColumnDef { name, type_hint })
            })
        });
        let as_select = self.opt(|p| {
            p.ws1()?;
            p.kw("AS")?;
            p.ws1()?;
            p.select().map(Box::new)
        });
        Ok(CreateTableStmt {
            table_name,
            columns: columns.unwrap_or_default(),
            as_select,
        })
    }

    /// `INSERT INTO name [(col, ...)] VALUES (...), ...` or
    /// `INSERT INTO name [(col, ...)] SELECT ...`.
    fn insert(&mut self) -> PResult<InsertStmt> {
        self.kw("INSERT")?;
        self.ws1()?;
        self.kw("INTO")?;
        self.ws1()?;
        let table_name = self.identifier()?;
        let columns = self.opt(|p| {
            p.ws();
            p.bracketed_list(Self::identifier)
        });
        self.ws();
        let source = self.choice(&[
            &|p| {
                p.kw("VALUES")?;
                p.ws();
                p.separated(0, false, |p| p.bracketed_list(Self::expr))
                    .map(InsertSource::Values)
            },
            &|p| p.select().map(|s| InsertSource::Select(Box::new(s))),
        ])?;
        Ok(InsertStmt {
            table_name,
            columns,
            source,
        })
    }

    /// `( item, ... )`, possibly empty.
    fn bracketed_list<T>(&mut self, item: impl Fn(&mut Self) -> PResult<T>) -> PResult<Vec<T>> {
        self.char('(')?;
        self.ws();
        let items = self.separated(0, false, item)?;
        self.ws();
        self.char(')')?;
        Ok(items)
    }

    // ---------------------------------------------------------------
    // Expressions, loosest-binding first
    // ---------------------------------------------------------------

    /// An expression.
    pub(super) fn expr(&mut self) -> PResult<Expr> {
        self.enter()?;
        let out = self.or_expr();
        self.depth -= 1;
        out
    }

    /// `a OR b OR ...`, left-associative; the loosest operator.
    fn or_expr(&mut self) -> PResult<Expr> {
        let mut left = self.and_expr()?;
        while let Some(right) = self.opt(|p| {
            p.ws1()?;
            p.kw("OR")?;
            p.ws1()?;
            p.and_expr()
        }) {
            left = Expr::binary(left, BinaryOperator::Or, right);
        }
        Ok(left)
    }

    /// `a AND b AND ...`, left-associative.
    fn and_expr(&mut self) -> PResult<Expr> {
        let mut left = self.not_expr()?;
        while let Some(right) = self.opt(|p| {
            p.ws1()?;
            p.kw("AND")?;
            p.ws1()?;
            p.not_expr()
        }) {
            left = Expr::binary(left, BinaryOperator::And, right);
        }
        Ok(left)
    }

    /// `NOT NOT ... comparison`, read as a run (no recursion).
    fn not_expr(&mut self) -> PResult<Expr> {
        let mut nots = 0usize;
        while self
            .opt(|p| {
                p.kw("NOT")?;
                p.ws1()
            })
            .is_some()
        {
            nots += 1;
        }
        let operand = self.comparison()?;
        Ok((0..nots).fold(operand, |acc, _| Expr::unary(UnaryOperator::Not, acc)))
    }

    /// A comparison: `a = b` and the rest of [`Self::comparison_op`],
    /// `a BETWEEN b AND c`, `a [NOT] IN b`, at most one, then an optional
    /// `IS [NOT] NULL`. Not associative: `a = b = c` stops after `a = b`.
    fn comparison(&mut self) -> PResult<Expr> {
        let left = self.additive()?;
        let suffix = self.opt(|p| {
            p.choice(&[
                &|p| {
                    p.ws1()?;
                    p.kw("BETWEEN")?;
                    p.ws1()?;
                    let low = p.additive()?;
                    p.ws1()?;
                    p.kw("AND")?;
                    p.ws1()?;
                    let high = p.additive()?;
                    Ok(Suffix::Between(low, high))
                },
                &|p| {
                    p.ws1()?;
                    p.kw("NOT")?;
                    p.ws1()?;
                    p.kw("IN")?;
                    p.ws();
                    p.in_operand()
                        .map(|right| Suffix::Binary(BinaryOperator::NotIn, right))
                },
                &|p| {
                    p.ws1()?;
                    p.kw("IN")?;
                    p.ws();
                    p.in_operand()
                        .map(|right| Suffix::Binary(BinaryOperator::In, right))
                },
                &|p| {
                    p.ws();
                    let op = p.comparison_op()?;
                    p.ws();
                    let right = p.additive()?;
                    Ok(Suffix::Binary(op, right))
                },
            ])
        });
        let expr = match suffix {
            Some(Suffix::Between(low, high)) => Expr::between(left, low, high),
            Some(Suffix::Binary(op, right)) => Expr::binary(left, op, right),
            None => left,
        };
        let is_null = self.opt(|p| {
            p.ws1()?;
            p.kw("IS")?;
            p.ws1()?;
            p.choice(&[
                &|p| {
                    p.kw("NOT")?;
                    p.ws1()?;
                    p.kw("NULL")?;
                    Ok(UnaryOperator::IsNotNull)
                },
                &|p| p.kw("NULL").map(|()| UnaryOperator::IsNull),
            ])
        });
        Ok(match is_null {
            Some(op) => Expr::unary(op, expr),
            None => expr,
        })
    }

    /// `= != < <= > >= ~ !~` (`IN` and `NOT IN` are read by
    /// [`Self::comparison`]). Two-character operators first.
    fn comparison_op(&mut self) -> PResult<BinaryOperator> {
        self.choice(&[
            &|p| p.literal("!=").map(|()| BinaryOperator::Ne),
            &|p| p.literal("!~").map(|()| BinaryOperator::NotRegex),
            &|p| p.literal("<=").map(|()| BinaryOperator::Le),
            &|p| p.literal(">=").map(|()| BinaryOperator::Ge),
            &|p| p.char('=').map(|()| BinaryOperator::Eq),
            &|p| p.char('<').map(|()| BinaryOperator::Lt),
            &|p| p.char('>').map(|()| BinaryOperator::Gt),
            &|p| p.char('~').map(|()| BinaryOperator::Regex),
        ])
    }

    /// The right side of `IN`: a set literal when the bracket holds a `,`
    /// after its first element ([`bracket_holds_a_comma`]), else an
    /// additive expression.
    ///
    /// Deciding by the `,` means a bracket is parsed once, as a set or as
    /// `( expr )`, never both: trying the set first and falling back made a
    /// nest of `1 IN (1 IN (...))` take time doubling with its depth.
    fn in_operand(&mut self) -> PResult<Expr> {
        self.choice(&[&Self::set_literal, &|p| {
            if bracket_holds_a_comma(p.rest()) {
                p.fail_here("a bracket with a ',' after its first element is a set");
                return Err(());
            }
            p.additive()
        }])
    }

    /// A set literal for `IN`: `('EUR', 'USD')`, or one element and a
    /// trailing comma, `('EUR',)`. `IN (tags)` is a parenthesized column,
    /// not a set of one.
    fn set_literal(&mut self) -> PResult<Expr> {
        if !bracket_holds_a_comma(self.rest()) {
            self.fail_here("a set needs a ',' after its first element");
            return Err(());
        }
        self.char('(')?;
        self.ws();
        let first = self.expr()?;
        self.ws();
        self.char(',')?;
        self.ws();
        let rest = self.separated(0, true, Self::expr)?;
        self.ws();
        self.char(')')?;
        let mut elements = Vec::with_capacity(1 + rest.len());
        elements.push(first);
        elements.extend(rest);
        Ok(Expr::Set(elements))
    }

    /// `a + b - ...`, left-associative.
    fn additive(&mut self) -> PResult<Expr> {
        let mut left = self.multiplicative()?;
        while let Some((op, right)) = self.opt(|p| {
            p.ws();
            let op = p.choice(&[&|p| p.char('+').map(|()| BinaryOperator::Add), &|p| {
                p.char('-').map(|()| BinaryOperator::Sub)
            }])?;
            p.ws();
            Ok((op, p.multiplicative()?))
        }) {
            left = Expr::binary(left, op, right);
        }
        Ok(left)
    }

    /// `a * b / c % ...`, left-associative.
    ///
    /// Every operator here and in the rules above (and the postfix `.` and
    /// `[`) is copied by hand into [`OPERATOR_STARTS`] and
    /// [`Self::operator_follows`], so that a `*` before it gets the named
    /// error (#2880). A new operator goes there too.
    fn multiplicative(&mut self) -> PResult<Expr> {
        let mut left = self.unary()?;
        while let Some((op, right)) = self.opt(|p| {
            p.ws();
            let op = p.choice(&[
                &|p| p.char('*').map(|()| BinaryOperator::Mul),
                &|p| p.char('/').map(|()| BinaryOperator::Div),
                &|p| p.char('%').map(|()| BinaryOperator::Mod),
            ])?;
            p.ws();
            Ok((op, p.unary()?))
        }) {
            left = Expr::binary(left, op, right);
        }
        Ok(left)
    }

    /// Unary signs as beanquery's grammar has them (#2830): `-` stacks
    /// (`---6` is -6, `-- 6` is 6) and may be followed by a `+`, but a `+`
    /// (`uplus: '+' atom`) takes a bare atom only, so `-+6` is -6 while
    /// `++6`, `+-6`, `+(1)` and `+x.y` are syntax errors there and here, as
    /// is any sign before `*` ([`Self::atom`] refuses it).
    ///
    /// A run of `-` is read in a loop, at most [`MAX_NESTING_DEPTH`] of
    /// them, and `nesting_exceeds_limit` counts it toward the same depth as
    /// the brackets around it.
    fn unary(&mut self) -> PResult<Expr> {
        let mut negations = 0usize;
        while negations < MAX_NESTING_DEPTH
            && self
                .opt(|p| {
                    p.char('-')?;
                    p.ws();
                    Ok(())
                })
                .is_some()
        {
            negations += 1;
        }
        let operand = self.choice(&[&Self::plus_operand, &Self::primary])?;
        Ok((0..negations).fold(operand, |acc, _| Expr::unary(UnaryOperator::Neg, acc)))
    }

    /// `+` and a bare atom.
    fn plus_operand(&mut self) -> PResult<Expr> {
        self.char('+')?;
        self.ws();
        self.choice(&[
            // Not a bracket and not a sign: `-6` reads as a literal here,
            // but bean-query's atom has no sign, so `+-6` is refused there.
            // bean-query's atom does include a list constant, so it takes
            // `+(1, 2)`; rledger has no list constant outside `IN`, so every
            // `+(` is refused here, a known gap. The check comes first, so
            // that the error the `*` atom emits is kept (`SELECT +*`).
            &|p| {
                p.not(|p| p.one_of(&chars(['(', '-', '+'])))?;
                p.atom()
            },
            // A sign after the `+` (`++6`, `+-6`, `+-*`) is refused at that
            // sign by name, and the signs and operand after it are read on
            // so that the refusal is the error kept. Read as a run, not by
            // recursion, so it adds no nesting.
            &|p| {
                let start = p.pos;
                let mut signs = 0usize;
                while signs < MAX_NESTING_DEPTH {
                    let checkpoint = p.save();
                    let sign = p.one_of(&chars(['-', '+']));
                    if sign.is_err() {
                        p.rewind(checkpoint);
                        if signs == 0 {
                            return Err(());
                        }
                        break;
                    }
                    p.ws();
                    signs += 1;
                }
                let end = p.pos;
                p.emit(start, end, SIGN_AFTER_PLUS);
                p.primary()
            },
        ])
    }

    /// An atom and its postfix attribute (`.name`) and subscript
    /// (`['key']`) accesses, which bind tighter than any operator (upstream
    /// bql.ebnf: `primary = attribute | subscript | atom`), so
    /// `entry.meta['key']` and `a.b.c` chain (#1796). Whitespace is allowed
    /// on both sides of the dot, as upstream's tokens allow (#1800).
    fn primary(&mut self) -> PResult<Expr> {
        let mut operand = self.atom()?;
        while let Some(postfix) = self.opt(|p| {
            p.choice(&[
                &|p| {
                    p.ws();
                    p.char('.')?;
                    p.ws();
                    p.identifier().map(Postfix::Attribute)
                },
                &|p| {
                    p.ws();
                    p.char('[')?;
                    p.ws();
                    let key = p.string_literal()?;
                    p.ws();
                    p.char(']')?;
                    Ok(Postfix::Subscript(key))
                },
            ])
        }) {
            operand = match postfix {
                Postfix::Attribute(name) => Expr::Attribute {
                    operand: Box::new(operand),
                    name,
                },
                Postfix::Subscript(key) => Expr::Subscript {
                    operand: Box::new(operand),
                    key,
                },
            };
        }
        Ok(operand)
    }

    /// A parenthesized expression, a literal, a call or column, or a `*`
    /// (parsed only to be refused by name).
    fn atom(&mut self) -> PResult<Expr> {
        self.choice(&[
            &|p| {
                p.char('(')?;
                p.ws();
                let inner = p.expr()?;
                p.ws();
                p.char(')')?;
                Ok(Expr::Paren(Box::new(inner)))
            },
            // Literals come before the column/function branch: an identifier
            // would otherwise read `TRUE`/`FALSE`/`NULL` as a column name.
            &|p| {
                let literal = p.literal_value()?;
                note_literal_parsed();
                Ok(Expr::Literal(literal))
            },
            &Self::call_or_column,
            // `*` is no operand: bean-query 0.2.0's grammar takes it only as
            // the whole target list and as a call's only argument
            // (`count(*)`), and refuses `1 + *`, `(*)`, `*.x` and `-*`
            // (#2871). The places that take a `*` read it before reaching an
            // expression (`target`, `function_args`); one that gets here is
            // parsed only so that the error, emitted, names it.
            &Self::refused_star,
        ])
    }

    /// A `*` where a value belongs: read, with an error naming it.
    fn refused_star(&mut self) -> PResult<Expr> {
        let start = self.pos;
        self.char('*')?;
        let end = self.pos;
        self.emit(start, end, STAR_IS_NOT_A_VALUE);
        Ok(Expr::Wildcard)
    }

    /// A function call, window function, or column reference.
    ///
    /// The name as written: a function keeps it (its lookup is
    /// case-insensitive and its header echoes the source), a column is
    /// folded to lower case like every other unquoted identifier (#2577).
    fn call_or_column(&mut self) -> PResult<Expr> {
        let name = self.ident()?;
        let args = self.opt(|p| {
            p.ws();
            p.char('(')?;
            p.ws();
            let args = p.function_args()?;
            p.ws();
            p.char(')')?;
            Ok(args)
        });
        let over = self.opt(|p| {
            p.ws1()?;
            p.kw("OVER")?;
            p.ws();
            p.char('(')?;
            p.ws();
            let spec = p.window_spec();
            p.ws();
            p.char(')')?;
            Ok(spec)
        });
        Ok(match (args, over) {
            (Some(args), Some(over)) => Expr::Window(WindowFunction {
                name: name.to_string(),
                args,
                over,
            }),
            (Some(args), None) => Expr::Function(FunctionCall {
                name: name.to_string(),
                args,
            }),
            // An OVER clause after a bare name is read and dropped.
            (None, _) => Expr::Column(name.to_lowercase()),
        })
    }

    /// A call's arguments: a `*` alone (`count(*)`, as bean-query's grammar
    /// has it: `function: fname '(' asterisk ')'`), or expressions separated
    /// by commas, possibly none. Any other `*` is an operand and refused by
    /// [`Self::atom`] (`count(1 + *)`, `count(*, 1)`, #2871).
    fn function_args(&mut self) -> PResult<Vec<Expr>> {
        self.choice(&[
            &|p| {
                p.char('*')?;
                p.lookahead(|p| {
                    p.ws();
                    p.char(')')
                })?;
                Ok(vec![Expr::Wildcard])
            },
            // A `*` and then a value, not an operator, `,` or `)`
            // (`count(* 1)`): name the `)` the lone `*` needs, at the value
            // (#2880). The value is parsed and the error emitted so that the
            // call parses on and the error survives. Anything else after the
            // `*` is left to the expression branch, which refuses the `*`.
            &|p| {
                p.char('*')?;
                p.ws();
                p.lookahead(|p| {
                    p.any_such(|c| c != ')' && c != ',' && !OPERATOR_STARTS.contains(c))
                })?;
                let start = p.pos;
                p.expr()?;
                let end = p.pos;
                p.emit(start, end, STAR_STANDS_ALONE);
                Ok(vec![Expr::Wildcard])
            },
            &|p| p.separated(0, false, Self::expr),
        ])
    }

    /// A window specification: `[PARTITION BY a, ...] [ORDER BY b, ...]`.
    fn window_spec(&mut self) -> WindowSpec {
        let partition_by = self.opt(|p| {
            p.kw("PARTITION")?;
            p.ws1()?;
            p.kw("BY")?;
            p.ws1()?;
            let args = p.separated(1, false, Self::simple_arg)?;
            p.ws();
            Ok(args)
        });
        let order_by = self.opt(|p| {
            p.kw("ORDER")?;
            p.ws1()?;
            p.kw("BY")?;
            p.ws1()?;
            p.separated(1, false, |p| {
                let expr = p.simple_arg()?;
                let direction = p.opt(Self::direction).unwrap_or_default();
                Ok(OrderSpec { expr, direction })
            })
        });
        WindowSpec {
            partition_by,
            order_by,
        }
    }

    /// An argument of a window's `PARTITION BY` or `ORDER BY`: a column or a
    /// literal. A `*` is no value there either (#2880).
    fn simple_arg(&mut self) -> PResult<Expr> {
        self.choice(&[
            &Self::refused_star,
            &|p| p.identifier().map(Expr::Column),
            &|p| p.literal_value().map(Expr::Literal),
        ])
    }

    // ---------------------------------------------------------------
    // Literals and names
    // ---------------------------------------------------------------

    /// `TRUE`, `FALSE`, `NULL`, a date, a number or a string.
    fn literal_value(&mut self) -> PResult<Literal> {
        self.choice(&[
            &|p| p.kw("TRUE").map(|()| Literal::Boolean(true)),
            &|p| p.kw("FALSE").map(|()| Literal::Boolean(false)),
            &|p| p.kw("NULL").map(|()| Literal::Null),
            // Before the number, which would read the year.
            &|p| p.date_literal().map(Literal::Date),
            &Self::number_literal,
            &|p| p.quoted_string().map(Literal::String),
        ])
    }

    /// `YYYY-MM-DD`: four digits, two and two, whatever follows, as
    /// beanquery's `date` token (`[0-9]{4}-[0-9]{2}-[0-9]{2}`).
    ///
    /// Text of that shape is a date and nothing else: one that is not a
    /// date (`2024-02-30`, `0000-01-01`) is an error, as bean-query's
    /// `datetime.date` raises on it, not the subtraction `2024 - 2 - 30` it
    /// used to fall back to. Text of another shape (`2024-2-3`, `20240-01-01`)
    /// is no date, so it is read as numbers and `-`, as there.
    fn date_literal(&mut self) -> PResult<NaiveDate> {
        let start = self.pos;
        let year = self.digits_n(4)?;
        self.char('-')?;
        let month = self.digits_n(2)?;
        self.char('-')?;
        let day = self.digits_n(2)?;
        // Every part is ASCII digits of a fixed width, so each parses.
        let part = |digits: &str| digits.parse::<i64>().unwrap_or_default();
        match crate::executor::python_ymd(part(year), part(month), part(day)) {
            Ok(date) => Ok(date),
            Err(message) => {
                // Emitted, not refused: a refusal would let the number
                // alternative read the same text as a subtraction.
                let end = self.pos;
                self.emit(
                    start,
                    end,
                    format!("invalid date {year}-{month}-{day}: {message}"),
                );
                Ok(NaiveDate::MIN)
            }
        }
    }

    /// A number: `Literal::Integer` with no fractional part (and in `i64`
    /// range), `Literal::Number` otherwise (#938).
    ///
    /// A dot may start or end a decimal, as in beanquery (#2830): `.5` is
    /// 0.5 and `5.` is the decimal 5. A lone `.` is not a number.
    fn number_literal(&mut self) -> PResult<Literal> {
        let start = self.pos;
        let negative = self.opt(|p| p.char('-')).is_some();
        let (int_part, frac_part) = self.choice(&[
            // `5`, `5.5` or `5.` ...
            &|p| {
                let int_part = p.digits()?;
                let frac = p.opt(|p| {
                    p.char('.')?;
                    Ok(p.opt(Self::digits))
                });
                Ok((Some(int_part), frac))
            },
            // ... or `.5`.
            &|p| {
                p.char('.')?;
                let frac = p.digits()?;
                Ok((None, Some(Some(frac))))
            },
        ])?;
        let mut s = String::new();
        if negative {
            s.push('-');
        }
        s.push_str(int_part.unwrap_or("0"));
        let literal = match frac_part {
            None => s.parse::<i64>().map(Literal::Integer).or_else(|_| {
                // Whole-number value out of i64 range: a decimal.
                Decimal::from_str(&s).map(Literal::Number)
            }),
            Some(frac) => {
                // `5.` is the decimal 5, as `Decimal('5.')` is.
                if let Some(frac) = frac {
                    s.push('.');
                    s.push_str(frac);
                }
                Decimal::from_str(&s).map(Literal::Number)
            }
        };
        literal.map_err(|_| self.refuse(start, "invalid number"))
    }

    /// Digits, as an integer.
    fn integer(&mut self) -> PResult<i64> {
        let start = self.pos;
        let digits = self.digits()?;
        digits
            .parse()
            .map_err(|_| self.refuse(start, "invalid integer"))
    }

    /// A string literal, keeping the quote it was written with (headers echo
    /// it, #2176).
    ///
    /// Upstream beanquery's grammar is quote-stripping ONLY (#1797):
    ///
    /// ```text
    /// string = /\"[^\"]*\"|\'(?:[^\']|\'\')*\'/    (bql.ebnf)
    /// def string(value): return value[1:-1]        (parser semantics)
    /// ```
    ///
    /// A backslash is an ordinary byte: `'\)'` must reach `subst()` as the
    /// two characters `\)`. A doubled `''` lets a single-quoted string
    /// continue past a quote but is kept VERBATIM (upstream's
    /// `parser_test.py` pins `'rainy''day'` -> `rainy''day`). Double-quoted
    /// strings have no escapes at all and end at the first `"`.
    fn quoted_string(&mut self) -> PResult<QuotedString> {
        self.choice(&[
            &|p| {
                p.char('"')?;
                let start = p.pos;
                while p.none_of('"').is_ok() {}
                let value = p.src[start..p.pos].to_string();
                p.char('"')?;
                Ok(QuotedString::parsed(value, QuoteStyle::Double))
            },
            &|p| {
                p.char('\'')?;
                let start = p.pos;
                while p
                    .choice(&[&|p| p.literal("''"), &|p| p.none_of('\'').map(drop)])
                    .is_ok()
                {}
                let value = p.src[start..p.pos].to_string();
                p.char('\'')?;
                Ok(QuotedString::parsed(value, QuoteStyle::Single))
            },
        ])
    }

    /// A string literal's value.
    fn string_literal(&mut self) -> PResult<String> {
        self.quoted_string().map(|q| q.value().to_string())
    }

    /// An unquoted identifier (column, attribute, table or alias name),
    /// folded to lower case, as bean-query folds every unquoted identifier
    /// (#2577). A function name keeps its spelling: see
    /// [`Self::call_or_column`].
    fn identifier(&mut self) -> PResult<String> {
        self.ident().map(str::to_lowercase)
    }

    /// A double-quoted identifier, case kept: `"2023"`, `"Net Worth"`.
    ///
    /// bean-query's grammar: `quoted_identifier = /\"((?:[^\"]|\"\")+)\"/`,
    /// with `""` standing for one `"`. Not folded, and it may hold any
    /// character (#2577).
    fn quoted_identifier(&mut self) -> PResult<String> {
        fn part(p: &mut Input<'_>) -> PResult<char> {
            p.choice(&[&|p| p.literal("\"\"").map(|()| '"'), &|p| p.none_of('"')])
        }
        self.char('"')?;
        let mut name = String::new();
        name.push(part(self)?);
        while let Some(c) = self.opt(part) {
            name.push(c);
        }
        self.char('"')?;
        Ok(name)
    }

    /// The name after `AS`: a quoted identifier (whitespace optional before
    /// it, as in bean-query), or an unquoted one after whitespace.
    fn alias_identifier(&mut self) -> PResult<String> {
        self.choice(&[
            &|p| {
                p.ws();
                p.quoted_identifier()
            },
            &|p| {
                p.ws1()?;
                p.identifier()
            },
        ])
    }

    /// A table name: a system table, `#` and a name as written
    /// (`#prices`), or an identifier, folded to lower case (#2577).
    fn table_identifier(&mut self) -> PResult<String> {
        self.choice(&[
            &|p| {
                p.char('#')?;
                Ok(format!("#{}", p.ident()?))
            },
            &Self::identifier,
        ])
    }
}

/// What may follow the left side of a comparison.
enum Suffix {
    Between(Expr, Expr),
    Binary(BinaryOperator, Expr),
}

/// A postfix access.
enum Postfix {
    Attribute(String),
    Subscript(String),
}

/// Whether `source` opens with a `(` whose bracket holds a `,` at its own
/// level, before the `)` that closes it: the `,` a set literal needs after
/// its first element (see [`Input::set_literal`]).
///
/// A first element is an expression, whose brackets (`(`, and `[` of a
/// subscript) are balanced and whose commas are all inside them, so the
/// first `,` at the bracket's own level is the one after it. Strings are
/// skipped so a `,` or bracket in one does not count, lexed as
/// [`Input::quoted_string`] reads them (backslash is an ordinary byte, `''`
/// continues a single-quoted string). Reads only up to the closing `)`.
pub(super) fn bracket_holds_a_comma(source: &str) -> bool {
    let bytes = source.as_bytes();
    if bytes.first() != Some(&b'(') {
        return false;
    }
    let mut depth = 0usize;
    let mut i = 1;
    while let Some(&b) = bytes.get(i) {
        match b {
            quote @ (b'"' | b'\'') => {
                i += 1;
                loop {
                    match bytes.get(i) {
                        None => return false,
                        Some(&c) if c == quote => {
                            if quote == b'\'' && bytes.get(i + 1) == Some(&b'\'') {
                                i += 2;
                                continue;
                            }
                            break;
                        }
                        Some(_) => i += 1,
                    }
                }
            }
            b'(' | b'[' => depth += 1,
            b')' | b']' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            b',' if depth == 0 => return true,
            _ => {}
        }
        i += 1;
    }
    false
}
