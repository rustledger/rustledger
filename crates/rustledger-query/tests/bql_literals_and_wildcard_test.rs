//! BQL literals, signs, syntax-error positions (#2830) and the postings
//! wildcard (#2829), each against beanquery 0.2.0 / beancount 3.2.3.

use rust_decimal::Decimal;
use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};
use std::str::FromStr;

const LEDGER: &str = "
2024-01-01 open Assets:Bank
2024-01-01 open Equity:Opening
2024-01-02 *
  Assets:Bank     10 USD
  Equity:Opening
2024-01-03 * \"Acme\" \"second\"
  Assets:Bank      5 USD
  Equity:Opening
";

fn directives() -> Vec<Directive> {
    rustledger_parser::parse(LEDGER)
        .directives
        .iter()
        .map(|d| (**d).clone())
        .collect()
}

fn run(bql: &str) -> (Vec<String>, Vec<Vec<Value>>) {
    let directives = directives();
    let mut executor = Executor::new(&directives);
    let result = executor
        .execute(&parse(bql).unwrap_or_else(|e| panic!("{bql:?}: {e}")))
        .unwrap_or_else(|e| panic!("{bql:?}: {e}"));
    (result.columns, result.rows)
}

/// The one value `SELECT <expr> LIMIT 1` gives, as a decimal string
/// normalized to drop trailing zeros (an integer and a decimal of the same
/// value read alike).
fn scalar(expr: &str) -> String {
    let (_, rows) = run(&format!("SELECT {expr} LIMIT 1"));
    match &rows[0][0] {
        Value::Integer(i) => i.to_string(),
        Value::Number(n) => n.normalize().to_string(),
        other => panic!("{expr}: expected a number, got {other:?}"),
    }
}

/// A character the lexer cannot start an expression with is reported where
/// it is, naming it. Before, every one of these read `syntax error at
/// position 0: unexpected token 'SELECT'`.
#[test]
fn test_parse_reports_a_bad_leading_character_where_it_is() {
    for (query, position, token) in [
        ("SELECT `payee` FROM postings", 7, '`'),
        ("SELECT [payee] FROM postings", 7, '['),
        ("SELECT @payee FROM postings", 7, '@'),
        ("SELECT $payee FROM postings", 7, '$'),
        ("SELECT ?payee FROM postings", 7, '?'),
        ("  SELECT `x`", 9, '`'),
        ("JOURNAL `x`", 8, '`'),
        ("BALANCES WHERE `x`", 15, '`'),
        ("PRINT FROM `x`", 11, '`'),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, position, "{query:?}: {err}");
        assert!(
            err.to_string().contains(&format!("found '{token}'")),
            "{query:?}: {err}"
        );
    }
    // A word that names no statement is still reported at the start.
    let err = parse("FETCH x").expect_err("FETCH");
    assert_eq!(err.position, 0);
    assert!(err.to_string().contains("FETCH"), "{err}");
}

/// A dot may start or end a decimal, as in beanquery: `.5` is 0.5, `5.` is 5.
#[test]
fn test_parse_reads_a_decimal_with_a_leading_or_trailing_dot() {
    assert_eq!(scalar(".5"), "0.5");
    assert_eq!(scalar("5."), "5");
    assert_eq!(scalar("-.5"), "-0.5");
    assert_eq!(scalar("1 + .25"), "1.25");
    assert_eq!(scalar("5. * 2"), "10");
    // A lone dot is not a number.
    assert!(parse("SELECT . LIMIT 1").is_err());
}

/// Unary minus stacks, as in beanquery: `---6` is -6, `-+6` is -6, `-- 6` is 6.
/// A `+` takes a bare atom only (`uplus: '+' atom`), as there.
#[test]
fn test_parse_stacks_unary_signs() {
    for (expr, value) in [
        ("--6", "6"),
        ("-- 6", "6"),
        ("---6", "-6"),
        ("-+6", "-6"),
        ("+6", "6"),
        ("+ 6", "6"),
        ("+abs(-2)", "2"),
        ("3--2", "5"),
        ("3 - -2", "5"),
        ("3+-2", "1"),
        ("-(1+2)", "-3"),
    ] {
        assert_eq!(scalar(expr), value, "{expr}");
    }
    // bean-query refuses each of these with a syntax error.
    for expr in ["++6", "+-6", "+-+6", "+(1)", "-+(1)", "+date.year"] {
        let query = format!("SELECT {expr} LIMIT 1");
        assert!(parse(&query).is_err(), "{query}");
    }
}

/// `*` is no atom of bean-query's, so no sign takes it: a `+` or a run of `-`
/// before it is a syntax error there in every position, and here. On this
/// branch before the fix `WHERE +*` parsed and gave no rows, and `SELECT --*`
/// parsed and failed on a row; main accepted `-*`. The error is at the `*`,
/// naming it (as any `*` used as a value is, #2871), not at the sign as an
/// expected token. `count(*)` and `SELECT *` are unaffected.
#[test]
fn test_parse_refuses_a_sign_before_the_wildcard() {
    for (query, position) in [
        ("SELECT +*", 8),
        ("SELECT + *", 9),
        ("SELECT count(+*)", 14),
        ("SELECT date WHERE +*", 19),
        ("SELECT -+*", 9),
        ("SELECT -*", 8),
        ("SELECT --*", 9),
        ("SELECT -- *", 10),
        ("SELECT - -*", 10),
        ("SELECT count(--*)", 15),
        ("SELECT date WHERE --*", 20),
        ("SELECT date FROM year = 1999 WHERE --*", 37),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, position, "{query}: {err}");
        assert!(
            err.to_string().contains(STAR_IS_NOT_A_VALUE),
            "{query}: {err}"
        );
    }
    let (_, rows) = run("SELECT count(*)");
    assert_eq!(rows[0][0], Value::Integer(4));
    let (columns, _) = run("SELECT * LIMIT 1");
    assert_eq!(columns.len(), 5);
}

/// The start of the error a `*` used as a value gives.
const STAR_IS_NOT_A_VALUE: &str = "'*' is not a value";

/// `*` is no operand in bean-query 0.2.0's grammar: it is the whole target
/// list (`SELECT *`) or a call's only argument (`count(*)`), and every other
/// `*` is a syntax error there (each row checked against it). rledger read
/// `*` as an ordinary operand, so `SELECT 1 + *` gave blank rows,
/// `count(1 + *)` gave 0 and `WHERE 1 + *` gave no rows and no error
/// (#2871). The error is at the `*`, naming it.
#[test]
fn test_parse_refuses_the_wildcard_as_an_operand() {
    for (query, position) in [
        ("SELECT 1 + *", 11),
        ("SELECT 2 * *", 11),
        ("SELECT * * 2", 7),
        ("SELECT * + 1 FROM year = 2024", 7),
        ("SELECT count(1 + *)", 17),
        ("SELECT count(*, 1)", 13),
        ("SELECT date WHERE 1 + *", 22),
        ("SELECT date WHERE * > 1", 18),
        ("SELECT date FROM year = 2024 WHERE 1 + *", 39),
        ("SELECT date GROUP BY *", 21),
        ("SELECT date ORDER BY *", 21),
        ("SELECT (*)", 8),
        ("SELECT *.x", 7),
        ("SELECT * . x", 7),
        ("SELECT *['k']", 7),
        ("SELECT -(*)", 9),
        ("SELECT -*.x", 8),
        // Another error after the refused `*` does not displace it with
        // "unexpected token '*'" (#2865 review).
        ("SELECT -*, `x`", 8),
        ("SELECT -* FROM", 8),
        ("SELECT 1 + *, `x`", 11),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, position, "{query}: {err}");
        assert!(
            err.to_string().contains(STAR_IS_NOT_A_VALUE),
            "{query}: {err}"
        );
    }
}

/// Every `*` bean-query takes still parses and runs: the target list, a
/// call's only argument (any function's, as its grammar has it; the call is
/// then checked like any other), and rledger's `*` beside other targets.
/// A `*` operator next to them is untouched.
#[test]
fn test_parse_keeps_the_wildcard_where_bean_query_takes_it() {
    for query in [
        "SELECT *",
        "SELECT * FROM year = 2024",
        "SELECT * WHERE account ~ 'Bank'",
        "SELECT * ORDER BY date",
        "SELECT * FROM (SELECT * )",
        "SELECT *, account",
        "SELECT account, *",
        "SELECT account,*,date",
        "SELECT count(*)",
        "SELECT count( * )",
        "SELECT sum(*)",
        "SELECT account, count(*) GROUP BY account",
        "SELECT account GROUP BY account HAVING count(*) > 1",
        "SELECT -1 * 2",
        "SELECT 2*3",
        "SELECT 2 * -3",
    ] {
        assert!(parse(query).is_ok(), "{query}: {:?}", parse(query).err());
    }
    let (columns, rows) = run("SELECT *, account LIMIT 1");
    assert_eq!(columns.len(), 6);
    assert_eq!(rows[0][5], Value::String("Assets:Bank".to_string()));
    let (_, rows) = run("SELECT count( * )");
    assert_eq!(rows[0][0], Value::Integer(4));
    assert_eq!(scalar("-1 * 2"), "-2");
    assert_eq!(scalar("2*3"), "6");
}

/// A `+` takes a bare value (bean-query's `uplus: '+' atom`), so a sign
/// after it is a syntax error there; here the error is at that sign and
/// says so, rather than "found '+' expected identifier, or '*'" (#2865
/// review).
#[test]
fn test_parse_names_a_sign_after_unary_plus() {
    for (query, position) in [
        ("SELECT ++6", 8),
        ("SELECT +-6", 8),
        ("SELECT +-+6", 8),
        ("SELECT + -6", 9),
        ("SELECT ++*", 8),
        ("SELECT +-*", 8),
        ("SELECT -+-6", 9),
        ("SELECT date WHERE ++1 = 1", 19),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, position, "{query}: {err}");
        assert!(
            err.to_string()
                .contains("a '+' sign takes a bare value, not another sign after it"),
            "{query}: {err}"
        );
    }
}

/// Known gap: bean-query's atom includes a list constant, so it takes
/// `+(1, 2)` (`[1, 2]`) and `'a' IN +('a', 'b')` (TRUE). rledger has no list
/// constant outside `IN`, and `SELECT (1, 2)` is refused as well, so every
/// `+(` is refused. This pins the gap so that closing it is a deliberate
/// change; the unsigned `IN` list still works.
#[test]
fn test_parse_refuses_unary_plus_before_a_list() {
    for query in [
        "SELECT +(1, 2) LIMIT 1",
        "SELECT 'a' IN +('a', 'b') LIMIT 1",
        "SELECT (1, 2) LIMIT 1",
    ] {
        assert!(parse(query).is_err(), "{query}");
    }
    let (_, rows) = run("SELECT 'a' IN ('a', 'b') LIMIT 1");
    assert_eq!(rows[0][0], Value::Boolean(true));
}

/// The nesting scan cannot tell a binary `-` from a unary one, so a bracket
/// right after a binary minus costs two nesting levels: `a - (b - (...`
/// reaches the 60-bracket bound at 31 brackets. `a + (b + (...` is bounded
/// first by the expression-depth budget, where each `+ (` costs 13 (one for
/// the operator, 12 for the bracket) of 720. This pins both costs exactly:
/// 55 `+ (` parse and 56 do not, 30 `- (` parse and 31 do not.
#[test]
fn test_parse_counts_a_bracket_after_a_binary_minus_twice() {
    let chain = |op: &str, n: usize| {
        format!(
            "SELECT 1{}1{} LIMIT 1",
            format!(" {op} (1").repeat(n),
            ")".repeat(n)
        )
    };
    assert!(parse(&chain("+", 55)).is_ok());
    assert!(parse(&chain("+", 56)).is_err());
    assert!(parse(&chain("-", 30)).is_ok());
    assert!(parse(&chain("-", 31)).is_err());
}

/// A run of signs counts toward the same nesting bound as the brackets around
/// it, so neither alone nor together can they nest an expression deep enough
/// to threaten the stack: past the bound it is a parse error, not a crash.
#[test]
fn test_parse_refuses_a_run_of_signs_past_the_nesting_bound() {
    let long = format!("SELECT {}6 LIMIT 1", "-".repeat(10_000));
    assert!(parse(&long).is_err());
    assert_eq!(scalar(&format!("{}6", "-".repeat(60))), "6");
    // Signs and brackets multiply: 20 brackets each behind 128 signs.
    let mixed = format!(
        "SELECT {}1{} LIMIT 1",
        format!("{}(", "-".repeat(128)).repeat(20),
        ")".repeat(20)
    );
    assert!(parse(&mixed).is_err());
    // Within the bound together, they still parse.
    assert_eq!(
        scalar(&format!("{}1{}", "-(".repeat(30), ")".repeat(30))),
        "1"
    );
}

/// A trailing `; text` stays an error, deliberately (#2403): beanquery's
/// end-of-input comment drops it without a word, so `SELECT 1;2` runs
/// `SELECT 1`. The position names the text after the `;`.
#[test]
fn test_parse_still_refuses_text_after_a_semicolon() {
    let err = parse("SELECT 2 LIMIT 1; garbage").expect_err("trailing text");
    assert_eq!(err.position, 18, "{err}");
    assert!(parse("SELECT 2 LIMIT 1;").is_ok());
}

/// `SELECT *` over the postings is bean-query's `PostingsTable.wildcard_columns`
/// in every form: the default FROM, `FROM #postings`, and a subquery over
/// either. Before, the default gave `account` too and `#postings` gave all 31
/// of its visible columns.
#[test]
fn test_select_star_is_the_postings_wildcard_in_every_form() {
    let five = ["date", "flag", "payee", "narration", "position"];
    for query in [
        "SELECT * LIMIT 1",
        "SELECT * FROM #postings LIMIT 1",
        "SELECT * FROM postings LIMIT 1",
        "SELECT * FROM (SELECT * FROM #postings) LIMIT 1",
        "SELECT * FROM (SELECT *) LIMIT 1",
    ] {
        let (columns, rows) = run(query);
        assert_eq!(columns, five, "{query}");
        assert_eq!(rows[0].len(), 5, "{query}");
        assert!(
            matches!(&rows[0][4], Value::Position(p) if p.units.number == Decimal::from_str("10").unwrap()),
            "{query}: {:?}",
            rows[0][4]
        );
    }
    // Every other column is still there by name.
    let (columns, rows) = run("SELECT account, balance, meta FROM #postings LIMIT 1");
    assert_eq!(columns, ["account", "balance", "meta"]);
    assert_eq!(rows[0][0], Value::String("Assets:Bank".into()));
    // A subquery that names its columns keeps them.
    let (columns, _) = run("SELECT * FROM (SELECT account, position FROM #postings) LIMIT 1");
    assert_eq!(columns, ["account", "position"]);
    // A table created from the wildcard holds the same five.
    let directives = directives();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse("CREATE TABLE t AS SELECT * FROM #postings").unwrap())
        .unwrap();
    let result = executor
        .execute(&parse("SELECT * FROM t").unwrap())
        .unwrap();
    assert_eq!(result.columns, five);
}

/// A bracket or quote left open is named at the end, where its closer is
/// missing, rather than as the offending character at its opener.
#[test]
fn test_parse_names_an_unclosed_bracket_or_quote_at_the_end() {
    for (query, message) in [
        ("SELECT (1", "expected ')' to close the '(' at position 7"),
        ("SELECT 'abc", "expected ''' to close the ''' at position 7"),
        (
            "SELECT \"abc",
            "expected '\"' to close the '\"' at position 7",
        ),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, query.len(), "{query:?}: {err}");
        assert!(err.to_string().contains(message), "{query:?}: {err}");
    }
}

/// The error `query` gives when it is run.
fn run_err(bql: &str) -> String {
    let directives = directives();
    let mut executor = Executor::new(&directives);
    let query = parse(bql).unwrap_or_else(|e| panic!("{bql:?}: {e}"));
    match executor.execute(&query) {
        Ok(result) => panic!("{bql:?} answered {:?}", result.rows),
        Err(e) => e.to_string(),
    }
}

/// bean-query 0.2.0 parses `*` as any call's only argument, then refuses it
/// when it compiles the query unless the call is `count`: `SELECT sum(*)` is
/// `no function matches "sum(*)" name and argument types`, in every clause
/// and in a subquery (each row checked against it). rledger answered one
/// blank row, or a WHERE that matched nothing (#2880). A window call takes
/// `*` only for `count` too.
#[test]
fn test_execute_refuses_a_wildcard_argument_but_count() {
    for (query, call) in [
        ("SELECT sum(*)", "sum(*)"),
        ("SELECT SUM(*)", "sum(*)"),
        ("SELECT first(*)", "first(*)"),
        ("SELECT units(*)", "units(*)"),
        ("SELECT nosuch(*)", "nosuch(*)"),
        ("SELECT account, sum(*) GROUP BY account", "sum(*)"),
        ("SELECT sum(*), account GROUP BY account", "sum(*)"),
        ("SELECT * WHERE sum(*) > 0", "sum(*)"),
        ("SELECT date FROM sum(*) = 1", "sum(*)"),
        ("SELECT date ORDER BY sum(*)", "sum(*)"),
        (
            "SELECT account GROUP BY account HAVING sum(*) > 0",
            "sum(*)",
        ),
        ("SELECT * FROM (SELECT sum(*))", "sum(*)"),
        ("SELECT count(*) WHERE length(*) > 0", "length(*)"),
        ("SELECT sum(*) OVER ()", "sum(*)"),
        // The shorthand statements' FROM and WHERE, which skipped the check
        // and answered nothing (#2880 review).
        ("JOURNAL \"Assets\" FROM sum(*) = 1", "sum(*)"),
        ("BALANCES WHERE sum(*) > 0", "sum(*)"),
        ("BALANCES FROM sum(*) = 1", "sum(*)"),
        ("PRINT FROM sum(*) = 1", "sum(*)"),
    ] {
        let err = run_err(query);
        assert_eq!(
            err,
            format!("no function matches \"{call}\" name and argument types"),
            "{query}"
        );
    }
    for query in [
        "SELECT count(*)",
        "SELECT COUNT(*)",
        "SELECT account, count(*) GROUP BY account",
    ] {
        run(query);
    }
    let (_, rows) = run("SELECT Count(*)");
    assert_eq!(rows, [[Value::Integer(4)]]);
}

/// `JOURNAL`, `BALANCES` and `PRINT` refuse an aggregate in their FROM filter
/// and WHERE clause, as bean-query 0.2.0's compiler does, with its messages;
/// they answered (`BALANCES WHERE count(*) > 0` gave no rows). bean-query
/// compiles FROM before WHERE, and in each the calls before the aggregates,
/// so the first error is FROM's (each row checked against it).
#[test]
fn test_execute_refuses_an_aggregate_in_a_shorthand_filter() {
    for (query, error) in [
        (
            "JOURNAL \"Assets\" FROM count(*) = 1",
            "aggregation error: aggregates are not allowed in FROM clause",
        ),
        (
            "JOURNAL FROM count(*) = 1",
            "aggregation error: aggregates are not allowed in FROM clause",
        ),
        (
            "BALANCES WHERE count(*) > 0",
            "aggregation error: aggregates are not allowed in WHERE clause",
        ),
        (
            "BALANCES FROM count(*) = 1",
            "aggregation error: aggregates are not allowed in FROM clause",
        ),
        (
            "PRINT FROM count(*) = 1",
            "aggregation error: aggregates are not allowed in FROM clause",
        ),
        (
            "BALANCES FROM count(*) = 1 WHERE sum(*) > 0",
            "aggregation error: aggregates are not allowed in FROM clause",
        ),
        (
            "BALANCES FROM sum(*) = 1 WHERE count(*) > 0",
            "no function matches \"sum(*)\" name and argument types",
        ),
    ] {
        assert_eq!(run_err(query), error, "{query}");
    }
    // Without an aggregate they still answer. (BALANCES needs booked
    // postings, which this unbooked fixture has not.)
    for query in [
        "JOURNAL \"Assets\" FROM year = 2024",
        "PRINT FROM year = 2024",
    ] {
        run(query);
    }
}

/// A window's PARTITION BY and ORDER BY take no `*` either: it is refused
/// at the `*`, by name, as anywhere a value belongs. bean-query has no window
/// functions; rledger took the `*` (#2880).
#[test]
fn test_parse_refuses_the_wildcard_in_a_window() {
    for (query, position) in [
        ("SELECT count(*) OVER (PARTITION BY *)", 35),
        ("SELECT count(*) OVER (PARTITION BY account, *)", 44),
        ("SELECT count(*) OVER (ORDER BY *)", 31),
        ("SELECT count(*) OVER (ORDER BY * DESC)", 31),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, position, "{query}: {err}");
        assert!(
            err.to_string().contains(STAR_IS_NOT_A_VALUE),
            "{query}: {err}"
        );
    }
}

/// A value right after a call's `*` (`count(* 1)`, a syntax error in
/// bean-query) is named at the value as the `)` the `*` needs. It read
/// "found '1' expected ..., ',', or ')'", as if a `,` could follow the `*`
/// (#2880). A `*` an operator or `,` follows is still refused by name.
#[test]
fn test_parse_names_the_close_a_call_star_needs() {
    for (query, position) in [
        ("SELECT count(* 1)", 15),
        ("SELECT count(*1)", 14),
        ("SELECT count(* account)", 15),
        ("SELECT count(* 'a')", 15),
        ("SELECT count(* (1))", 15),
        ("SELECT date WHERE length(* x) > 0", 27),
    ] {
        let err = parse(query).expect_err(query);
        assert_eq!(err.position, position, "{query}: {err}");
        assert!(
            err.to_string()
                .contains("expected ')' after the '*': it stands alone in a call such as count(*)"),
            "{query}: {err}"
        );
    }
    for query in ["SELECT count(*, 1)", "SELECT count(* + 1)"] {
        let err = parse(query).expect_err(query);
        assert!(
            err.to_string().contains(STAR_IS_NOT_A_VALUE),
            "{query}: {err}"
        );
    }
}

/// A target `*` that an operator follows is a `*` used as a value, refused
/// by name, for every binary operator. The parser reads that from a
/// hand-written copy of the operators (`operator_follows`); without an
/// operator there, `SELECT * <op> 1` read as the target list followed by an
/// unexpected token. The list of operators and the exhaustive match that
/// checks it are generated from one macro invocation, so a new
/// `BinaryOperator` does not compile until it is listed, and is then tested
/// (#2880).
#[test]
fn test_star_before_every_operator_is_named() {
    use rustledger_query::ast::BinaryOperator;
    /// `[(operator, right operand)]` for the listed variants, with a match
    /// over the same names that fails to compile when one is missing.
    macro_rules! every_operator {
        ($($variant:ident => $right:literal),* $(,)?) => {{
            #[allow(dead_code)]
            const fn listed(op: BinaryOperator) {
                match op {
                    $(BinaryOperator::$variant)|* => {}
                }
            }
            [$((BinaryOperator::$variant, $right)),*]
        }};
    }
    let all = every_operator![
        Eq => "1",
        Ne => "1",
        Lt => "1",
        Le => "1",
        Gt => "1",
        Ge => "1",
        Regex => "'a'",
        NotRegex => "'a'",
        In => "(1, 2)",
        NotIn => "(1, 2)",
        And => "1",
        Or => "1",
        Add => "1",
        Sub => "1",
        Mul => "1",
        Div => "1",
        Mod => "1",
    ];
    for (op, right) in all {
        for spacing in [" ", ""] {
            if spacing.is_empty() && op.to_string().starts_with(char::is_alphabetic) {
                continue;
            }
            let query = format!("SELECT *{spacing}{op}{spacing}{right}");
            let err = parse(&query).expect_err(&query);
            assert_eq!(err.position, 7, "{query}: {err}");
            assert!(
                err.to_string().contains(STAR_IS_NOT_A_VALUE),
                "{query}: {err}"
            );
        }
    }
    for query in [
        "SELECT * IS NULL",
        "SELECT * IS NOT NULL",
        "SELECT * BETWEEN 1 AND 2",
        "SELECT * NOT BETWEEN 1 AND 2",
    ] {
        let err = parse(query).expect_err(query);
        assert!(
            err.to_string().contains(STAR_IS_NOT_A_VALUE),
            "{query}: {err}"
        );
    }
}
