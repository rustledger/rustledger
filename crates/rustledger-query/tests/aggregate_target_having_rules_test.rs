//! What a target and a HAVING clause may mix with an aggregate (#3573), the
//! `#accounts` wildcard and the ORDER BY index message (#3574), as in
//! bean-query's compiler.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger, except where a test says it pins a deliberate
//! difference.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

/// The issue's ledger, with the income legs written out.
const LEDGER: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Income:X

2024-01-02 * "x"
  Assets:A  5 USD
  Income:X -5 USD

2024-03-02 * "z"
  Assets:A  3 USD
  Income:X -3 USD
"#;

fn ledger(text: &str) -> Vec<Directive> {
    let parsed = rustledger_parser::parse(text);
    assert!(
        parsed.errors.is_empty(),
        "fixture parses: {:?}",
        parsed.errors
    );
    parsed.directives.iter().map(|d| (**d).clone()).collect()
}

fn cell(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        Value::Integer(n) => n.to_string(),
        Value::Number(n) => n.to_string(),
        Value::Null => String::new(),
        other => format!("{other:?}"),
    }
}

/// The header and rows of `query` on `text`, each row its cells joined by
/// `,`, or the error.
fn run_on(text: &str, query: &str) -> Result<Vec<String>, String> {
    let directives = ledger(text);
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(query).expect("query parses"))
        .map(|result| {
            std::iter::once(result.columns.join(","))
                .chain(
                    result
                        .rows
                        .iter()
                        .map(|row| row.iter().map(cell).collect::<Vec<_>>().join(",")),
                )
                .collect()
        })
        .map_err(|e| e.to_string())
}

fn run(query: &str) -> Result<Vec<String>, String> {
    run_on(LEDGER, query)
}

fn lines(rows: &[&str]) -> Result<Vec<String>, String> {
    Ok(rows.iter().map(|r| (*r).to_string()).collect())
}

fn aggregation(message: &str) -> Result<Vec<String>, String> {
    Err(format!("aggregation error: {message}"))
}

const GROUPED: &str = "WHERE account = 'Assets:A' GROUP BY account";

/// A target reading a column beside an aggregate is refused: rledger added
/// the group's first `number` (5) to the sum (8) and answered 13.
#[test]
fn test_target_mixing_a_column_with_an_aggregate_is_refused() {
    for target in [
        "number + sum(number)",
        // A function of a group is still a column beside the aggregate.
        "length(account) + count(*)",
        "sum(number) > number",
    ] {
        assert_eq!(
            run(&format!("SELECT account, {target} {GROUPED}")),
            aggregation("mixed aggregates and non-aggregates are not allowed"),
            "{target}"
        );
    }
    // Without GROUP BY too: the column is not a group of its own.
    assert_eq!(
        run("SELECT number + sum(number)"),
        aggregation("mixed aggregates and non-aggregates are not allowed")
    );
    // On a table and over a subquery alike.
    assert_eq!(
        run("SELECT account, number + count(*) FROM #postings GROUP BY account"),
        aggregation("mixed aggregates and non-aggregates are not allowed")
    );
    assert_eq!(
        run("SELECT account, number + count(*) FROM (SELECT account, number) GROUP BY account"),
        aggregation("mixed aggregates and non-aggregates are not allowed")
    );
}

/// A constant beside an aggregate, a function of aggregates, and a column
/// inside the aggregate are not mixed.
#[test]
fn test_target_with_only_aggregates_and_constants_runs() {
    assert_eq!(
        run(&format!(
            "SELECT account, sum(number) + 1, 1 + sum(number) * 2, sum(number + 1) {GROUPED}"
        )),
        lines(&[
            "account,sum(number) + 1,1 + sum(number) * 2,sum(number + 1)",
            "Assets:A,9,17,10",
        ])
    );
}

/// A HAVING with no aggregate is refused, whether rledger ran it (a group
/// column) or reported the column missing from SELECT.
#[test]
fn test_having_without_an_aggregate_is_refused() {
    for having in ["account = 'Assets:A'", "number > 4", "1 = 1"] {
        assert_eq!(
            run(&format!(
                "SELECT account, sum(number) {GROUPED} HAVING {having}"
            )),
            aggregation("the HAVING clause must be an aggregate expression"),
            "{having}"
        );
    }
    assert_eq!(
        run("SELECT account, count(*) FROM #postings GROUP BY account HAVING account = 'Assets:A'"),
        aggregation("the HAVING clause must be an aggregate expression")
    );
}

/// An aggregate HAVING runs, a column naming a SELECT column beside it
/// included.
#[test]
fn test_having_with_an_aggregate_runs() {
    assert_eq!(
        run(&format!(
            "SELECT account, sum(number) {GROUPED} HAVING count(*) > 1"
        )),
        lines(&["account,sum(number)", "Assets:A,8"])
    );
    assert_eq!(
        run(&format!(
            "SELECT account, sum(number) {GROUPED} HAVING count(*) > 2"
        )),
        lines(&["account,sum(number)"])
    );
}

/// The ledger of the HAVING difference: the last posting bean-query reads is
/// `Assets:B 100 USD`, which WHERE does not drop here but which no group
/// but `Assets:B`'s holds.
const LAST_ROW: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Income:X

2024-01-02 * "x"
  Assets:A  5 USD
  Income:X -5 USD

2024-01-03 * "y"
  Assets:B  1 USD
  Income:X -1 USD

2024-03-02 * "z"
  Income:X -103 USD
  Assets:A  3 USD
  Assets:B  100 USD
"#;

/// Pins a deliberate difference (compatibility.md Q-29): bean-query runs
/// `HAVING sum(number) > number`, reading `number` off the last posting its
/// scan read, the same one for every group, so the answer depends on which
/// posting the ledger lists last. Here `number` is 100 for both groups:
/// bean-query keeps both for `HAVING count(*) > 0 AND number = 100`, and
/// for `HAVING count(*) > 0 AND account = 'Assets:B'` it keeps both too,
/// `Assets:A` included. rledger refuses a column outside the aggregates
/// that is not a SELECT column.
#[test]
fn test_having_column_outside_aggregates_must_be_a_select_column() {
    let stray = |name: &str| {
        aggregation(&format!(
            "HAVING reads \"{name}\" outside an aggregate, and it is not a SELECT column: \
             it has no one value per group"
        ))
    };
    let grouped = "WHERE account ~ 'Assets' GROUP BY account";
    for having in [
        "sum(number) > number",
        "count(*) > 0 AND number = 100",
        "sum(number) > abs(number)",
    ] {
        assert_eq!(
            run_on(
                LAST_ROW,
                &format!("SELECT account, sum(number) {grouped} HAVING {having}")
            ),
            stray("number"),
            "{having}"
        );
    }
    // A group that is not a SELECT column has no SELECT value to read.
    assert_eq!(
        run_on(
            LAST_ROW,
            &format!("SELECT sum(number) {grouped} HAVING count(*) > 0 AND account = 'Assets:B'")
        ),
        stray("account")
    );
    // A SELECT column is its group's value: `Assets:B` alone, where
    // bean-query keeps both groups.
    assert_eq!(
        run_on(
            LAST_ROW,
            &format!(
                "SELECT account, sum(number) {grouped} HAVING count(*) > 0 AND account = 'Assets:B'"
            )
        ),
        lines(&["account,sum(number)", "Assets:B,101"])
    );
    assert_eq!(
        run_on(
            LAST_ROW,
            &format!(
                "SELECT account, sum(number) {grouped} \
                 HAVING count(*) > 0 AND length(account) = 8 AND account != 'Assets:A'"
            )
        ),
        lines(&["account,sum(number)", "Assets:B,101"])
    );
    // Under a function the column is read off a row, so it has to be the
    // group itself, not a SELECT column that merely shares its name.
    assert_eq!(
        run_on(
            LAST_ROW,
            &format!(
                "SELECT root(account, 1) AS account, sum(number) {grouped} \
                 HAVING count(*) > 0 AND length(account) = 8"
            )
        ),
        stray("account")
    );
}

/// An alias of an aggregate in HAVING is rledger's own (bean-query has no
/// such column) and stays: it makes the clause an aggregate one.
#[test]
fn test_having_alias_of_an_aggregate_still_runs() {
    assert_eq!(
        run(&format!(
            "SELECT account, count(*) AS cnt {GROUPED} HAVING cnt > 1"
        )),
        lines(&["account,cnt", "Assets:A,2"])
    );
    // A column neither the row source nor the SELECT list has is unknown,
    // as in bean-query.
    assert_eq!(
        run(&format!(
            "SELECT account, sum(number) {GROUPED} HAVING nosuch > 1"
        )),
        Err("column 'nosuch' not found".to_string())
    );
}

/// An alias that shadows a column of the row source is typed as the target
/// it names, as HAVING evaluates it (the alias first): `balance` is the
/// count, not the postings' inventory. bean-query reads the row source's
/// column there and refuses these (`greater(inventory, int)`), an rledger
/// extension (compatibility.md Q-30) that answered in v0.25.0 and was
/// refused by the up-front type check until it learned the aliases.
#[test]
fn test_having_alias_shadowing_a_column_is_typed_as_its_target() {
    for (target, having, header, row) in [
        ("count(*) AS balance", "balance > 1", "balance", "2"),
        ("sum(number) AS cost", "cost > 0", "cost", "8"),
        ("count(*) AS date", "date > 1", "date", "2"),
        ("last(narration) AS number", "number = 'z'", "number", "z"),
        ("count(*) AS position", "position >= 2", "position", "2"),
        // Any case, and under an operator or parentheses.
        (
            "count(*) AS balance",
            "(BALANCE + 1) * 2 > 5",
            "balance",
            "2",
        ),
        ("count(*) AS date", "date BETWEEN 1 AND 3", "date", "2"),
        ("count(*) AS date", "NOT date < 1", "date", "2"),
    ] {
        let expected = lines(&[&format!("account,{header}"), &format!("Assets:A,{row}")]);
        assert_eq!(
            run(&format!(
                "SELECT account, {target} {GROUPED} HAVING {having}"
            )),
            expected,
            "{target} HAVING {having}"
        );
        // A table's rows are grouped by another evaluator, which reads the
        // alias first too.
        assert_eq!(
            run(&format!(
                "SELECT account, {target} FROM #postings {GROUPED} HAVING {having}"
            )),
            expected,
            "FROM #postings: {target} HAVING {having}"
        );
    }
}

/// An alias that shadows nothing is typed as its target as well, so a
/// comparison no type of it can make is refused before any row is read,
/// as the same comparison on the aggregate itself is.
#[test]
fn test_having_alias_is_typed_before_any_row_is_read() {
    assert_eq!(
        run(&format!(
            "SELECT account, count(*) AS cnt {GROUPED} HAVING cnt >= 2"
        )),
        lines(&["account,cnt", "Assets:A,2"])
    );
    assert_eq!(
        run(&format!(
            "SELECT account, count(*) AS cnt {GROUPED} HAVING cnt > 'x'"
        )),
        run(&format!(
            "SELECT account, count(*) AS cnt {GROUPED} HAVING count(*) > 'x'"
        ))
    );
    assert_eq!(
        run(&format!(
            "SELECT account, count(*) AS cnt {GROUPED} HAVING cnt > 'x'"
        )),
        Err("operator \"greater(int, str)\" not supported".to_string())
    );
}

/// A HAVING clause that is ill-typed as evaluated is still refused: an
/// alias of the wrong type, a column no alias shadows, and a column under a
/// function call, which reads the row source, not the alias.
#[test]
fn test_having_ill_typed_is_still_refused() {
    for (target, having, refusal) in [
        ("sum(number) AS cost", "cost > 'x'", "greater(decimal, str)"),
        ("last(narration) AS date", "date > 1", "greater(str, int)"),
        ("count(*) AS cnt", "balance > 1", "greater(inventory, int)"),
        (
            "count(*) AS number",
            "abs(number) = 'x'",
            "equal(decimal, str)",
        ),
    ] {
        assert_eq!(
            run(&format!(
                "SELECT account, {target} {GROUPED} HAVING {having}"
            )),
            Err(format!("operator \"{refusal}\" not supported")),
            "{target} HAVING {having}"
        );
    }
}

/// `SELECT * FROM #accounts` is bean-query's three columns; `currencies`
/// and `booking`, rledger's own, are still there by name.
#[test]
fn test_accounts_wildcard_is_account_open_close() {
    let text = "2024-01-01 open Assets:A USD \"FIFO\"\n";
    let header = |query: &str| run_on(text, query).map(|rows| rows[0].clone());
    assert_eq!(
        header("SELECT * FROM #accounts"),
        Ok("account,open,close".to_string())
    );
    assert_eq!(
        run_on(text, "SELECT account, currencies, booking FROM #accounts"),
        lines(&[
            "account,currencies,booking",
            "Assets:A,List([\"USD\"]),FIFO"
        ])
    );
    // The coverage check names only the wildcard's columns.
    assert_eq!(
        run_on(text, "SELECT * FROM #accounts GROUP BY account"),
        Err(
            "all non-aggregates must be covered by GROUP-BY clause in aggregate query: \
             the following targets are missing: \"open\",\"close\""
                .to_string()
        )
    );
}

/// An ORDER BY index that is no SELECT column, `0` included, fails with
/// bean-query's message. A negative number is an expression, a constant, as
/// in bean-query.
#[test]
fn test_order_by_invalid_index_message() {
    for n in [5, 2, 0] {
        assert_eq!(
            run(&format!("SELECT account FROM #postings ORDER BY {n}")),
            Err(format!("invalid ORDER-BY column index {n}")),
        );
    }
    assert_eq!(
        run("SELECT account FROM #postings ORDER BY -1").map(|rows| rows.len()),
        Ok(5)
    );
}
