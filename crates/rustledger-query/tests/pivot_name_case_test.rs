//! `PIVOT BY` names a column by its exact header, as bean-query does (#3564).
//!
//! bean-query's `_compile_pivot_by` looks a name up in a dict of target names,
//! so the match is exact. An unquoted name reaches it folded to lower case by
//! the parser; a double-quoted one as written. rledger compared names
//! regardless of case, so `PIVOT BY "YEAR"` pivoted on `year` and
//! `PIVOT BY "acct"` on `AS "Acct"`, where bean-query 0.2.0 fails with
//! `PIVOT BY column Column(name='YEAR') is not in the targets list`.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on a ledger of the same shape.

use rust_decimal_macros::dec;
use rustledger_core::{Amount, Directive, NaiveDate, Open, Posting, Transaction};
use rustledger_query::{Executor, parse};

fn date(year: i32, month: u32, day: u32) -> NaiveDate {
    rustledger_core::naive_date(year, month, day).unwrap()
}

fn txn(d: NaiveDate, account: &str, n: rust_decimal::Decimal) -> Directive {
    Directive::Transaction(
        Transaction::new(d, "x")
            .with_synthesized_posting(Posting::new(account, Amount::new(n, "USD")))
            .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(-n, "USD"))),
    )
}

fn fixture() -> Vec<Directive> {
    vec![
        Directive::Open(Open::new(date(2020, 1, 1), "Assets:Cash")),
        Directive::Open(Open::new(date(2020, 1, 1), "Expenses:Food")),
        Directive::Open(Open::new(date(2020, 1, 1), "Expenses:Rent")),
        txn(date(2020, 3, 1), "Expenses:Food", dec!(10)),
        txn(date(2021, 3, 1), "Expenses:Rent", dec!(20)),
        txn(date(2021, 4, 1), "Expenses:Food", dec!(5)),
    ]
}

fn columns_of(query_str: &str) -> Result<Vec<String>, String> {
    let dirs = fixture();
    let query = parse(query_str).expect("query should parse");
    let mut executor = Executor::new(&dirs);
    executor
        .execute(&query)
        .map(|r| r.columns)
        .map_err(|e| e.to_string())
}

fn headers(key: &str) -> Vec<String> {
    vec![key.to_string(), "2020".to_string(), "2021".to_string()]
}

#[test]
fn test_pivot_by_exact_names_pivot() {
    for (query, key) in [
        (
            r#"SELECT account, year, sum(position) GROUP BY account, year PIVOT BY "account", "year""#,
            "account/year",
        ),
        // Unquoted names are folded to lower case first, so any case works.
        (
            "SELECT account, year, sum(position) GROUP BY account, year PIVOT BY account, YEAR",
            "account/year",
        ),
        (
            r#"SELECT account AS "Acct", year, sum(position) GROUP BY 1, 2 PIVOT BY "Acct", year"#,
            "Acct/year",
        ),
        (
            "SELECT account AS Acct, year, sum(position) GROUP BY 1, 2 PIVOT BY Acct, year",
            "acct/year",
        ),
        (
            r#"SELECT account, YEAR(date), sum(position) GROUP BY 1, 2 PIVOT BY account, "YEAR(date)""#,
            "account/YEAR(date)",
        ),
        (
            r#"SELECT account, year + 0, sum(position) GROUP BY 1, 2 PIVOT BY account, "year + 0""#,
            "account/year + 0",
        ),
        (
            "SELECT account, year, sum(position) GROUP BY account, year PIVOT BY 1, 2",
            "account/year",
        ),
    ] {
        assert_eq!(columns_of(query), Ok(headers(key)), "{query}");
    }
}

#[test]
fn test_pivot_by_name_in_other_case_returns_error() {
    for (query, name, header) in [
        (
            r#"SELECT account, year, sum(position) GROUP BY account, year PIVOT BY "account", "YEAR""#,
            "YEAR",
            "year",
        ),
        (
            r#"SELECT account, year, sum(position) GROUP BY account, year PIVOT BY "ACCOUNT", year"#,
            "ACCOUNT",
            "account",
        ),
        (
            r#"SELECT account AS "Acct", year, sum(position) GROUP BY 1, 2 PIVOT BY "acct", year"#,
            "acct",
            "Acct",
        ),
        // `Acct` unquoted is `acct`, which is not the header `Acct`.
        (
            r#"SELECT account AS "Acct", year, sum(position) GROUP BY 1, 2 PIVOT BY Acct, year"#,
            "acct",
            "Acct",
        ),
        (
            r#"SELECT account, YEAR(date), sum(position) GROUP BY 1, 2 PIVOT BY account, "year(date)""#,
            "year(date)",
            "YEAR(date)",
        ),
        (
            r#"SELECT account, year + 0, sum(position) GROUP BY 1, 2 PIVOT BY account, "YEAR + 0""#,
            "YEAR + 0",
            "year + 0",
        ),
    ] {
        let err = columns_of(query).expect_err(query);
        assert_eq!(
            err,
            format!(
                "evaluation error: PIVOT BY column '{name}' not found in SELECT \
                 (names are case-sensitive here: did you mean \"{header}\"?)"
            ),
            "{query}"
        );
    }
}

#[test]
fn test_pivot_by_unknown_name_returns_error_without_hint() {
    let err = columns_of(
        r#"SELECT account, year, sum(position) GROUP BY account, year PIVOT BY 1, "nope""#,
    )
    .expect_err("an unknown name is an error");
    assert_eq!(
        err,
        "evaluation error: PIVOT BY column 'nope' not found in SELECT"
    );
}

#[test]
fn test_pivot_by_name_case_applies_with_a_from_clause() {
    let err = columns_of(
        r#"SELECT account, year, sum(position) FROM #postings GROUP BY account, year PIVOT BY "account", "YEAR""#,
    )
    .expect_err("the table path resolves names as the default one does");
    assert!(err.contains("PIVOT BY column 'YEAR' not found"), "{err}");
}
