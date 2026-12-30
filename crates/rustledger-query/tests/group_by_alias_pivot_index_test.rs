//! `GROUP BY` names a SELECT alias exactly, a `PIVOT BY` index is 1-based,
//! and the second `PIVOT BY` column's GROUP BY membership is by target, as
//! in bean-query (#3568).
//!
//! bean-query's `_compile_group_by` and `_compile_pivot_by` look a name up in
//! a dict of target names, so the match is exact; the parser has folded an
//! unquoted name to lower case and kept a quoted alias as written. A GROUP BY
//! item that is not a target name is compiled as an expression and matched
//! against the targets' expressions.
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
            .with_synthesized_posting(Posting::new("Assets:Bank", Amount::new(-n, "USD"))),
    )
}

fn fixture() -> Vec<Directive> {
    vec![
        Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
        Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
        Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Rent")),
        txn(date(2024, 2, 1), "Expenses:Food", dec!(10)),
        txn(date(2025, 3, 1), "Expenses:Rent", dec!(20)),
    ]
}

/// The columns and the row count of `query_str`, or its error.
fn run(query_str: &str) -> Result<(Vec<String>, usize), String> {
    let dirs = fixture();
    let query = parse(query_str).expect("query should parse");
    let mut executor = Executor::new(&dirs);
    executor
        .execute(&query)
        .map(|r| (r.columns, r.rows.len()))
        .map_err(|e| e.to_string())
}

fn strings(names: &[&str]) -> Vec<String> {
    names.iter().map(ToString::to_string).collect()
}

const PIVOT: &str = "SELECT account, year, sum(position) GROUP BY account, year PIVOT BY";

#[test]
fn test_pivot_by_index_out_of_range_returns_bean_query_error() {
    for (items, index) in [("1, 5", "5"), ("5, 1", "5"), ("1, 0", "0"), ("0, 1", "0")] {
        let query = format!("{PIVOT} {items}");
        assert_eq!(
            run(&query),
            Err(format!("invalid PIVOT BY column index {index}")),
            "{query}"
        );
    }
}

#[test]
fn test_pivot_by_index_in_range_pivots() {
    // bean-query: rows keyed by year, one column per account.
    let query = "SELECT account, year, sum(position) GROUP BY account, year, 1 PIVOT BY 2, 1";
    assert_eq!(
        run(query),
        Ok((
            strings(&[
                "year/account",
                "Assets:Bank",
                "Expenses:Food",
                "Expenses:Rent"
            ]),
            2
        ))
    );
}

#[test]
fn test_group_by_alias_in_other_case_returns_error() {
    // `Acct` unquoted is `acct`, not the alias `Acct`: bean-query compiles it
    // as a column and fails with `column "acct" not found in table
    // "postings"`.
    for name in ["Acct", "acct", "ACCT"] {
        for from in ["", " FROM #postings"] {
            let query = format!(r#"SELECT account AS "Acct", sum(position){from} GROUP BY {name}"#);
            let err = run(&query).expect_err(&query);
            assert!(err.contains("'acct' not found"), "{query}: {err}");
        }
    }
}

#[test]
fn test_group_by_alias_exact_groups() {
    for (query, header) in [
        (
            r#"SELECT account AS "Acct", sum(position) GROUP BY 1"#,
            "Acct",
        ),
        (
            "SELECT account AS Acct, sum(position) GROUP BY Acct",
            "acct",
        ),
        (
            "SELECT account AS Acct, sum(position) GROUP BY acct",
            "acct",
        ),
        (
            "SELECT account AS Acct, sum(position) GROUP BY ACCT",
            "acct",
        ),
        (
            "SELECT account AS Acct, sum(position) FROM #postings GROUP BY ACCT",
            "acct",
        ),
    ] {
        assert_eq!(
            run(query),
            Ok((strings(&[header, "sum(position)"]), 3)),
            "{query}"
        );
    }
}

#[test]
fn test_pivot_by_second_column_grouped_by_its_expression_pivots() {
    for (query, key) in [
        (
            "SELECT account, year AS Y, sum(position) GROUP BY account, year PIVOT BY account, y",
            "account/y",
        ),
        (
            r#"SELECT account, year AS "Y", sum(position) GROUP BY account, year PIVOT BY account, "Y""#,
            "account/Y",
        ),
        (
            "SELECT account, YEAR(date) AS y, sum(position) GROUP BY account, year(date) PIVOT BY account, y",
            "account/y",
        ),
        (
            "SELECT account, year AS y, sum(position) GROUP BY account, 2 PIVOT BY account, y",
            "account/y",
        ),
        (
            "SELECT account, year, sum(position) GROUP BY account, (year) PIVOT BY account, year",
            "account/year",
        ),
    ] {
        assert_eq!(
            run(query),
            Ok((strings(&[key, "2024", "2025"]), 3)),
            "{query}"
        );
    }
}

#[test]
fn test_pivot_by_second_column_not_grouped_returns_error() {
    // bean-query refuses both with its GROUP BY coverage check, which comes
    // before the PIVOT BY one (#3570): the second PIVOT BY column is a
    // non-aggregate target no GROUP BY item names.
    for (query, missing) in [
        (
            "SELECT account, year, year AS y, sum(position) GROUP BY account, y PIVOT BY account, year",
            "year",
        ),
        (
            r#"SELECT account, year AS "Y", sum(position) GROUP BY account, "Y" PIVOT BY account, "Y""#,
            "Y",
        ),
    ] {
        assert_eq!(
            run(query),
            Err(format!(
                "all non-aggregates must be covered by GROUP-BY clause in aggregate query: \
                 the following targets are missing: \"{missing}\""
            )),
            "{query}"
        );
    }
    // A second PIVOT BY column that is an aggregate is no group either.
    assert_eq!(
        run("SELECT account, year, sum(number) AS n GROUP BY account, year PIVOT BY account, n"),
        Err("the second PIVOT BY column must be a GROUP BY column".to_string()),
    );
}
