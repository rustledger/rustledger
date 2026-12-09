//! The `description` column joins payee and narration with `" | "` over the
//! non-empty parts only, as beancount does
//! (`' | '.join(filter(None, [payee, narration]))`).
//!
//! A payee with an empty narration was described as `"Market | "`, where
//! bean-query 0.2.0 gives `"Market"`. The expected values below are
//! bean-query's output on this ledger, for every table that has the column:
//! the default FROM, `#postings` and `#entries`.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-01-02 * "Market" ""
  Expenses:Food  1 USD
  Assets:Cash

2024-01-03 * "Only narration"
  Expenses:Food  2 USD
  Assets:Cash

2024-01-04 * ""
  Expenses:Food  3 USD
  Assets:Cash

2024-01-05 * "Payee" "Narration"
  Expenses:Food  4 USD
  Assets:Cash

2024-01-06 * "" "Narr with empty payee"
  Expenses:Food  5 USD
  Assets:Cash

2024-01-07 * "" ""
  Expenses:Food  6 USD
  Assets:Cash
"#;

/// bean-query's `description`, one per transaction in date order.
const EXPECTED: [&str; 6] = [
    "Market",
    "Only narration",
    "",
    "Payee | Narration",
    "Narr with empty payee",
    "",
];

fn directives() -> Vec<Directive> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    parsed.directives.iter().map(|d| (**d).clone()).collect()
}

fn descriptions(bql: &str) -> Vec<Value> {
    let directives = directives();
    let mut executor = Executor::new(&directives);
    let result = executor
        .execute(&parse(bql).expect("the query parses"))
        .expect("the query runs");
    result.rows.into_iter().map(|row| row[0].clone()).collect()
}

fn expected() -> Vec<Value> {
    EXPECTED
        .iter()
        .map(|s| Value::String((*s).to_string()))
        .collect()
}

#[test]
fn test_description_default_from_joins_non_empty_parts() {
    assert_eq!(
        descriptions("SELECT description WHERE account = 'Expenses:Food' ORDER BY date"),
        expected(),
    );
}

#[test]
fn test_description_postings_table_joins_non_empty_parts() {
    assert_eq!(
        descriptions(
            "SELECT description FROM #postings WHERE account = 'Expenses:Food' ORDER BY date"
        ),
        expected(),
    );
}

#[test]
fn test_description_entries_table_joins_non_empty_parts() {
    assert_eq!(
        descriptions("SELECT description FROM #entries WHERE type = 'transaction' ORDER BY date"),
        expected(),
    );
}
