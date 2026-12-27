//! `splitcomp(string, delim, index)` indexes the parts as a Python list does,
//! from the end for a negative index, against beanquery 0.2.0.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:US:BofA:Checking
2024-01-01 open Equity:Opening
2024-01-02 * "Opening"
  Assets:US:BofA:Checking   10 USD
  Equity:Opening           -10 USD
"#;

fn run(ledger: &str, bql: &str) -> Vec<Vec<Value>> {
    let parsed = rustledger_parser::parse(ledger);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(bql).unwrap_or_else(|e| panic!("{bql:?}: {e}")))
        .unwrap_or_else(|e| panic!("{bql:?}: {e}"))
        .rows
}

#[test]
fn a_negative_index_counts_from_the_end() {
    for (index, expected) in [
        ("0", Some("Assets")),
        ("1", Some("US")),
        ("3", Some("Checking")),
        ("-1", Some("Checking")),
        ("-2", Some("BofA")),
        ("-4", Some("Assets")),
        // Out of range either way is NULL, where Python raises IndexError.
        ("4", None),
        ("-5", None),
    ] {
        let expected = expected.map_or(Value::Null, |s| Value::String(s.to_string()));
        for from in ["", "FROM #postings"] {
            let bql = format!(
                "SELECT splitcomp(account, ':', {index}) {from} WHERE account ~ 'Checking'"
            );
            assert_eq!(run(LEDGER, &bql), vec![vec![expected.clone()]], "{bql}");
        }
    }
}
