//! `getprice(base, quote[, date])` reads a currency in any case, as
//! beanquery 0.2.0 does by upper-casing both arguments.

use rust_decimal_macros::dec;
use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 price HOOL 100 USD
2024-02-01 price HOOL 200 USD
2024-02-02 * "Coffee"
  Assets:Cash   1 USD
  Assets:Cash  -1 USD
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
fn a_currency_is_read_in_any_case() {
    for (call, expected) in [
        ("getprice('HOOL', 'USD')", dec!(200)),
        ("getprice('hool', 'usd')", dec!(200)),
        ("getprice('Hool', 'USD')", dec!(200)),
        ("getprice('HOOL', 'usd')", dec!(200)),
        ("getprice('hool', 'usd', 2024-01-15)", dec!(100)),
    ] {
        for from in ["", "FROM #postings"] {
            let bql = format!("SELECT DISTINCT {call} {from}");
            assert_eq!(
                run(LEDGER, &bql),
                vec![vec![Value::Number(expected)]],
                "{bql}"
            );
        }
    }
    // A currency with no price is still NULL.
    assert_eq!(
        run(LEDGER, "SELECT DISTINCT getprice('goog', 'usd')"),
        vec![vec![Value::Null]]
    );
}
