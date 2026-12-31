//! `open.currencies` is the list of currencies the `open` directive declares,
//! in its order, as in bean-query (#3609).
//!
//! beancount's `Open.currencies` is a `list[str]`, so bean-query types the
//! attribute `list` and its value is a Python list: `['USD', 'EUR', 'CAD']`
//! in a cell, through `str()` and `repr()`, and `ORDER BY` compares two
//! lists element by element. rledger held it as a sorted set, `CAD EUR USD`.
//! `#accounts`' own `currencies` column is the same list.
//!
//! Expected values are bean-query's (beanquery 0.2.0 on beancount 3.2.3) on
//! the same ledger, but for `#accounts`' order (rledger's is by account name,
//! bean-query's the ledger's) and `currencies`, a column only rledger has.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = "\
2024-01-01 open Assets:Cash USD,EUR,CAD
2024-01-01 open Assets:Bank EUR,USD
2024-01-01 open Assets:Dup USD,USD
2024-01-01 open Assets:Euro USD,EUR
2024-01-01 open Assets:Also USD,EUR
2024-01-01 open Income:Job
";

fn run(bql: &str) -> Result<Vec<Vec<Value>>, String> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    Executor::new(&directives)
        .execute(&parse(bql).map_err(|e| e.to_string())?)
        .map(|result| result.rows)
        .map_err(|e| e.to_string())
}

fn rows(bql: &str) -> Vec<Vec<Value>> {
    run(bql).unwrap_or_else(|e| panic!("{bql}: {e}"))
}

fn s(text: &str) -> Value {
    Value::String(text.to_string())
}

fn list(items: &[&str]) -> Value {
    Value::List(items.iter().map(ToString::to_string).collect())
}

/// The value is the declared list, a repeated currency kept, NULL for an
/// `open` naming none; the `currencies` column is the same list, `[]` there.
#[test]
fn test_open_currencies_is_the_declared_list() {
    assert_eq!(
        rows("SELECT account, open.currencies, currencies FROM #accounts"),
        vec![
            vec![
                s("Assets:Also"),
                list(&["USD", "EUR"]),
                list(&["USD", "EUR"])
            ],
            vec![
                s("Assets:Bank"),
                list(&["EUR", "USD"]),
                list(&["EUR", "USD"])
            ],
            vec![
                s("Assets:Cash"),
                list(&["USD", "EUR", "CAD"]),
                list(&["USD", "EUR", "CAD"]),
            ],
            vec![
                s("Assets:Dup"),
                list(&["USD", "USD"]),
                list(&["USD", "USD"])
            ],
            vec![
                s("Assets:Euro"),
                list(&["USD", "EUR"]),
                list(&["USD", "EUR"])
            ],
            vec![s("Income:Job"), Value::Null, list(&[])],
        ]
    );
}

/// `str()` and `repr()` are the Python list, through a subquery's alias too;
/// `length` counts it, `IN` searches it.
#[test]
fn test_open_currencies_str_repr_length_and_in_match_bean_query() {
    assert_eq!(
        rows(
            "SELECT str(open.currencies), repr(open.currencies), length(open.currencies), \
             'EUR' IN open.currencies FROM #accounts WHERE account = 'Assets:Cash'"
        ),
        vec![vec![
            s("['USD', 'EUR', 'CAD']"),
            s("['USD', 'EUR', 'CAD']"),
            Value::Integer(3),
            Value::Boolean(true),
        ]]
    );
    assert_eq!(
        rows(
            "SELECT repr(c) FROM (SELECT open.currencies AS c FROM #accounts \
             WHERE account = 'Assets:Bank')"
        ),
        vec![vec![s("['EUR', 'USD']")]]
    );
    assert_eq!(
        rows("SELECT repr(currencies) FROM #accounts WHERE account = 'Income:Job'"),
        vec![vec![s("[]")]]
    );
}

/// `ORDER BY` compares two lists element by element, NULL first; `DISTINCT`
/// keeps two lists of the same members in another order apart.
#[test]
fn test_open_currencies_order_and_distinct_match_bean_query() {
    assert_eq!(
        rows("SELECT open.currencies FROM #accounts ORDER BY open.currencies"),
        vec![
            vec![Value::Null],
            vec![list(&["EUR", "USD"])],
            vec![list(&["USD", "EUR"])],
            vec![list(&["USD", "EUR"])],
            vec![list(&["USD", "EUR", "CAD"])],
            vec![list(&["USD", "USD"])],
        ]
    );
    assert_eq!(
        rows("SELECT DISTINCT open.currencies FROM #accounts WHERE account ~ 'Also|Euro|Bank'"),
        vec![vec![list(&["USD", "EUR"])], vec![list(&["EUR", "USD"])]]
    );
}

/// What bean-query refuses of a `list` it refuses here, in its words;
/// `joinstr` of one is rledger's extension (compatibility.md Q-40), joining
/// its members in declared order.
#[test]
fn test_open_currencies_list_typing_matches_bean_query() {
    assert_eq!(
        run("SELECT findfirst('E.*', open.currencies) FROM #accounts"),
        Err("no function matches \"findfirst(str, list)\" name and argument types".to_string())
    );
    assert_eq!(
        run("SELECT open.currencies = open.currencies FROM #accounts"),
        Err("operator \"equal(list, list)\" not supported".to_string())
    );
    assert_eq!(
        rows("SELECT joinstr(open.currencies) FROM #accounts WHERE account = 'Assets:Cash'"),
        vec![vec![s("USD,EUR,CAD")]]
    );
}
