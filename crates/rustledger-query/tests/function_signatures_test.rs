//! Which argument types each BQL function takes (#3606).
//!
//! A call whose argument types match none of a function's signatures
//! (`FUNCTIONS` in `executor/signatures.rs`) is refused before any row is
//! read, in bean-query 0.2.0's words: `no function matches "number(int)"
//! name and argument types`. Every refusal below is bean-query's output for
//! the same query on the same ledger (`bean-query -f csv`). The argument
//! types rledger takes beyond bean-query's are pinned too, with what
//! bean-query does with them; each is a row of `compatibility.md` (Q-38 to
//! Q-43).

use rustledger_booking::BookingEngine;
use rustledger_core::{BookingMethod, Directive};
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = "\
2024-01-01 commodity HOOL
  name: \"Hooli\"
2024-01-01 open Assets:Cash USD
2024-01-01 open Assets:Stock HOOL
2024-01-01 open Income:Job USD
2024-01-01 price HOOL 6 USD
2024-01-02 * \"Employer\" \"Salary\" #t1
  nn: 12
  note: \"abc\"
  Assets:Cash  10 USD
  Income:Job
2024-01-03 * \"Broker\" \"Buy\"
  Assets:Stock  2 HOOL {5 USD}
  Assets:Cash  -10 USD
";

fn ledger() -> Vec<Directive> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let mut directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    let mut engine = BookingEngine::with_method(BookingMethod::Strict);
    engine.register_account_methods(directives.iter());
    for directive in &mut directives {
        if let Directive::Transaction(txn) = directive {
            engine
                .book_interpolate_apply(txn)
                .expect("the fixture books");
        }
    }
    directives
}

/// The rows of `query`, each cell as `str()` would print it (it must run).
fn rows(query: &str) -> Vec<Vec<String>> {
    let directives = ledger();
    let parsed = parse(query).unwrap_or_else(|e| panic!("{query}: {e}"));
    let result = Executor::new(&directives)
        .execute(&parsed)
        .unwrap_or_else(|e| panic!("{query}: {e}"));
    result
        .rows
        .iter()
        .map(|row| row.iter().map(cell).collect())
        .collect()
}

fn cell(value: &Value) -> String {
    match value {
        Value::Null => "NULL".to_string(),
        Value::String(s) => s.clone(),
        Value::Number(n) => n.to_string(),
        Value::Integer(i) => format!("int {i}"),
        Value::Date(d) => d.to_string(),
        Value::Amount(a) => a.to_string(),
        Value::Position(p) => p.to_string(),
        Value::Inventory(inv) => inv.to_string(),
        other => format!("{other:?}"),
    }
}

/// The error `query` fails with (it must fail).
fn error_of(query: &str) -> String {
    let directives = ledger();
    let parsed = parse(query).unwrap_or_else(|e| panic!("{query}: {e}"));
    match Executor::new(&directives).execute(&parsed) {
        Ok(result) => panic!("{query} answered {:?}", result.rows),
        Err(error) => error.to_string(),
    }
}

/// Each query is refused as bean-query refuses it, naming the call, and so
/// is the same query selecting no row (`WHERE FALSE`): the refusal comes
/// before any row is read.
fn assert_refused(cases: &[(&str, &str)]) {
    for (query, call) in cases {
        let expected = format!("no function matches \"{call}\" name and argument types");
        assert_eq!(error_of(query), expected, "{query}");
        let unread = if query.contains(" WHERE ") {
            query.replacen(" WHERE ", " WHERE FALSE AND ", 1)
        } else {
            format!("{query} WHERE FALSE")
        };
        assert_eq!(error_of(&unread), expected, "{unread}");
    }
}

/// Decision 1: `number()` of a bare number, `value()` of an amount and
/// `only()` of an amount or a position are refused. They were the number
/// itself, the amount itself (or, with a currency, its conversion), and the
/// units in that currency.
#[test]
fn test_accessors_of_the_wrong_type_are_refused() {
    assert_refused(&[
        ("SELECT number(1)", "number(int)"),
        ("SELECT number(1.5)", "number(decimal)"),
        ("SELECT value(units(position))", "value(amount)"),
        (
            "SELECT value(units(position), 2024-01-05)",
            "value(amount, date)",
        ),
        ("SELECT value(units(position), 'USD')", "value(amount, str)"),
        ("SELECT only('HOOL', units(position))", "only(str, amount)"),
        ("SELECT only('HOOL', position)", "only(str, position)"),
    ]);
}

/// Decision 1: `currency()` and `number()` of a position or an inventory are
/// rledger extensions (Q-38). bean-query refuses each:
/// `no function matches "currency(position)" name and argument types`, and
/// likewise `currency(inventory)`, `number(position)`, `number(inventory)`.
#[test]
fn test_currency_and_number_of_a_position_or_inventory_are_extensions() {
    let stock = " WHERE account = 'Assets:Stock'";
    for (query, expected) in [
        ("SELECT currency(position)", "HOOL"),
        ("SELECT currency(sum(position))", "HOOL"),
        ("SELECT number(position)", "2"),
        ("SELECT number(sum(position))", "2"),
    ] {
        assert_eq!(rows(&format!("{query}{stock}")), [[expected]], "{query}");
    }
}

/// Decision 2: an inventory is a `dict`, as beancount's `Inventory` is, so
/// `getitem(inventory, str[, default])` matches bean-query's `getitem(dict,
/// str)`. rledger reads the inventory by currency (`10 USD`), where
/// bean-query's keys are `(currency, cost)` pairs and it gives NULL (an
/// empty CSV cell): Q-39. A balance back at zero holds no USD and is NULL
/// (#2821). Both give the default for a currency not held.
/// `get` is rledger's other name for `getitem`; bean-query has no `get`.
#[test]
fn test_getitem_and_get_of_an_inventory_by_currency() {
    let cash = " WHERE account = 'Assets:Cash'";
    for function in ["getitem", "get"] {
        assert_eq!(
            rows(&format!("SELECT {function}(balance, 'USD'){cash}")),
            [["10 USD"], ["NULL"]],
            "{function}"
        );
        assert_eq!(
            rows(&format!("SELECT {function}(balance, 'EUR', 0){cash}")),
            [["int 0"], ["int 0"]],
            "{function}"
        );
    }
    // A key that is no string is refused, as bean-query refuses it.
    assert_refused(&[("SELECT getitem(balance, 1)", "getitem(inventory, int)")]);
}

/// Decision 3: a `commodity_meta` / `currency_meta` key that is no string is
/// refused, whether or not the currency has metadata. It was NULL for a
/// currency with none, and a type error for one with some.
#[test]
fn test_commodity_meta_key_must_be_a_string() {
    assert_refused(&[
        (
            "SELECT commodity_meta('XYZ', 1)",
            "commodity_meta(str, int)",
        ),
        (
            "SELECT currency_meta('XYZ', date)",
            "currency_meta(str, date)",
        ),
        (
            "SELECT commodity_meta('HOOL', 1)",
            "commodity_meta(str, int)",
        ),
    ]);
    assert_eq!(
        rows("SELECT commodity_meta('HOOL', 'name') LIMIT 1"),
        [["Hooli"]]
    );
}

/// Decision 4: a `getprice` date that is no date is refused. It was dropped,
/// so `'2023-01-01'` read the latest price (2024's `6`). A NULL date is
/// still the latest price, deliberately (bql.md).
#[test]
fn test_getprice_date_must_be_a_date() {
    assert_refused(&[
        (
            "SELECT getprice('HOOL', 'USD', 1)",
            "getprice(str, str, int)",
        ),
        (
            "SELECT getprice('HOOL', 'USD', '2023-01-01')",
            "getprice(str, str, str)",
        ),
        (
            "SELECT getprice('HOOL', 'USD', 1.5)",
            "getprice(str, str, decimal)",
        ),
    ]);
    assert_eq!(
        rows("SELECT getprice('HOOL', 'USD', NULL) LIMIT 1"),
        [["6"]]
    );
    assert_eq!(
        rows("SELECT getprice('HOOL', 'USD', 2023-12-31) LIMIT 1"),
        [["NULL"]]
    );
}

/// Decision 5: `joinstr` of one value of any type, or of several, is an
/// rledger extension (Q-40), each NULL skipped. bean-query takes one set
/// only and refuses the rest: `no function matches "joinstr(str)"`,
/// `"joinstr(int)"`, `"joinstr(str, str)"`, `"joinstr(str, int, date)"`.
#[test]
fn test_joinstr_of_one_value_or_several_is_an_extension() {
    let first = " WHERE account = 'Income:Job'";
    for (query, expected) in [
        ("SELECT joinstr(narration)", "Salary"),
        ("SELECT joinstr(1)", "1"),
        ("SELECT joinstr(payee, narration)", "Employer,Salary"),
        ("SELECT joinstr(payee, 1, date)", "Employer,1,2024-01-02"),
        ("SELECT joinstr(payee, NULL, narration)", "Employer,Salary"),
        // bean-query's own form.
        ("SELECT joinstr(tags)", "t1"),
    ] {
        assert_eq!(rows(&format!("{query}{first}")), [[expected]], "{query}");
    }
    assert_refused(&[("SELECT joinstr()", "joinstr()")]);
}

/// Decision 6: a decimal where bean-query takes an integer is refused. Each
/// was truncated: `date(2024, 1.9, 2.9)` was 2024-01-02, `maxwidth(s, 6.9)`
/// cut at 6, `splitcomp(s, ':', 1.9)` read part 1, `grepn(r, s, 1.0)` read
/// group 1.
#[test]
fn test_a_decimal_where_an_integer_is_taken_is_refused() {
    assert_refused(&[
        ("SELECT date(2024.7, 1, 1)", "date(decimal, int, int)"),
        ("SELECT date(2024, 1.9, 2.9)", "date(int, decimal, decimal)"),
        ("SELECT date(2024, 1, 2.0)", "date(int, int, decimal)"),
        (
            "SELECT maxwidth('abcdefghij', 6.9)",
            "maxwidth(str, decimal)",
        ),
        (
            "SELECT splitcomp('a:b:c', ':', 1.9)",
            "splitcomp(str, str, decimal)",
        ),
        (
            "SELECT grepn('(a)', 'abc', 1.0)",
            "grepn(str, str, decimal)",
        ),
    ]);
}

/// Decision 6: an integer where bean-query takes a decimal or an interval is
/// an rledger extension (Q-41). bean-query refuses each: `no function
/// matches "safediv(int, int)"`, `"safediv(int, decimal)"`, `"possign(int,
/// str)"`, `"date_bin(int, date, date)"`. A boolean, which bean-query takes
/// as an `int` where it has an `int` signature, is refused here too, as
/// there: `possign(bool, str)`, `safediv(bool, int)`, `date_bin(bool, date,
/// date)`.
#[test]
fn test_an_integer_where_a_decimal_is_taken_is_an_extension() {
    let first = " WHERE account = 'Income:Job'";
    for (query, expected) in [
        ("SELECT safediv(1, 3)", "0.3333333333333333333333333333"),
        ("SELECT safediv(1, 1.5)", "0.6666666666666666666666666667"),
        ("SELECT safediv(1, 0)", "0"),
        // bean-query's own `safediv(decimal, int)`.
        ("SELECT safediv(1.5, 1)", "1.5"),
        ("SELECT possign(5, 'Income:Job')", "-5"),
        ("SELECT date_bin(7, date, 2024-01-01)", "2024-01-01"),
    ] {
        assert_eq!(rows(&format!("{query}{first}")), [[expected]], "{query}");
    }
    assert_refused(&[
        ("SELECT possign(TRUE, 'Income:Job')", "possign(bool, str)"),
        ("SELECT safediv(TRUE, 1)", "safediv(bool, int)"),
        (
            "SELECT date_bin(TRUE, date, 2024-01-01)",
            "date_bin(bool, date, date)",
        ),
    ]);
}

/// Decision 7: `findfirst` searches a set; a string is refused. It was
/// searched as a set of one; `narration ~ 'Sal'` asks that.
#[test]
fn test_findfirst_of_a_string_is_refused() {
    assert_refused(&[("SELECT findfirst('Sal', narration)", "findfirst(str, str)")]);
    assert_eq!(
        rows("SELECT findfirst('t', tags) WHERE account = 'Income:Job'"),
        [["t1"]]
    );
}

/// L1: a NULL literal and a metadata value (`object`) are read by their
/// value on each row, an rledger extension (Q-42). bean-query refuses
/// `length(nonetype)`, `length(object)` and `sum(object)` before any row.
/// A metadata value of a type the function does not take is refused when
/// its row is read, naming the value's type.
#[test]
fn test_null_and_metadata_arguments_are_read_by_value() {
    let first = " WHERE account = 'Income:Job'";
    assert_eq!(rows(&format!("SELECT length(NULL){first}")), [["NULL"]]);
    assert_eq!(
        rows(&format!("SELECT length(entry_meta('note')){first}")),
        [["int 3"]]
    );
    assert_eq!(rows("SELECT sum(entry_meta('nn'))"), [["24"]]);
    // Not refused when no row is read: the value's type is not known.
    assert!(rows("SELECT number(entry_meta('nn')) WHERE FALSE").is_empty());
    assert_eq!(
        error_of(&format!("SELECT number(entry_meta('nn')){first}")),
        "no function matches \"number(decimal)\" name and argument types"
    );
}

/// L2: `count()` counts the rows, as `count(*)` does, an rledger extension
/// (Q-43). bean-query refuses it: `no function matches "count()" name and
/// argument types`.
#[test]
fn test_count_of_nothing_counts_the_rows() {
    assert_eq!(rows("SELECT count()"), [["int 4"]]);
    assert_eq!(rows("SELECT count(*)"), [["int 4"]]);
}

/// `sum()` of an inventory sums it, as bean-query's `SumInventory` does
/// (`2 HOOL {5 USD}` for the one stock row; its `str()` here names the lot
/// date): it was a type error. `sum()` of
/// integers is an integer, as bean-query's `SumInt` is (`repr(sum(1))` is
/// `4`, where it was `Decimal('4')`).
#[test]
fn test_sum_of_an_inventory_and_of_integers() {
    assert_eq!(
        rows("SELECT sum(balance) WHERE account = 'Assets:Stock'"),
        [["2 HOOL { 5 USD, 2024-01-03}"]]
    );
    assert_eq!(rows("SELECT repr(sum(1))"), [["4"]]);
    assert_eq!(rows("SELECT sum(1)"), [["int 4"]]);
    assert_eq!(rows("SELECT sum(1.5)"), [["6.0"]]);
    // In a subquery's aggregation too.
    assert_eq!(rows("SELECT sum(x) FROM (SELECT 1 AS x)"), [["int 4"]]);
    assert_eq!(
        rows("SELECT sum(b) FROM (SELECT balance AS b WHERE account = 'Assets:Stock')"),
        [["2 HOOL { 5 USD, 2024-01-03}"]]
    );
}

/// A known function given an argument of a type it does not take is
/// refused before any row is read, naming the static types as bean-query
/// does: a structured column is named by its type, `length(transaction)`.
#[test]
fn test_wrong_argument_types_are_refused_before_any_row() {
    assert_refused(&[
        ("SELECT units(1)", "units(int)"),
        ("SELECT length(entry)", "length(transaction)"),
        ("SELECT year('x')", "year(str)"),
    ]);
}

/// The error the last of `statements` fails with, run one after another on
/// one executor (`CREATE TABLE`, then a query of it).
fn error_of_statements(statements: &[&str]) -> String {
    let directives = ledger();
    let mut executor = Executor::new(&directives);
    let (last, first) = statements.split_last().expect("a statement");
    for statement in first {
        let parsed = parse(statement).unwrap_or_else(|e| panic!("{statement}: {e}"));
        executor
            .execute(&parsed)
            .unwrap_or_else(|e| panic!("{statement}: {e}"));
    }
    let parsed = parse(last).unwrap_or_else(|e| panic!("{last}: {e}"));
    match executor.execute(&parsed) {
        Ok(result) => panic!("{last} answered {:?}", result.rows),
        Err(error) => error.to_string(),
    }
}

/// An aggregate given a number of arguments it does not take, whose
/// argument types the static check cannot name before a row is read (a
/// created table's column, `id`), is refused when the group is read,
/// naming each argument by its value on the group's first row; it said
/// `invalid arguments for function SUM: expected 1 argument`. bean-query has
/// no `CREATE TABLE`, and its `id` is a `str` (Q-14).
#[test]
fn test_aggregate_arity_with_untyped_arguments_is_refused_by_value() {
    assert_eq!(
        error_of("SELECT sum(id, id)"),
        "no function matches \"sum(int, int)\" name and argument types"
    );
    assert_eq!(
        error_of_statements(&[
            "CREATE TABLE t AS SELECT account, number",
            "SELECT sum(number, account) FROM t",
        ]),
        "no function matches \"sum(decimal, str)\" name and argument types"
    );
    assert_eq!(
        error_of_statements(&[
            "CREATE TABLE t AS SELECT account, number",
            "SELECT account, count(number, number) FROM t GROUP BY account",
        ]),
        "no function matches \"count(decimal, decimal)\" name and argument types"
    );
}

/// `has_account` in a `FROM` filter with a wrong count of arguments is
/// refused as bean-query refuses `has_account('Cash', 'x')`: `no function
/// matches "has_account(str, str)" name and argument types`. A bare word,
/// which rledger reads as the pattern it spells and the static check cannot
/// type, is named a `str`; it said `invalid arguments for function
/// has_account: expected 1 argument`.
#[test]
fn test_has_account_in_from_with_a_wrong_count_is_refused() {
    for query in [
        "SELECT date FROM has_account('Cash', 'x')",
        "SELECT date FROM has_account(Cash, 'x')",
        "SELECT date FROM has_account(Cash, Stock)",
    ] {
        assert_eq!(
            error_of(query),
            "no function matches \"has_account(str, str)\" name and argument types",
            "{query}"
        );
    }
    assert_eq!(
        error_of("SELECT date FROM has_account()"),
        "no function matches \"has_account()\" name and argument types"
    );
}
