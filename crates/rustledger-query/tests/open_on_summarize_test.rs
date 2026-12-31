//! `FROM ... OPEN ON / CLOSE / CLEAR` rewrite the ledger as beanquery does,
//! with beancount's `summarize.open`, `close` and `clear` (#2401, #2406).
//!
//! Every expected value below is bean-query's (beanquery 0.2.0, beancount
//! 3.2.3) on the same ledger, except where a test says otherwise.

use std::path::Path;

use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::executor::SummaryAccounts;
use rustledger_query::{Executor, Value, parse};

/// A cell as a string: the core types' own `Display`, empty for NULL.
fn cell(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        Value::Number(n) => n.to_string(),
        Value::Integer(i) => i.to_string(),
        Value::Date(d) => d.to_string(),
        Value::Boolean(b) => b.to_string(),
        Value::Amount(a) => a.to_string(),
        Value::Position(p) => p.to_string(),
        Value::Inventory(inv) => inv.to_string(),
        Value::Null => String::new(),
        other => format!("{other:?}"),
    }
}

/// A booked ledger, as the CLI queries it.
fn load(source: &str) -> rustledger_loader::Ledger {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", source);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(
        ledger.errors.is_empty(),
        "fixture must be clean: {:?}",
        ledger.errors
    );
    ledger
}

/// Every row of `query` as its cells' `Display` strings.
fn rows(source: &str, query: &str) -> Vec<Vec<String>> {
    let ledger = load(source);
    // The source-aware constructor, as the CLI builds it, so real rows carry
    // a location and a summary row's missing one is observable.
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor.set_account_types(ledger.options.to_account_types());
    executor.set_booking_method(ledger.booking_method);
    executor.set_summary_accounts(SummaryAccounts::from_options(&ledger.options));
    let result = executor
        .execute(&parse(query).expect("parses"))
        .unwrap_or_else(|e| panic!("{query}: {e}"));
    result
        .rows
        .iter()
        .map(|row| row.iter().map(cell).collect())
        .collect()
}

const OPENING: &str = r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD
2024-01-01 open Equity:Opening USD

2024-01-05 * "opening"
  Assets:Bank      1000.00 USD
  Equity:Opening  -1000.00 USD

2024-02-10 * "lunch"
  Expenses:Food      20.00 USD
  Assets:Bank       -20.00 USD
"#;

const LOTS: &str = r#"
2024-01-01 open Assets:Broker
2024-01-01 open Assets:Cash USD
2024-01-01 open Income:Gains USD
2024-01-01 open Expenses:Fees USD
2024-01-03 * "buy a"
  Assets:Broker   10 AAPL {150.00 USD, "a"}
  Assets:Cash  -1500.00 USD
2024-01-04 * "buy b"
  Assets:Broker   5 AAPL {160.00 USD}
  Assets:Cash   -800.00 USD
2024-01-20 * "sell part of a"
  Assets:Broker   -4 AAPL {150.00 USD, "a"} @ 170.00 USD
  Assets:Cash    675.00 USD
  Expenses:Fees    5.00 USD
  Income:Gains   -80.00 USD
2024-02-10 * "buy c"
  Assets:Broker   2 AAPL {165.00 USD}
  Assets:Cash   -330.00 USD
2024-02-20 * "sell b"
  Assets:Broker   -5 AAPL {160.00 USD} @ 172.00 USD
  Assets:Cash    860.00 USD
  Income:Gains   -60.00 USD
"#;

const AVERAGE: &str = r#"
2024-01-01 open Assets:Broker "AVERAGE"
2024-01-01 open Assets:Cash USD
2024-01-01 open Income:Gains USD
2024-01-03 * "buy"
  Assets:Broker   10 X {100.00 USD}
  Assets:Cash  -1000.00 USD
2024-01-04 * "buy"
  Assets:Broker   10 X {200.00 USD}
  Assets:Cash  -2000.00 USD
2024-01-20 * "sell"
  Assets:Broker   -5 X {}
  Assets:Cash    900.00 USD
  Income:Gains   -150.00 USD
"#;

const EARNINGS: &str = r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Income:Salary USD
2024-01-01 open Expenses:Food USD
2024-01-01 open Expenses:Rent USD
2024-01-01 open Liabilities:Card USD
2024-01-05 * "pay"
  Assets:Bank      3000.00 USD
  Income:Salary   -3000.00 USD
2024-01-10 * "rent"
  Expenses:Rent    1200.00 USD
  Assets:Bank     -1200.00 USD
2024-01-20 * "dinner" #food
  Expenses:Food      45.50 USD
  Liabilities:Card  -45.50 USD
2024-02-05 * "pay"
  Assets:Bank      3000.00 USD
  Income:Salary   -3000.00 USD
2024-02-12 * "groceries"
  Expenses:Food      80.25 USD
  Liabilities:Card  -80.25 USD
2024-03-01 * "card payment"
  Liabilities:Card  125.75 USD
  Assets:Bank      -125.75 USD
"#;

const CONVERSIONS: &str = r#"
2024-01-01 open Assets:USD USD
2024-01-01 open Assets:EUR EUR
2024-01-01 open Equity:Opening USD
2024-01-01 open Expenses:Travel EUR
2024-01-02 * "fund"
  Assets:USD       1000.00 USD
  Equity:Opening  -1000.00 USD
2024-01-10 * "exchange"
  Assets:EUR   100.00 EUR @ 1.10 USD
  Assets:USD  -110.00 USD
2024-01-15 * "spend"
  Expenses:Travel  30.00 EUR
  Assets:EUR      -30.00 EUR
2024-02-10 * "exchange back"
  Assets:USD    55.00 USD
  Assets:EUR   -50.00 EUR @ 1.10 USD
2024-02-20 * "spend"
  Expenses:Travel  10.00 EUR
  Assets:EUR      -10.00 EUR
"#;

/// Compare rows to `expected`, cell for cell.
fn assert_rows(actual: &[Vec<String>], expected: &[&[&str]], what: &str) {
    let actual: Vec<Vec<&str>> = actual
        .iter()
        .map(|row| row.iter().map(String::as_str).collect())
        .collect();
    let expected: Vec<Vec<&str>> = expected.iter().map(|row| row.to_vec()).collect();
    assert_eq!(actual, expected, "{what}");
}

/// The issue's shape: the period's rows start with one summary per account,
/// dated the day before, and the running `balance` carries them in.
#[test]
fn rows_start_from_the_summarized_balances() {
    assert_rows(
        &rows(
            OPENING,
            "SELECT date, flag, account, position, balance FROM OPEN ON 2024-02-01",
        ),
        &[
            &[
                "2024-01-31",
                "S",
                "Assets:Bank",
                "1000.00 USD",
                "1000.00 USD",
            ],
            &[
                "2024-01-31",
                "S",
                "Equity:Opening-Balances",
                "-1000.00 USD",
                "(empty)",
            ],
            &[
                "2024-01-31",
                "S",
                "Equity:Opening",
                "-1000.00 USD",
                "-1000.00 USD",
            ],
            &[
                "2024-01-31",
                "S",
                "Equity:Opening-Balances",
                "1000.00 USD",
                "(empty)",
            ],
            &["2024-02-10", "*", "Expenses:Food", "20.00 USD", "20.00 USD"],
            &["2024-02-10", "*", "Assets:Bank", "-20.00 USD", "(empty)"],
        ],
        "bean-query's rows",
    );
    assert_rows(
        &rows(
            OPENING,
            "SELECT account, sum(position) FROM OPEN ON 2024-02-01 GROUP BY account ORDER BY account",
        ),
        &[
            &["Assets:Bank", "980.00 USD"],
            &["Equity:Opening", "-1000.00 USD"],
            &["Equity:Opening-Balances", "(empty)"],
            &["Expenses:Food", "20.00 USD"],
        ],
        "a balance-sheet account's period total includes its opening balance",
    );
    assert_rows(
        &rows(
            OPENING,
            "SELECT DISTINCT narration FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
        ),
        &[
            &["Opening balance for 'Assets:Bank' (Summarization)"],
            &["Opening balance for 'Equity:Opening' (Summarization)"],
        ],
        "beancount's summary narration",
    );
}

/// Income and expenses before the date are cleared to
/// `account_previous_earnings`, so the period's income statement starts at
/// zero. rledger used to carry them in the income-statement accounts.
#[test]
fn income_and_expenses_before_the_date_move_to_previous_earnings() {
    assert_rows(
        &rows(
            EARNINGS,
            "SELECT flag, account, position FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
        ),
        &[
            &["S", "Assets:Bank", "1800.00 USD"],
            &["S", "Equity:Opening-Balances", "-1800.00 USD"],
            &["S", "Equity:Earnings:Previous", "-1754.50 USD"],
            &["S", "Equity:Opening-Balances", "1754.50 USD"],
            &["S", "Liabilities:Card", "-45.50 USD"],
            &["S", "Equity:Opening-Balances", "45.50 USD"],
        ],
        "bean-query's summaries",
    );
    let balances = rows(EARNINGS, "BALANCES FROM OPEN ON 2024-02-01");
    let find = |account: &str| {
        balances
            .iter()
            .find(|row| row[0] == account)
            .map(|row| row[1].as_str())
    };
    assert_eq!(
        find("Income:Salary"),
        Some("-3000.00 USD"),
        "the period's pay only"
    );
    assert_eq!(
        find("Expenses:Food"),
        Some("80.25 USD"),
        "the period's food only"
    );
    assert_eq!(
        find("Expenses:Rent"),
        None,
        "rent was all before the period"
    );
    assert_eq!(find("Equity:Earnings:Previous"), Some("-1754.50 USD"));
}

/// A lot held at cost is summarized at its cost, date and label, balanced by
/// its cost against the opening-balances account.
#[test]
fn lots_are_summarized_at_their_cost() {
    assert_rows(
        &rows(
            LOTS,
            "SELECT date, account, position FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
        ),
        &[
            &[
                "2024-01-31",
                "Assets:Broker",
                "6 AAPL { 150.00 USD, 2024-01-03, \"a\"}",
            ],
            &["2024-01-31", "Equity:Opening-Balances", "-900.00 USD"],
            &[
                "2024-01-31",
                "Assets:Broker",
                "5 AAPL { 160.00 USD, 2024-01-04}",
            ],
            &["2024-01-31", "Equity:Opening-Balances", "-800.00 USD"],
            &["2024-01-31", "Assets:Cash", "-1625.00 USD"],
            &["2024-01-31", "Equity:Opening-Balances", "1625.00 USD"],
            &["2024-01-31", "Equity:Earnings:Previous", "-75.00 USD"],
            &["2024-01-31", "Equity:Opening-Balances", "75.00 USD"],
        ],
        "bean-query's summaries (its rendering omits the lot date and label)",
    );
    // The period's sale reduces the summarized lot.
    assert_rows(
        &rows(
            LOTS,
            "SELECT account, sum(position) FROM OPEN ON 2024-02-01 WHERE account = 'Assets:Broker' GROUP BY account",
        ),
        &[&[
            "Assets:Broker",
            "6 AAPL { 150.00 USD, 2024-01-03, \"a\"}, 2 AAPL { 165.00 USD, 2024-02-10}",
        ]],
        "the lot sold in the period is gone",
    );
}

/// A price conversion leaves the balances unequal at cost; the residual is
/// summarized to `account_previous_conversions`.
#[test]
fn a_conversion_residual_is_summarized_to_previous_conversions() {
    assert_rows(
        &rows(
            CONVERSIONS,
            "SELECT account, position FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
        ),
        &[
            &["Assets:EUR", "70.00 EUR"],
            &["Equity:Opening-Balances", "-70.00 EUR"],
            &["Assets:USD", "890.00 USD"],
            &["Equity:Opening-Balances", "-890.00 USD"],
            &["Equity:Conversions:Previous", "-100.00 EUR"],
            &["Equity:Opening-Balances", "100.00 EUR"],
            &["Equity:Conversions:Previous", "110.00 USD"],
            &["Equity:Opening-Balances", "-110.00 USD"],
            &["Equity:Earnings:Previous", "30.00 EUR"],
            &["Equity:Opening-Balances", "-30.00 EUR"],
            &["Equity:Opening", "-1000.00 USD"],
            &["Equity:Opening-Balances", "1000.00 USD"],
        ],
        "bean-query's summaries",
    );
}

/// Unset, the summary accounts live under the ledger's own equity root, as
/// beancount's `get_previous_accounts` builds them.
#[test]
fn unset_summary_accounts_use_the_ledgers_equity_root() {
    let source = "option \"name_equity\" \"Eigenkapital\"\n\
                  2024-01-01 open Assets:Bank USD\n\
                  2024-01-01 open Income:Salary USD\n\
                  2024-01-05 * \"pay\"\n  Assets:Bank  10 USD\n  Income:Salary\n";
    let accounts: Vec<String> = rows(
        source,
        "SELECT account FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
    )
    .into_iter()
    .map(|row| row[0].clone())
    .collect();
    assert_eq!(
        accounts,
        [
            "Assets:Bank",
            "Eigenkapital:Opening-Balances",
            "Eigenkapital:Earnings:Previous",
            "Eigenkapital:Opening-Balances",
        ],
        "bean-query's accounts"
    );
}

/// Set, a summary account is a LEAF under the equity root, as beancount reads
/// it (#2408): `Anfang` is `Equity:Anfang`. A value written as a full name
/// (rledger's old documented form) resolves as bean-query resolves it, the
/// root joined on: bean-query 0.2.0 names `Equity:Equity:Anfang` for
/// `option "account_previous_balances" "Equity:Anfang"`. The loader raises
/// E7010 for it.
#[test]
fn set_summary_accounts_are_leaves_under_the_equity_root() {
    let accounts = |balances: &str, earnings: &str| -> Vec<String> {
        let source = format!(
            "option \"account_previous_balances\" \"{balances}\"\n\
             option \"account_previous_earnings\" \"{earnings}\"\n\
             2024-01-01 open Assets:Bank USD\n\
             2024-01-01 open Income:Salary USD\n\
             2024-01-05 * \"pay\"\n  Assets:Bank  10 USD\n  Income:Salary\n"
        );
        rows(
            &source,
            "SELECT account FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
        )
        .into_iter()
        .map(|row| row[0].clone())
        .collect()
    };
    assert_eq!(
        accounts("Anfang", "Vorjahr"),
        [
            "Assets:Bank",
            "Equity:Anfang",
            "Equity:Vorjahr",
            "Equity:Anfang"
        ]
    );
    assert_eq!(
        accounts("Equity:Anfang", "Equity:Vorjahr"),
        [
            "Assets:Bank",
            "Equity:Equity:Anfang",
            "Equity:Equity:Vorjahr",
            "Equity:Equity:Anfang"
        ],
        "bean-query's resolution of a full-name value"
    );
}

/// Opening on a date nothing precedes summarizes nothing: the same rows as
/// no `OPEN ON` at all (bean-query counts 12 postings either way).
#[test]
fn opening_before_every_transaction_changes_nothing() {
    let plain = rows(EARNINGS, "SELECT date, account, position, balance");
    let opened = rows(
        EARNINGS,
        "SELECT date, account, position, balance FROM OPEN ON 2024-01-01",
    );
    assert_eq!(opened, plain);
    assert_eq!(opened.len(), 12);
}

/// AVERAGE, which beancount lacks: the summary is the pool the account holds,
/// realized through the booking engine as `BALANCES` realizes it. Plain
/// inventory addition, beancount's method, would leave the sale booked at the
/// pooled cost as a third, negative lot (#1985). The pool is undated in the
/// engine, so its summary lot takes the summary's date.
#[test]
fn an_average_pool_is_summarized_as_the_account_holds_it() {
    assert_rows(
        &rows(
            AVERAGE,
            "SELECT account, position FROM OPEN ON 2024-02-01 WHERE flag = 'S'",
        ),
        &[
            &["Assets:Broker", "15 X { 150.00 USD, 2024-01-31}"],
            &["Equity:Opening-Balances", "-2250.00 USD"],
            &["Assets:Cash", "-2100.00 USD"],
            &["Equity:Opening-Balances", "2100.00 USD"],
            &["Equity:Earnings:Previous", "-150.00 USD"],
            &["Equity:Opening-Balances", "150.00 USD"],
        ],
        "the realized pool, not three lots",
    );
}

/// `account_balance` (rledger's; beanquery has no such column) starts from
/// the summary too, and a summary row has no source location.
#[test]
fn account_balance_and_location_of_summary_rows() {
    assert_rows(
        &rows(
            OPENING,
            "SELECT date, account_balance, filename FROM OPEN ON 2024-02-01 WHERE account = 'Assets:Bank'",
        ),
        &[
            &["2024-01-31", "1000.00 USD", ""],
            &["2024-02-10", "980.00 USD", "main.beancount"],
        ],
        "account_balance carries the opening balance; a summary has no file",
    );
}

/// JOURNAL takes its date window from the same place `SELECT` does. It used
/// to walk the ledger itself and applied only the `FROM` filter expression,
/// so `OPEN ON` and `CLOSE ON` were silently ignored and the pre-date posting
/// showed as itself.
#[test]
fn journal_honors_the_from_date_window() {
    assert_rows(
        &rows(OPENING, "JOURNAL 'Assets:Bank' FROM OPEN ON 2024-02-01"),
        &[
            &[
                "2024-01-31",
                "S",
                "",
                "Opening balance for 'Assets:Bank' (Summarization)",
                "Assets:Bank",
                "1000.00 USD",
                "1000.00 USD",
            ],
            &[
                "2024-02-10",
                "*",
                "",
                "lunch",
                "Assets:Bank",
                "-20.00 USD",
                "980.00 USD",
            ],
        ],
        "bean-query's journal",
    );
    assert_rows(
        &rows(OPENING, "JOURNAL 'Assets:Bank' FROM CLOSE ON 2024-02-01"),
        &[&[
            "2024-01-05",
            "*",
            "",
            "opening",
            "Assets:Bank",
            "1000.00 USD",
            "1000.00 USD",
        ]],
        "bean-query's journal: nothing from the close date on",
    );
}

/// beanquery refuses a `CLOSE ON` before the `OPEN ON`; the window would
/// otherwise be empty and the query would answer with nothing, silently.
#[test]
fn a_close_before_the_open_is_refused() {
    let ledger = load(OPENING);
    let directives: Vec<_> = ledger.directives.into_iter().map(|s| s.value).collect();
    for query in [
        "SELECT date FROM OPEN ON 2024-03-01 CLOSE ON 2024-02-01",
        "BALANCES FROM OPEN ON 2024-03-01 CLOSE ON 2024-02-01",
        "JOURNAL 'Assets' FROM OPEN ON 2024-03-01 CLOSE ON 2024-02-01",
    ] {
        let err = Executor::new(&directives)
            .execute(&parse(query).expect("parses"))
            .expect_err(query);
        assert!(
            err.to_string().contains("CLOSE date must follow OPEN date"),
            "{query}: {err}"
        );
    }
    // Equal dates are an empty period, not an error, as in beanquery.
    assert!(
        rows(
            OPENING,
            "SELECT date FROM OPEN ON 2024-02-01 CLOSE ON 2024-02-01"
        )
        .iter()
        .all(|r| r[0] != "2024-02-10")
    );
}

/// #2406: `CLEAR` transfers every income-statement balance to
/// `account_current_earnings`, dated the last entry's date. rledger used to
/// ignore the keyword, and `FROM CLEAR` alone failed as a table name.
#[test]
fn clear_transfers_the_income_statement_to_current_earnings() {
    assert_rows(
        &rows(
            EARNINGS,
            "SELECT date, flag, narration, account, position FROM CLEAR WHERE flag = 'T'",
        ),
        &[
            &[
                "2024-03-01",
                "T",
                "Transfer balance for 'Expenses:Food' (Transfer balance)",
                "Expenses:Food",
                "-125.75 USD",
            ],
            &[
                "2024-03-01",
                "T",
                "Transfer balance for 'Expenses:Food' (Transfer balance)",
                "Equity:Earnings:Current",
                "125.75 USD",
            ],
            &[
                "2024-03-01",
                "T",
                "Transfer balance for 'Expenses:Rent' (Transfer balance)",
                "Expenses:Rent",
                "-1200.00 USD",
            ],
            &[
                "2024-03-01",
                "T",
                "Transfer balance for 'Expenses:Rent' (Transfer balance)",
                "Equity:Earnings:Current",
                "1200.00 USD",
            ],
            &[
                "2024-03-01",
                "T",
                "Transfer balance for 'Income:Salary' (Transfer balance)",
                "Income:Salary",
                "6000.00 USD",
            ],
            &[
                "2024-03-01",
                "T",
                "Transfer balance for 'Income:Salary' (Transfer balance)",
                "Equity:Earnings:Current",
                "-6000.00 USD",
            ],
        ],
        "bean-query's transfers",
    );
    assert_rows(
        &rows(
            EARNINGS,
            "SELECT account, sum(position) FROM CLOSE ON 2024-03-01 CLEAR GROUP BY account ORDER BY account",
        ),
        &[
            &["Assets:Bank", "4800.00 USD"],
            &["Equity:Earnings:Current", "-4674.25 USD"],
            &["Expenses:Food", "(empty)"],
            &["Expenses:Rent", "(empty)"],
            &["Income:Salary", "(empty)"],
            &["Liabilities:Card", "-125.75 USD"],
        ],
        "bean-query's totals: the income statement cleared into current earnings",
    );
}

/// #2406: `CLOSE` books beancount's conversions entry, the period's balance
/// at cost negated into `account_current_conversions` at a zero price. Its
/// narration names the balance sorted as beancount's `str(Inventory)` sorts
/// it (USD before EUR), while the postings keep the balance's own order.
#[test]
fn close_books_the_conversion_residual() {
    assert_rows(
        &rows(
            CONVERSIONS,
            "SELECT date, flag, narration, account, position, price FROM CLOSE ON 2024-03-01 WHERE flag = 'C'",
        ),
        &[
            &[
                "2024-02-29",
                "C",
                "Conversion for (-55.00 USD, 50.00 EUR)",
                "Equity:Conversions:Current",
                "-50.00 EUR",
                "0 NOTHING",
            ],
            &[
                "2024-02-29",
                "C",
                "Conversion for (-55.00 USD, 50.00 EUR)",
                "Equity:Conversions:Current",
                "55.00 USD",
                "0 NOTHING",
            ],
        ],
        "bean-query's conversions entry",
    );
    // A bare CLOSE truncates nothing and dates the entry at the last entry.
    assert_rows(
        &rows(
            CONVERSIONS,
            "SELECT date, account, position FROM CLOSE WHERE flag = 'C'",
        ),
        &[
            &["2024-02-20", "Equity:Conversions:Current", "-50.00 EUR"],
            &["2024-02-20", "Equity:Conversions:Current", "55.00 USD"],
        ],
        "bean-query's bare CLOSE",
    );
    // With `OPEN ON`, the residual before the date is in the summaries, so the
    // entry books only the period's.
    assert_rows(
        &rows(
            CONVERSIONS,
            "SELECT account, position FROM OPEN ON 2024-02-01 CLOSE ON 2024-03-01 WHERE flag = 'C'",
        ),
        &[
            &["Equity:Conversions:Current", "-55.00 USD"],
            &["Equity:Conversions:Current", "50.00 EUR"],
        ],
        "bean-query's order (the summaries meet USD first): the period's residual only",
    );
    // No price conversion, no residual: no entry.
    assert!(
        rows(
            EARNINGS,
            "SELECT flag FROM CLOSE ON 2024-03-01 WHERE flag = 'C'"
        )
        .is_empty(),
        "a ledger balanced at cost gets no conversions entry"
    );
}

/// Unset, the current accounts live under the ledger's own equity root, and
/// the conversions entry is priced in `conversion_currency`.
#[test]
fn close_and_clear_use_the_ledgers_equity_root_and_conversion_currency() {
    let source = "option \"name_equity\" \"Eigenkapital\"\n\
                  option \"conversion_currency\" \"EUR\"\n\
                  2024-01-01 open Assets:USD USD\n\
                  2024-01-01 open Assets:EUR EUR\n\
                  2024-01-01 open Income:Pay USD\n\
                  2024-01-05 * \"pay\"\n  Assets:USD  100.00 USD\n  Income:Pay\n\
                  2024-01-10 * \"fx\"\n  Assets:EUR  50.00 EUR @ 1.10 USD\n  Assets:USD  -55.00 USD\n";
    assert_rows(
        &rows(
            source,
            "SELECT date, flag, account, position, price FROM CLOSE CLEAR WHERE flag != '*'",
        ),
        &[
            &[
                "2024-01-10",
                "C",
                "Eigenkapital:Conversions:Current",
                "-50.00 EUR",
                "0 EUR",
            ],
            &[
                "2024-01-10",
                "C",
                "Eigenkapital:Conversions:Current",
                "55.00 USD",
                "0 EUR",
            ],
            &["2024-01-10", "T", "Income:Pay", "100.00 USD", ""],
            &[
                "2024-01-10",
                "T",
                "Eigenkapital:Earnings:Current",
                "-100.00 USD",
                "",
            ],
        ],
        "bean-query's accounts (it renders the price through the display context: 0.00 EUR)",
    );
}

/// `OPEN ON` with a bare `CLOSE` and `CLEAR`. bean-query 0.2.0 crashes on this
/// form (its compiler compares the open date with the bare CLOSE's `True`), so
/// the expected rows are beancount's own `summarize.open_opt`, `close_opt(None)`
/// and `clear_opt`, applied in beanquery's order. The period after 2024-02-15
/// has no conversion, so there is no `C` entry; its travel expense is cleared.
#[test]
fn open_with_a_bare_close_and_clear_matches_beancounts_summarize() {
    assert_rows(
        &rows(
            CONVERSIONS,
            "SELECT date, flag, account, position FROM OPEN ON 2024-02-15 CLOSE CLEAR WHERE flag != '*'",
        ),
        &[
            &["2024-02-14", "S", "Assets:EUR", "20.00 EUR"],
            &["2024-02-14", "S", "Equity:Opening-Balances", "-20.00 EUR"],
            &["2024-02-14", "S", "Assets:USD", "945.00 USD"],
            &["2024-02-14", "S", "Equity:Opening-Balances", "-945.00 USD"],
            &[
                "2024-02-14",
                "S",
                "Equity:Conversions:Previous",
                "-50.00 EUR",
            ],
            &["2024-02-14", "S", "Equity:Opening-Balances", "50.00 EUR"],
            &[
                "2024-02-14",
                "S",
                "Equity:Conversions:Previous",
                "55.00 USD",
            ],
            &["2024-02-14", "S", "Equity:Opening-Balances", "-55.00 USD"],
            &["2024-02-14", "S", "Equity:Earnings:Previous", "30.00 EUR"],
            &["2024-02-14", "S", "Equity:Opening-Balances", "-30.00 EUR"],
            &["2024-02-14", "S", "Equity:Opening", "-1000.00 USD"],
            &["2024-02-14", "S", "Equity:Opening-Balances", "1000.00 USD"],
            &["2024-02-20", "T", "Expenses:Travel", "-10.00 EUR"],
            &["2024-02-20", "T", "Equity:Earnings:Current", "10.00 EUR"],
        ],
        "beancount's summarize (bean-query cannot run this query)",
    );
}

/// #2407: a `FROM` filter expression before the modifiers, beanquery's order
/// (`FROM <expr> [OPEN ON d] [CLOSE [ON d]] [CLEAR]`), used to be a syntax
/// error. The expression filters the summarized stream, so it can drop a
/// summary row (`month >= 2` drops the 2024-01-31 summaries) and keep a
/// transfer.
#[test]
fn a_filter_expression_before_the_modifiers() {
    assert_rows(
        &rows(
            OPENING,
            "SELECT date, flag, account, position FROM has_account('Bank') OPEN ON 2024-02-01",
        ),
        &[
            &["2024-01-31", "S", "Assets:Bank", "1000.00 USD"],
            &["2024-01-31", "S", "Equity:Opening-Balances", "-1000.00 USD"],
            &["2024-02-10", "*", "Expenses:Food", "20.00 USD"],
            &["2024-02-10", "*", "Assets:Bank", "-20.00 USD"],
        ],
        "bean-query's rows",
    );
    assert_rows(
        &rows(
            EARNINGS,
            "SELECT date, flag, account, position FROM year = 2024 AND month >= 2 OPEN ON 2024-02-01 CLOSE ON 2024-03-01 CLEAR",
        ),
        &[
            &["2024-02-05", "*", "Assets:Bank", "3000.00 USD"],
            &["2024-02-05", "*", "Income:Salary", "-3000.00 USD"],
            &["2024-02-12", "*", "Expenses:Food", "80.25 USD"],
            &["2024-02-12", "*", "Liabilities:Card", "-80.25 USD"],
            &["2024-02-12", "T", "Expenses:Food", "-80.25 USD"],
            &["2024-02-12", "T", "Equity:Earnings:Current", "80.25 USD"],
            &["2024-02-12", "T", "Income:Salary", "3000.00 USD"],
            &["2024-02-12", "T", "Equity:Earnings:Current", "-3000.00 USD"],
        ],
        "bean-query's rows: the summaries fail the filter, the transfers pass",
    );
    // rledger's own order, modifiers then filter, keeps working.
    assert_eq!(
        rows(
            OPENING,
            "SELECT date FROM OPEN ON 2024-02-01 has_account('Bank')"
        ),
        rows(
            OPENING,
            "SELECT date FROM has_account('Bank') OPEN ON 2024-02-01"
        ),
    );
}

/// A summarization posting is synthesized, and `OPEN ON` can synthesize a
/// transaction whose two postings share one account (the opening-balances
/// account summarized into itself). `other_accounts` excludes only the current
/// posting there too, so it still lists that account, and `accounts` lists it
/// once (#2483). Expected values are bean-query's.
#[test]
fn other_accounts_on_a_synthesized_self_transfer() {
    const SELF: &str = r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Savings USD
2024-01-01 open Expenses:Food USD
2024-01-01 open Equity:Opening-Balances USD

2024-01-02 * "opening"
  Assets:Savings  100 USD
  Equity:Opening-Balances  -100 USD

2024-01-05 * "x"
  Expenses:Food  5 USD
  Expenses:Food  5 USD
  Assets:Bank   -10 USD

2024-03-01 * "y"
  Expenses:Food  1 USD
  Assets:Bank   -1 USD
"#;
    let got = rows(
        SELF,
        "SELECT account, accounts, other_accounts FROM OPEN ON 2024-02-01 \
         WHERE 'Assets:Bank' NOT IN accounts AND 'Assets:Savings' NOT IN accounts \
         AND 'Equity:Earnings:Previous' NOT IN accounts",
    );
    let one = r#"StringSet(["Equity:Opening-Balances"])"#;
    let other = r#"StringList(["Equity:Opening-Balances"])"#;
    assert_eq!(
        got,
        vec![
            vec![
                "Equity:Opening-Balances".to_string(),
                one.to_string(),
                other.to_string()
            ],
            vec![
                "Equity:Opening-Balances".to_string(),
                one.to_string(),
                other.to_string()
            ],
        ],
    );
}

/// Two three-way splits whose per-account totals need more digits than a
/// `Decimal` holds (`Expenses:A` totals `312.966…663`, 30 digits), from
/// #3216. Each split leaves a little unallocated (`-1E-27`, then `-1E-26`),
/// inside the tolerance, so the postings before 2016 sum to `-1.1E-26 USD`.
const SPLITS: &str = r#"
2015-01-01 open Income:Pay
2015-01-01 open Expenses:A
2015-01-01 open Expenses:B
2015-01-01 open Expenses:C

2015-01-02 * "Split three ways"
  Income:Pay    -38.59 USD
  Expenses:A     12.863333333333333333333333333 USD
  Expenses:B     12.863333333333333333333333333 USD
  Expenses:C     12.863333333333333333333333333 USD

2015-01-03 * "Split three ways"
  Income:Pay   -900.31 USD
  Expenses:A    300.10333333333333333333333333 USD
  Expenses:B    300.10333333333333333333333333 USD
  Expenses:C    300.10333333333333333333333333 USD
"#;

/// `OPEN ON` books the EXACT conversion residual and earnings, `-1.1E-26 USD`
/// unbalanced and `-1.1E-26 USD` of P&L. rledger used to sum the per-account
/// balances in a `Decimal`, which rounded the total to exactly zero, so this
/// query returned no rows.
///
/// Stricter than Python, deliberately (the #1240 exact-residual tier):
/// bean-query 3.2.3 books `+7E-26` conversions and `+1E-25` earnings here,
/// because beancount adds in its 28-digit context and rounds each account's
/// balance before transferring it.
#[test]
fn open_on_books_the_exact_residual_and_earnings() {
    assert_rows(
        &rows(
            SPLITS,
            "SELECT date, flag, account, position FROM OPEN ON 2016-01-01",
        ),
        &[
            &[
                "2015-12-31",
                "S",
                "Equity:Conversions:Previous",
                "0.000000000000000000000000011 USD",
            ],
            &[
                "2015-12-31",
                "S",
                "Equity:Opening-Balances",
                "-0.000000000000000000000000011 USD",
            ],
            &[
                "2015-12-31",
                "S",
                "Equity:Earnings:Previous",
                "-0.000000000000000000000000011 USD",
            ],
            &[
                "2015-12-31",
                "S",
                "Equity:Opening-Balances",
                "0.000000000000000000000000011 USD",
            ],
        ],
        "the exact residual and P&L before the date",
    );
    // After the first split only: every balance fits, and beancount still
    // leaves `3E-27` on each expense account (its 28-digit rounding of
    // `12.863…333`); here they are cleared, and the residual is `1E-27`.
    assert_rows(
        &rows(
            SPLITS,
            "SELECT account, position FROM OPEN ON 2015-01-03 WHERE flag = 'S'",
        ),
        &[
            &[
                "Equity:Conversions:Previous",
                "0.000000000000000000000000001 USD",
            ],
            &[
                "Equity:Opening-Balances",
                "-0.000000000000000000000000001 USD",
            ],
            &[
                "Equity:Earnings:Previous",
                "-0.000000000000000000000000001 USD",
            ],
            &[
                "Equity:Opening-Balances",
                "0.000000000000000000000000001 USD",
            ],
        ],
        "no expense account survives the clear",
    );
}

/// `CLOSE` books the exact residual of the period too: `1.1E-26 USD`, where a
/// `Decimal` running balance rounded it to `1E-26` (bean-query 3.2.3:
/// `7E-26`). With `OPEN ON` first, the summaries carry the residual before
/// the date exactly, so `CLOSE` converts only the period's own.
///
/// The narration names the same exact balance the entry books, negated, as
/// beancount's `Conversion for {balance}` does (bean-query 3.2.3 names and
/// books its rounded `7E-26` on both queries). It used to name the rounded
/// `Decimal` running balance, `-1E-26`, next to a booked `1.1E-26`. Every
/// value here is bean-query's when it runs in a 200-digit decimal context.
#[test]
fn close_books_the_exact_residual() {
    assert_rows(
        &rows(
            SPLITS,
            "SELECT narration, account, position FROM CLOSE ON 2016-01-01 WHERE flag = 'C'",
        ),
        &[&[
            "Conversion for (-0.000000000000000000000000011 USD)",
            "Equity:Conversions:Current",
            "0.000000000000000000000000011 USD",
        ]],
        "the exact residual of the period, named in the narration",
    );
    // `1E-26` at 26 places, not 27, although the summaries' postings have
    // 27: they sum to zero, so beancount's inventory drops the `USD` key,
    // and the period's own postings (2 and 26 places) bring it back.
    assert_rows(
        &rows(
            SPLITS,
            "SELECT narration, account, position FROM OPEN ON 2015-01-03 CLOSE ON 2016-01-01 WHERE flag = 'C'",
        ),
        &[&[
            "Conversion for (-0.00000000000000000000000001 USD)",
            "Equity:Conversions:Current",
            "0.00000000000000000000000001 USD",
        ]],
        "the period's own residual, the earlier one is in the summaries",
    );
    assert!(
        rows(
            SPLITS,
            "SELECT flag FROM OPEN ON 2016-01-01 CLOSE ON 2017-01-01 WHERE flag = 'C'",
        )
        .is_empty(),
        "the summaries net to zero at cost: nothing is left to convert",
    );
}

/// A balance that returns to zero, then moves again: `1.005 USD` in and out,
/// then a conversion, and `2.500 USD` earned and refunded. beancount's inventory drops a key whose units reach
/// zero, so the `USD` key comes back with the scale of the postings after it,
/// and a `-11` keeps 0 places. rledger summed every posting and padded to the
/// widest scale seen (`11.000`, and `-3.000` of earnings), and listed `OPEN ON`'s conversions in its own
/// inventory's order, USD first.
const ZERO_CROSSING: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Income:X

2024-01-02 * "in and out"
  Assets:A    1.005 USD
  Assets:B   -1.005 USD

2024-01-02 * "earned"
  Income:X    -2.500 USD
  Assets:A     2.500 USD

2024-01-02 * "refunded"
  Income:X     2.500 USD
  Assets:A    -2.500 USD

2024-01-03 * "conversion"
  Assets:A   10 EUR @ 1.1 USD
  Assets:B  -11 USD

2024-01-04 * "earned again"
  Income:X    -3 USD
  Assets:A     3 USD
"#;

/// The conversion residual and the earnings carry the scale and order of
/// beancount's inventories (bean-query 3.2.3, exactly), in `CLOSE`'s entry
/// and its narration and in `OPEN ON`'s summaries.
#[test]
fn summaries_keep_the_scale_of_beancounts_inventory() {
    assert_rows(
        &rows(
            ZERO_CROSSING,
            "SELECT narration, account, position FROM CLOSE ON 2025-01-01 WHERE flag = 'C'",
        ),
        &[
            &[
                "Conversion for (-11 USD, 10 EUR)",
                "Equity:Conversions:Current",
                "-10 EUR",
            ],
            &[
                "Conversion for (-11 USD, 10 EUR)",
                "Equity:Conversions:Current",
                "11 USD",
            ],
        ],
        "a zero-crossing key restarts its scale",
    );
    assert_rows(
        &rows(
            ZERO_CROSSING,
            "SELECT account, position FROM OPEN ON 2025-01-01 WHERE account ~ '^Equity:(Conv|Earn)'",
        ),
        &[
            &["Equity:Conversions:Previous", "-10 EUR"],
            &["Equity:Conversions:Previous", "11 USD"],
            &["Equity:Earnings:Previous", "-3 USD"],
        ],
        "the same for the conversions and earnings OPEN ON summarizes",
    );
}
