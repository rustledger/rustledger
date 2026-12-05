//! `rledger report ... --from/--to/--year/--time` (#2643): the shared date
//! window, applied by CLAMPING the ledger (`rustledger_ops::clamp`), never by
//! filtering it.
//!
//! The expected figures are beancount's. Each window's per-account balances
//! were produced from this exact ledger by beancount 3.2.3's
//! `summarize.clamp_opt` (the clamp Fava's time filter runs) and cross-checked
//! with bean-query, e.g.
//!
//! ```text
//! bean-query window.beancount "SELECT account, sum(position)
//!     FROM OPEN ON 2023-01-01 CLOSE ON 2024-01-01 GROUP BY account"
//! ```
//!
//! Every asset, liability, income and expense account must match beancount
//! exactly, lot by lot, and so must the end-of-window conversions entry
//! `clamp_opt` books to `Equity:Conversions:Current`. The rest of equity is
//! compared at cost: beancount and rledger split the same opening equity
//! differently between accounts (bean-query's `OPEN ON` books pre-window
//! conversions to `Equity:Conversions:Previous`).

mod common;

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use rust_decimal::Decimal;
use serde_json::Value;

/// Two-and-a-bit years: salary, spending on a card, shares bought at two
/// costs and partly sold FIFO, an `@` and an `@@` currency conversion, a
/// pad, and prices.
const LEDGER: &str = r#"option "operating_currency" "USD"

2022-01-01 open Assets:Bank USD
2022-01-01 open Assets:Wallet USD
2022-01-01 open Assets:Euro EUR
2022-01-01 open Assets:Broker:Cash USD
2022-01-01 open Assets:Broker:AAPL AAPL "FIFO"
2022-01-01 open Liabilities:Card USD
2022-01-01 open Equity:Opening-Balances
2022-01-01 open Income:Salary USD
2022-01-01 open Income:Gains USD
2022-01-01 open Expenses:Food USD
2022-01-01 open Expenses:Travel EUR

2022-01-01 * "opening"
  Assets:Bank  5000.00 USD
  Equity:Opening-Balances

2022-03-15 * "salary"
  Assets:Bank  3000.00 USD
  Income:Salary

2022-04-01 * "groceries"
  Expenses:Food  120.00 USD
  Liabilities:Card

2022-05-01 * "buy shares"
  Assets:Broker:AAPL  10 AAPL {150.00 USD}
  Assets:Bank  -1500.00 USD

2022-06-01 * "fx"
  Assets:Euro  900.00 EUR @ 1.10 USD
  Assets:Bank  -990.00 USD

2022-07-01 price AAPL 170.00 USD
2022-07-01 price EUR 1.05 USD

2022-12-01 pad Assets:Wallet Equity:Opening-Balances
2022-12-02 balance Assets:Wallet  40.00 USD

2023-01-10 * "salary"
  Assets:Bank  3100.00 USD
  Income:Salary

2023-02-01 * "buy more shares"
  Assets:Broker:AAPL  5 AAPL {180.00 USD}
  Assets:Bank  -900.00 USD

2023-03-01 * "trip"
  Expenses:Travel  300.00 EUR
  Assets:Euro

2023-04-01 * "sell shares"
  Assets:Broker:AAPL  -12 AAPL {} @ 200.00 USD
  Assets:Broker:Cash  2400.00 USD
  Income:Gains

2023-05-01 * "fx back"
  Assets:Bank  330.00 USD @@ 300.00 EUR
  Assets:Euro  -300.00 EUR

2023-06-01 * "pay card"
  Liabilities:Card  120.00 USD
  Assets:Bank

2023-06-15 * "groceries"
  Expenses:Food  80.00 USD
  Assets:Wallet

2023-07-01 price AAPL 210.00 USD

2023-12-31 * "year end groceries"
  Expenses:Food  45.00 USD
  Assets:Bank

2024-01-05 * "salary"
  Assets:Bank  3200.00 USD
  Income:Salary

2024-02-01 price AAPL 220.00 USD
"#;

fn write_fixture(source: &str) -> tempfile::NamedTempFile {
    let mut f = tempfile::Builder::new()
        .prefix("report-window-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    f
}

fn run_raw(binary: &PathBuf, args: &[&str]) -> std::process::Output {
    Command::new(binary)
        .args(args)
        .arg("--no-pager")
        .output()
        .unwrap_or_else(|e| panic!("run rledger {args:?}: {e}"))
}

fn run(binary: &PathBuf, args: &[&str]) -> String {
    let out = run_raw(binary, args);
    assert!(
        out.status.success(),
        "rledger {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn json(binary: &PathBuf, args: &[&str]) -> Value {
    let stdout = run(binary, args);
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("not JSON ({e}): {stdout}"))
}

fn dec(s: &str) -> Decimal {
    s.replace(',', "")
        .parse()
        .unwrap_or_else(|_| panic!("number {s:?}"))
}

/// A lot's per-unit cost and currency from a rendered cost annotation such as
/// `{ 180.00 USD, 2023-02-01}` or `{180.00 USD, 2023-02-01}`; `None` for an
/// empty one.
fn parse_cost(cost: &str) -> Option<(Decimal, String)> {
    let inner = cost.trim().strip_prefix('{')?.strip_suffix('}')?;
    let mut tokens = inner.split([' ', ',']).filter(|t| !t.is_empty());
    let number = dec(tokens.next()?);
    let currency = tokens.next()?.to_string();
    Some((number, currency))
}

/// `account -> {"CUR" or "CUR {cost CUR}" -> units}`, from rows carrying
/// `account`, an amount field, `currency` and `cost`.
type Balances = BTreeMap<String, BTreeMap<String, Decimal>>;

fn balances_from_rows(rows: &[Value], amount_field: &str) -> Balances {
    let mut out: Balances = BTreeMap::new();
    for row in rows {
        let account = row["account"].as_str().unwrap().to_string();
        let currency = row["currency"].as_str().unwrap();
        let key = match parse_cost(row["cost"].as_str().unwrap_or("")) {
            Some((n, c)) => format!("{currency} {{{n} {c}}}"),
            None => currency.to_string(),
        };
        *out.entry(account).or_default().entry(key).or_default() +=
            dec(row[amount_field].as_str().unwrap());
    }
    out
}

/// Per-currency total at cost of the accounts selected by `pick`.
fn at_cost(balances: &Balances, pick: impl Fn(&str) -> bool) -> BTreeMap<String, Decimal> {
    let mut out: BTreeMap<String, Decimal> = BTreeMap::new();
    for (account, positions) in balances {
        if !pick(account) {
            continue;
        }
        for (key, units) in positions {
            let (amount, currency) = match key.split_once(" {") {
                Some((_, cost)) => {
                    let (n, c) = parse_cost(&format!("{{{cost}")).unwrap();
                    (*units * n, c)
                }
                None => (*units, key.clone()),
            };
            *out.entry(currency).or_default() += amount;
        }
    }
    out.retain(|_, v| !v.is_zero());
    out
}

/// beancount's `clamp_opt` balances for a window, as `(account, key, units)`.
fn oracle(rows: &[(&str, &str, &str)]) -> Balances {
    let mut out: Balances = BTreeMap::new();
    for (account, key, units) in rows {
        out.entry((*account).to_string())
            .or_default()
            .insert((*key).to_string(), dec(units));
    }
    out
}

/// beancount 3.2.3 `clamp_opt(entries, 2023-01-01, 2024-01-01)`.
fn oracle_2023() -> Balances {
    oracle(&[
        ("Assets:Bank", "USD", "7875.00"),
        ("Assets:Broker:AAPL", "AAPL {180.00 USD}", "3"),
        ("Assets:Broker:Cash", "USD", "2400.00"),
        ("Assets:Euro", "EUR", "300.00"),
        ("Assets:Wallet", "USD", "-40.00"),
        ("Equity:Conversions:Current", "USD", "-330.00"),
        ("Equity:Conversions:Current", "EUR", "300.00"),
        ("Equity:Earnings:Previous", "USD", "-2880.00"),
        ("Equity:Opening-Balances", "USD", "-4050.00"),
        ("Equity:Opening-Balances", "EUR", "-900.00"),
        ("Expenses:Food", "USD", "125.00"),
        ("Expenses:Travel", "EUR", "300.00"),
        ("Income:Gains", "USD", "-540.00"),
        ("Income:Salary", "USD", "-3100.00"),
    ])
}

/// beancount 3.2.3 `clamp_opt(entries, 2022-01-01, 2023-01-01)`.
fn oracle_2022() -> Balances {
    oracle(&[
        ("Assets:Bank", "USD", "5510.00"),
        ("Assets:Broker:AAPL", "AAPL {150.00 USD}", "10"),
        ("Assets:Euro", "EUR", "900.00"),
        ("Assets:Wallet", "USD", "40.00"),
        ("Equity:Conversions:Current", "USD", "990.00"),
        ("Equity:Conversions:Current", "EUR", "-900.00"),
        ("Equity:Opening-Balances", "USD", "-5040.00"),
        ("Expenses:Food", "USD", "120.00"),
        ("Income:Salary", "USD", "-3000.00"),
        ("Liabilities:Card", "USD", "-120.00"),
    ])
}

/// beancount 3.2.3 `clamp_opt(entries, 2023-02-01, 2023-05-01)`.
fn oracle_feb_to_apr_2023() -> Balances {
    oracle(&[
        ("Assets:Bank", "USD", "7710.00"),
        ("Assets:Broker:AAPL", "AAPL {180.00 USD}", "3"),
        ("Assets:Broker:Cash", "USD", "2400.00"),
        ("Assets:Euro", "EUR", "600.00"),
        ("Assets:Wallet", "USD", "40.00"),
        ("Equity:Earnings:Previous", "USD", "-5980.00"),
        ("Equity:Opening-Balances", "USD", "-4050.00"),
        ("Equity:Opening-Balances", "EUR", "-900.00"),
        ("Expenses:Travel", "EUR", "300.00"),
        ("Income:Gains", "USD", "-540.00"),
        ("Liabilities:Card", "USD", "-120.00"),
    ])
}

fn is_equity(account: &str) -> bool {
    account.starts_with("Equity:")
}

const CONVERSIONS: &str = "Equity:Conversions:Current";

/// Non-equity accounts and the conversions entry match beancount lot for
/// lot; the rest of equity matches at cost.
fn assert_matches_oracle(got: &Balances, want: &Balances, label: &str) {
    let non_equity = |b: &Balances| -> Balances {
        b.iter()
            .filter(|(a, _)| !is_equity(a))
            .map(|(a, p)| (a.clone(), p.clone()))
            .collect()
    };
    assert_eq!(
        non_equity(got),
        non_equity(want),
        "{label}: non-equity accounts"
    );
    let equity = |a: &str| is_equity(a) && a != CONVERSIONS;
    assert_eq!(
        at_cost(got, equity),
        at_cost(want, equity),
        "{label}: equity at cost"
    );
    assert_eq!(
        got.get(CONVERSIONS),
        want.get(CONVERSIONS),
        "{label}: the conversions entry at the window's end"
    );
}

fn balances_report(bin: &PathBuf, path: &Path, window: &[&str]) -> Balances {
    let mut args = vec!["report", path.to_str().unwrap(), "-f", "json", "balances"];
    args.extend_from_slice(window);
    let v = json(bin, &args);
    balances_from_rows(v.as_array().unwrap(), "amount")
}

#[test]
fn windowed_balances_match_beancounts_clamp() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    for (window, want, label) in [
        (vec!["--year", "2023"], oracle_2023(), "--year 2023"),
        (vec!["--time", "2023"], oracle_2023(), "--time 2023"),
        (
            vec!["--from", "2023-01-01", "--to", "2024-01-01"],
            oracle_2023(),
            "--from/--to 2023",
        ),
        (vec!["--time", "fy2022"], oracle_2022(), "--time fy2022"),
        (
            vec!["--time", "2023-02 - 2023-04"],
            oracle_feb_to_apr_2023(),
            "--time 2023-02 - 2023-04",
        ),
    ] {
        let got = balances_report(&bin, f.path(), &window);
        assert_matches_oracle(&got, &want, label);
    }
}

/// The window CLAMPS: earlier income is not lost, it moves to equity, so the
/// windowed balances sum to zero at cost, the window's conversion residual
/// booked to `Equity:Conversions:Current` as beancount's `clamp_opt` books it.
#[test]
fn windowed_balances_carry_earlier_activity_into_equity() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    let got = balances_report(&bin, f.path(), &["--year", "2023"]);
    assert_eq!(
        got["Equity:Earnings:Previous"]["USD"],
        dec("-2880.00"),
        "2022's net income must be carried in as previous earnings"
    );
    // Nothing from 2024 survives the window's end.
    assert_eq!(got["Income:Salary"]["USD"], dec("-3100.00"));
    // All accounts at cost: zero, the conversion residual included.
    let total = at_cost(&got, |_| true);
    assert!(total.is_empty(), "off by {total:?}\n{got:#?}");
}

/// The differential's reproducer (#3331 Q1): one `@` conversion inside the
/// window. beancount 3.2.3's `clamp_opt(entries, 2020-02-01, 2020-03-02)`
/// books `Equity:Conversions:Current -9.00 EUR / 9.90 USD`; `report
/// balances --from` used to list no such row, where `balsheet` did.
#[test]
fn test_windowed_balances_book_the_conversions_entry() {
    let bin = common::rledger_binary();
    let f = write_fixture(
        "2020-01-01 open Assets:USD\n\
         2020-01-01 open Assets:EUR\n\
         2020-01-01 open Equity:Opening-Balances\n\
         2020-01-02 * \"fund\"\n  Assets:USD  100.00 USD\n  Equity:Opening-Balances\n\
         2020-03-01 * \"fx\"\n  Assets:EUR   9.00 EUR @ 1.10 USD\n  Assets:USD  -9.90 USD\n",
    );
    let path = f.path().to_str().unwrap();
    let csv = run(
        &bin,
        &[
            "report",
            path,
            "-f",
            "csv",
            "balances",
            "--from",
            "2020-02-01",
        ],
    );
    assert_eq!(
        csv,
        "account,amount,currency,cost\n\
         Assets:EUR,9.00,EUR,\n\
         Assets:USD,90.10,USD,\n\
         Equity:Conversions:Current,-9.00,EUR,\n\
         Equity:Conversions:Current,9.90,USD,\n\
         Equity:Opening-Balances,-100.00,USD,\n"
    );
    // The balance sheet shows the same account, booked once.
    let sheet = balances_from_rows(
        json(
            &bin,
            &[
                "report",
                path,
                "-f",
                "json",
                "balsheet",
                "--from",
                "2020-02-01",
            ],
        )["accounts"]
            .as_array()
            .unwrap(),
        "amount",
    );
    let balances = balances_report(&bin, f.path(), &["--from", "2020-02-01"]);
    assert_eq!(sheet[CONVERSIONS], balances[CONVERSIONS]);
    // The journal lists the entry last, dated the window's last day,
    // flagged `C`, as beancount's `conversions` books it.
    let journal = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "journal",
            "--from",
            "2020-02-01",
        ],
    );
    let last = journal.as_array().unwrap().last().unwrap();
    assert_eq!(last["flag"], "C", "{journal}");
    assert_eq!(last["date"], "2020-03-01", "{journal}");
    assert_eq!(
        last["narration"], "Conversion for (-9.90 USD, 9.00 EUR)",
        "{journal}"
    );
    // No conversion in the window, no entry.
    let none = balances_report(&bin, f.path(), &["--to", "2020-02-01"]);
    assert!(!none.contains_key(CONVERSIONS), "{none:#?}");
}

#[test]
fn windowed_income_covers_only_the_window() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();
    let v = json(
        &bin,
        &["report", path, "-f", "json", "income", "--year", "2023"],
    );
    let rows = v["accounts"].as_array().unwrap();
    let got: BTreeMap<(String, String), Decimal> = rows
        .iter()
        .map(|r| {
            (
                (
                    r["account"].as_str().unwrap().to_string(),
                    r["currency"].as_str().unwrap().to_string(),
                ),
                dec(r["amount"].as_str().unwrap()),
            )
        })
        .collect();
    // bean-query: SELECT account, sum(position) FROM OPEN ON 2023-01-01
    //   CLOSE ON 2024-01-01 WHERE account ~ '^(Income|Expenses)' GROUP BY account
    let want: BTreeMap<(String, String), Decimal> = [
        ("Expenses:Food", "USD", "125.00"),
        ("Expenses:Travel", "EUR", "300.00"),
        ("Income:Gains", "USD", "-540.00"),
        ("Income:Salary", "USD", "-3100.00"),
    ]
    .into_iter()
    .map(|(a, c, n)| ((a.to_string(), c.to_string()), dec(n)))
    .collect();
    assert_eq!(got, want);
    assert_eq!(
        v["net_income"]["USD"].as_str().map(dec),
        Some(dec("3515.00"))
    );
    assert_eq!(
        v["net_income"]["EUR"].as_str().map(dec),
        Some(dec("-300.00"))
    );
}

/// A balance sheet over a window balances: at cost, assets + liabilities +
/// equity (including the window's earnings and conversion residual) is zero
/// in every currency.
#[test]
fn windowed_balance_sheet_balances() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();
    for window in [
        vec!["--year", "2023"],
        vec!["--year", "2022"],
        vec!["--time", "2023-02 - 2023-04"],
        vec!["--from", "2023-03-01"],
        vec!["--to", "2023-03-01"],
        vec![],
    ] {
        let mut args = vec!["report", path, "-f", "json", "balsheet"];
        args.extend_from_slice(&window);
        let v = json(&bin, &args);
        let sheet = balances_from_rows(v["accounts"].as_array().unwrap(), "amount");
        let total = at_cost(&sheet, |_| true);
        assert!(
            total.is_empty(),
            "balance sheet {window:?} does not balance at cost: off by {total:?}\n{sheet:#?}"
        );
    }

    // The 2023 sheet's two capping lines are beancount's: the window's net
    // income, and clamp_opt's `Equity:Conversions:Current`.
    let v = json(
        &bin,
        &["report", path, "-f", "json", "balsheet", "--year", "2023"],
    );
    let sheet = balances_from_rows(v["accounts"].as_array().unwrap(), "amount");
    let mut earnings = BTreeMap::new();
    earnings.insert("USD".to_string(), dec("-3515.00"));
    earnings.insert("EUR".to_string(), dec("300.00"));
    assert_eq!(sheet["Equity:Earnings:Current"], earnings);
    assert_eq!(sheet[CONVERSIONS], oracle_2023()[CONVERSIONS]);
    // The balance-sheet accounts themselves are the clamped state.
    assert_matches_oracle(
        &sheet
            .iter()
            .filter(|(a, _)| !a.ends_with(":Current"))
            .map(|(a, p)| (a.clone(), p.clone()))
            .collect(),
        &oracle_2023()
            .into_iter()
            .filter(|(a, _)| {
                !a.starts_with("Income:") && !a.starts_with("Expenses:") && !a.ends_with(":Current")
            })
            .collect(),
        "balsheet --year 2023",
    );
}

#[test]
fn windowed_holdings_are_the_holdings_at_the_windows_end() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();
    for (year, units, basis) in [("2022", "10", "1500.00"), ("2023", "3", "540.00")] {
        let v = json(
            &bin,
            &["report", path, "-f", "json", "holdings", "--year", year],
        );
        let aapl = v
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["currency"] == "AAPL")
            .unwrap_or_else(|| panic!("no AAPL holding for {year}: {v}"));
        assert_eq!(dec(aapl["units"].as_str().unwrap()), dec(units), "{year}");
        assert_eq!(
            dec(aapl["cost_basis"].as_str().unwrap()),
            dec(basis),
            "{year}"
        );
    }
    // Before any purchase there is nothing to hold.
    let v = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "holdings",
            "--to",
            "2022-05-01",
        ],
    );
    assert!(
        !v.as_array()
            .unwrap()
            .iter()
            .any(|r| r["currency"] == "AAPL"),
        "{v}"
    );
}

#[test]
fn windowed_journal_lists_openings_then_the_window() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();
    let v = json(
        &bin,
        &["report", path, "-f", "json", "journal", "--year", "2023"],
    );
    let txns = v.as_array().unwrap();
    let narrations: Vec<&str> = txns
        .iter()
        .map(|t| t["narration"].as_str().unwrap())
        .collect();
    // The window's own transactions, in order, and nothing outside it.
    let own: Vec<&str> = txns
        .iter()
        .filter(|t| t["flag"] != "S" && t["flag"] != "C")
        .map(|t| t["narration"].as_str().unwrap())
        .collect();
    assert_eq!(
        own,
        [
            "salary",
            "buy more shares",
            "trip",
            "sell shares",
            "fx back",
            "pay card",
            "groceries",
            "year end groceries",
        ],
        "{narrations:?}"
    );
    // The opening balances are dated the day before the window, as
    // beancount's `clamp_opt` dates them (#3236); everything else is in it.
    for t in txns {
        let date = t["date"].as_str().unwrap();
        if t["flag"] == "S" {
            assert_eq!(date, "2022-12-31", "an opening balance");
        } else {
            assert!(date.starts_with("2023-"), "{date} is outside the window");
        }
    }
    // The opening balances come first and carry the pad's 40 USD into the
    // wallet: the clamp runs over the pad-expanded ledger.
    assert_eq!(txns[0]["flag"], "S");
    let wallet = txns
        .iter()
        .filter(|t| t["flag"] == "S")
        .flat_map(|t| t["postings"].as_array().unwrap())
        .find(|p| p["account"] == "Assets:Wallet")
        .expect("an opening balance for the padded wallet");
    assert_eq!(dec(wallet["amount"].as_str().unwrap()), dec("40.00"));

    // A window that contains the pad still does not list the pad's
    // synthesized transaction, as the unwindowed journal does not.
    let v = json(
        &bin,
        &["report", path, "-f", "json", "journal", "--year", "2022"],
    );
    assert!(
        v.as_array().unwrap().iter().all(|t| t["flag"] != "P"),
        "{v}"
    );
}

#[test]
fn conflicting_window_flags_are_rejected() {
    let bin = common::rledger_binary();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();
    for (args, needle) in [
        (
            vec!["balances", "--time", "2023", "--year", "2023"],
            "--time cannot be combined with --year",
        ),
        (
            vec!["income", "--year", "2023", "--from", "2023-01-01"],
            "--year cannot be combined with --from",
        ),
        (
            vec!["journal", "--time", "2023-13"],
            "failed to parse --time",
        ),
        (vec!["holdings", "--time", "2024 - 2023"], "is empty"),
        (
            vec!["balsheet", "--from", "2023-01-01", "--to", "2023-01-01"],
            "the window is empty",
        ),
        (
            vec!["budget", "--time", "2023", "--to", "2024-01-01"],
            "--time cannot",
        ),
    ] {
        let mut argv = vec!["report", path];
        argv.extend_from_slice(&args);
        let out = run_raw(&bin, &argv);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{args:?} must fail");
        assert!(stderr.contains(needle), "{args:?}: {stderr}");
    }
}

/// `budget` reads the same flags: `--year`/`--time` name the window its
/// `--from`/`--to` always could.
#[test]
fn budget_accepts_the_shared_window() {
    let bin = common::rledger_binary();
    let src =
        format!("{LEDGER}\n2022-01-01 custom \"budget\" Expenses:Food \"monthly\" 100.00 USD\n");
    let f = write_fixture(&src);
    let path = f.path().to_str().unwrap();
    let explicit = run(
        &bin,
        &[
            "report",
            path,
            "-f",
            "csv",
            "budget",
            "--from",
            "2023-01-01",
            "--to",
            "2024-01-01",
        ],
    );
    let year = run(
        &bin,
        &["report", path, "-f", "csv", "budget", "--year", "2023"],
    );
    let time = run(
        &bin,
        &["report", path, "-f", "csv", "budget", "--time", "2023"],
    );
    assert_eq!(year, explicit);
    assert_eq!(time, explicit);
    assert!(explicit.contains("125.00"), "{explicit}");
}

/// The clamp books into the ledger's OWN equity accounts.
#[test]
fn window_uses_the_ledgers_summary_accounts() {
    let bin = common::rledger_binary();
    let src = "option \"name_equity\" \"Eigen\"\n\
               option \"account_previous_earnings\" \"Winst:Vorig\"\n\
               option \"account_current_conversions\" \"Omrekening:Lopend\"\n\
               option \"conversion_currency\" \"XCV\"\n\
               2022-01-01 open Assets:Bank\n\
               2022-01-01 open Assets:Euro\n\
               2022-01-01 open Income:Pay\n\
               2022-06-01 * \"pay\"\n  Assets:Bank  100.00 USD\n  Income:Pay\n\
               2023-06-01 * \"pay\"\n  Assets:Bank  50.00 USD\n  Income:Pay\n\
               2023-07-01 * \"fx\"\n  Assets:Euro  10.00 EUR @ 1.20 USD\n  Assets:Bank\n";
    let f = write_fixture(src);
    let got = balances_report(&bin, f.path(), &["--year", "2023"]);
    assert_eq!(got["Eigen:Winst:Vorig"]["USD"], dec("-100.00"), "{got:#?}");
    assert_eq!(got["Income:Pay"]["USD"], dec("-50.00"));
    // The conversions entry goes to the ledger's `account_current_conversions`
    // (its `conversion_currency` price is pinned by the clamp's own tests;
    // the journal does not print prices).
    assert_eq!(got["Eigen:Omrekening:Lopend"]["EUR"], dec("-10.00"));
    assert_eq!(got["Eigen:Omrekening:Lopend"]["USD"], dec("12.00"));
    assert!(!got.contains_key(CONVERSIONS), "{got:#?}");
    let v = json(
        &bin,
        &[
            "report",
            f.path().to_str().unwrap(),
            "-f",
            "json",
            "balsheet",
            "--year",
            "2023",
        ],
    );
    let sheet = balances_from_rows(v["accounts"].as_array().unwrap(), "amount");
    assert_eq!(
        sheet["Eigen:Earnings:Current"]["USD"],
        dec("-50.00"),
        "{sheet:#?}"
    );
}

/// `ag-rledger report` reads the same window flags and answers the same
/// figures, and rejects the same conflicts.
#[cfg(feature = "ag-rledger")]
#[test]
fn ag_rledger_takes_the_same_window() {
    let bin = common::rledger_binary();
    let ag = PathBuf::from(env!("CARGO_BIN_EXE_ag-rledger"));
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();
    for report in [
        &["balances"][..],
        &["balsheet"][..],
        &["income"][..],
        &["journal"][..],
        &["journal", "--running"][..],
        &["register"][..],
        &["holdings"][..],
    ] {
        let mut args = vec!["report", f.path().to_str().unwrap(), "-f", "json"];
        args.extend_from_slice(report);
        args.extend(["--time", "2023-02 - 2023-04"]);
        let want = json(&bin, &args);
        let mut args = vec!["report", path];
        args.extend_from_slice(report);
        args.extend(["--format", "json", "--time", "2023-02 - 2023-04"]);
        let out = Command::new(&ag)
            .args(&args)
            .output()
            .expect("spawn ag-rledger");
        let env: Value = serde_json::from_slice(&out.stdout).expect("envelope is JSON");
        assert_eq!(env["ok"], Value::Bool(true), "{report:?}: {env}");
        assert_eq!(env["result"]["data"], want, "{report:?}");
    }
    let out = Command::new(&ag)
        .args([
            "report",
            path,
            "income",
            "--year",
            "2023",
            "--to",
            "2024-01-01",
        ])
        .output()
        .expect("spawn ag-rledger");
    let env: Value = serde_json::from_slice(&out.stdout).expect("envelope is JSON");
    assert_eq!(env["ok"], Value::Bool(false), "{env}");
    assert!(
        env.to_string()
            .contains("--year cannot be combined with --to"),
        "{env}"
    );
}

/// #3216: the opening balance a window carries forward is the EXACT
/// pre-window P&L, and the same on every run.
///
/// Two three-way splits leave `-1E-27` and `-1E-26 USD` unallocated, and
/// their per-account totals (`312.966…663`) need more digits than a
/// `Decimal` holds. The earnings roll-up used to fold those totals in
/// `HashMap` order, so each run rounded differently: `-2E-26`, or `0` and
/// no opening balance at all. The exact sum is `-1.1E-26`.
#[test]
fn windowed_register_opening_balance_is_exact_and_stable() {
    const SPLITS: &str = "2015-01-01 open Income:Pay
2015-01-01 open Expenses:A
2015-01-01 open Expenses:B
2015-01-01 open Expenses:C

2015-01-02 * \"Split three ways\"
  Income:Pay    -38.59 USD
  Expenses:A     12.863333333333333333333333333 USD
  Expenses:B     12.863333333333333333333333333 USD
  Expenses:C     12.863333333333333333333333333 USD

2015-01-03 * \"Split three ways\"
  Income:Pay   -900.31 USD
  Expenses:A    300.10333333333333333333333333 USD
  Expenses:B    300.10333333333333333333333333 USD
  Expenses:C    300.10333333333333333333333333 USD
";
    let bin = common::rledger_binary();
    let f = write_fixture(SPLITS);
    let path = f.path().to_str().unwrap();
    let args = ["report", path, "register", "--from", "2016-01-01"];
    let want = "\
Transaction Register
================================================================================

2015-12-31 S Opening balance
  Equity:Earnings:Previous                           -0.000000000000000000000000011 USD | -0.000000000000000000000000011 USD
  Equity:Opening-Balances                            0.000000000000000000000000011 USD |

";
    // Each run is a fresh process, so a fresh `HashMap` seed: a regression
    // shows up as a run that differs.
    for run_no in 0..10 {
        assert_eq!(run(&bin, &args), want, "run {run_no}");
    }
}

/// `balances` without its zero entries, nor accounts left with none.
fn nonzero(balances: Balances) -> Balances {
    balances
        .into_iter()
        .map(|(account, positions)| {
            let positions: BTreeMap<String, Decimal> = positions
                .into_iter()
                .filter(|(_, u)| !u.is_zero())
                .collect();
            (account, positions)
        })
        .filter(|(_, positions)| !positions.is_empty())
        .collect()
}

/// #3236 defect 1: a sale on the window's first day. The opening summary
/// was dated on that day and sorted after the sale, so the sale was booked
/// before the lot it sells (`No matching lot`, or `Not enough units` under
/// AVERAGE). beancount dates the summary the day before.
const FIRST_DAY_SALE: &str = r#"
2020-01-01 open Assets:Broker
2020-01-01 open Assets:Cash USD
2020-01-01 open Income:Gains USD

2020-01-02 * "Buy"
  Assets:Broker  10 X {10 USD}
  Assets:Cash  -100 USD

2020-01-03 * "Sell"
  Assets:Broker  -5 X {10 USD} @ 12 USD
  Assets:Cash     60 USD
  Income:Gains
"#;

/// #3236 defect 2: the contra account already holds EUR without a cost (from
/// `Assets:A`'s summary) when `Assets:B`'s lot is summarized. The contra leg
/// used to be the lot negated, a reduction of `Equity:Opening-Balances` that
/// matched no lot. beancount's contra leg is the lot's weight, `-11.00 USD`.
const CONTRA_HOLDS_THE_COMMODITY: &str = r#"
2020-01-01 open Assets:A
2020-01-01 open Assets:B
2020-01-01 open Assets:Cash USD
2020-01-01 open Expenses:Fees

2020-01-02 * "Spend 1 EUR"
  Assets:A       -1 EUR
  Expenses:Fees   1 EUR

2020-01-02 * "Buy EUR at cost"
  Assets:B       10 EUR {1.10 USD}
  Assets:Cash   -11.00 USD

2020-02-01 * "after"
  Assets:Cash    -1.00 USD
  Expenses:Fees   1.00 USD
"#;

/// Every windowed report runs over the clamped stream: `balances`,
/// `balsheet` and `income` book it again, and `register` sums it.
fn assert_windowed_reports_run(bin: &PathBuf, path: &str, from: &str, label: &str) {
    for report in [
        "balances", "balsheet", "income", "holdings", "journal", "register",
    ] {
        let out = run_raw(bin, &["report", path, report, "--from", from]);
        assert!(
            out.status.success(),
            "{label}: report {report} --from {from} failed: {}",
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

#[test]
fn test_windowed_reports_book_a_sale_on_the_first_day() {
    let bin = common::rledger_binary();
    for method in [
        "STRICT",
        "STRICT_WITH_SIZE",
        "FIFO",
        "LIFO",
        "HIFO",
        "AVERAGE",
    ] {
        let source = format!("option \"booking_method\" \"{method}\"\n{FIRST_DAY_SALE}");
        let f = write_fixture(&source);
        assert_windowed_reports_run(&bin, f.path().to_str().unwrap(), "2020-01-03", method);
        if method == "AVERAGE" {
            continue;
        }
        // beancount 3.2.3 `clamp_opt(entries, 2020-01-03, …)`, realized.
        assert_eq!(
            nonzero(balances_report(&bin, f.path(), &["--from", "2020-01-03"])),
            oracle(&[
                ("Assets:Broker", "X {10 USD}", "5"),
                ("Assets:Cash", "USD", "-40"),
                ("Income:Gains", "USD", "-10"),
            ]),
            "{method}",
        );
    }
}

#[test]
fn test_windowed_opening_balance_is_dated_the_day_before() {
    let bin = common::rledger_binary();
    let f = write_fixture(FIRST_DAY_SALE);
    let path = f.path().to_str().unwrap();
    let v = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "journal",
            "--from",
            "2020-01-03",
        ],
    );
    let rows: Vec<(&str, &str, &str)> = v
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t["date"].as_str().unwrap(),
                t["flag"].as_str().unwrap(),
                t["narration"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        rows,
        [
            ("2020-01-02", "S", "Opening balance"),
            ("2020-01-02", "S", "Opening balance"),
            ("2020-01-03", "*", "Sell"),
        ],
    );
}

#[test]
fn test_windowed_contra_takes_the_lots_weight() {
    let bin = common::rledger_binary();
    let f = write_fixture(CONTRA_HOLDS_THE_COMMODITY);
    assert_windowed_reports_run(&bin, f.path().to_str().unwrap(), "2020-01-10", "contra");
    // beancount 3.2.3 `clamp_opt(entries, 2020-01-10, …)`, realized: the
    // contra account nets to zero and holds no lot.
    assert_eq!(
        nonzero(balances_report(&bin, f.path(), &["--from", "2020-01-10"])),
        oracle(&[
            ("Assets:A", "EUR", "-1"),
            ("Assets:B", "EUR {1.10 USD}", "10"),
            ("Assets:Cash", "USD", "-12.00"),
            ("Equity:Earnings:Previous", "EUR", "1"),
            ("Expenses:Fees", "USD", "1.00"),
        ]),
    );
}

/// An AVERAGE account opens the window with the one pooled lot it holds, as
/// the booking engine realizes it (and BQL's `OPEN ON` opens it), not with
/// each reduction left beside the lots it reduced (#1985), so the windowed
/// balance sheet ends where the whole ledger does.
#[test]
fn test_windowed_average_account_opens_with_its_pool() {
    const POOL: &str = r#"option "booking_method" "AVERAGE"

2020-01-01 open Assets:Broker
2020-01-01 open Assets:Cash USD
2020-01-01 open Income:Gains USD

2020-01-02 * "Buy"
  Assets:Broker  10 X {10 USD}
  Assets:Cash  -100 USD

2020-01-03 * "Buy"
  Assets:Broker  20 X {13 USD}
  Assets:Cash  -260 USD

2020-01-04 * "Sell"
  Assets:Broker  -6 X {} @ 15 USD
  Assets:Cash     90 USD
  Income:Gains

2020-01-05 * "Sell"
  Assets:Broker  -4 X {} @ 15 USD
  Assets:Cash     60 USD
  Income:Gains
"#;
    let bin = common::rledger_binary();
    let f = write_fixture(POOL);
    let path = f.path().to_str().unwrap();
    assert_windowed_reports_run(&bin, path, "2020-01-05", "AVERAGE");
    let held = |b: Balances| -> Balances {
        nonzero(b)
            .into_iter()
            .filter(|(account, _)| account.starts_with("Assets:"))
            .collect()
    };
    let whole = held(balances_report(&bin, f.path(), &[]));
    assert_eq!(
        held(balances_report(&bin, f.path(), &["--from", "2020-01-05"])),
        whole,
    );
    assert_eq!(whole["Assets:Broker"].len(), 1, "one pooled lot: {whole:?}");
}

/// Minimal versions of the corpus ledgers `report balances --from` failed
/// on (#3236): a sale, or a split, on the window's first day, under each
/// booking method the booking benchmark generates, and the ledger2beancount
/// lot ledger whose contra account held a commodity without a cost. Every
/// windowed report runs, and the windowed balance sheet ends where the whole
/// ledger's does.
#[test]
fn test_windowed_reports_run_on_the_ledgers_that_failed() {
    // (name, --from, ledger)
    let lot_sale = |method: &str, spec: &str| {
        format!(
            r#"option "booking_method" "{method}"
2002-01-01 open Assets:Broker
2002-01-01 open Assets:Cash USD
2002-01-01 open Income:Gains USD
2002-01-02 * "Buy ACME"
  Assets:Broker  10 ACME {{100.00 USD}}
  Assets:Cash  -1000.00 USD
2002-01-03 * "Buy ACME"
  Assets:Broker  10 ACME {{110.00 USD}}
  Assets:Cash  -1100.00 USD
2002-01-03 * "Buy BOLT"
  Assets:Broker  5 BOLT {{40.00 USD}}
  Assets:Cash  -200.00 USD
2002-01-04 * "Sell ACME"
  Assets:Broker  -4 ACME {spec} @ 120.00 USD
  Assets:Cash  480.00 USD
  Income:Gains
2002-01-05 * "Buy BOLT"
  Assets:Broker  5 BOLT {{42.00 USD}}
  Assets:Cash  -210.00 USD
"#
        )
    };
    let mut cases: Vec<(String, &str, String)> = vec![
        (
            "beancount-blog-examples chapter-4/5".into(),
            "2024-01-30",
            "2024-01-01 open Assets:Brokerage:AAPL AAPL\n\
             2024-01-01 open Assets:Bank USD\n\
             2024-01-01 open Income:Gains USD\n\
             2024-01-10 * \"Buy AAPL\"\n  Assets:Brokerage:AAPL  10 AAPL {150.00 USD}\n  \
             Assets:Bank  -1500.00 USD\n\
             2024-01-30 * \"Sell AAPL\"\n  Assets:Brokerage:AAPL  -5 AAPL {150.00 USD} @ 180.00 USD\n  \
             Assets:Bank  900.00 USD\n  Income:Gains\n"
                .into(),
        ),
        (
            "fava-portfolio-returns example_stock".into(),
            "2020-06-01",
            "option \"booking_method\" \"FIFO\"\n\
             2020-01-01 open Assets:CORP\n\
             2020-01-01 open Assets:Cash USD\n\
             2020-01-01 open Income:PnL USD\n\
             2020-01-01 open Expenses:Fees USD\n\
             2020-02-01 * \"Buy 200 CORP\"\n  Assets:Cash  -210 USD\n  Assets:CORP  200 CORP {1 USD}\n  \
             Expenses:Fees  10 USD\n\
             2020-05-01 * \"Buy 100 CORP\"\n  Assets:Cash  -310 USD\n  Assets:CORP  100 CORP {3 USD}\n  \
             Expenses:Fees  10 USD\n\
             2020-06-01 * \"Sell 50 CORP\"\n  Assets:Cash  90 USD\n  Assets:CORP  -50 CORP {}\n  \
             Income:PnL  -50 USD\n  Expenses:Fees  10 USD\n"
                .into(),
        ),
        (
            "fava-portfolio-returns stock_split".into(),
            "2020-02-01",
            "2020-01-01 open Assets:ETrade:CORPSPL\n\
             2020-01-01 open Assets:ETrade:Cash USD\n\
             2020-01-01 open Expenses:Fees USD\n\
             2020-01-01 * \"Buy 50 CORPSPL\"\n  Assets:ETrade:Cash  -110.00 USD\n  \
             Assets:ETrade:CORPSPL  50 CORPSPL {1.00 USD}\n  Expenses:Fees\n\
             2020-02-01 * \"CORPSPL Stock split 10:1\"\n  Assets:ETrade:CORPSPL  -50 CORPSPL {}\n  \
             Assets:ETrade:CORPSPL  500 CORPSPL {0.10 USD}\n"
                .into(),
        ),
        (
            "beancount-import vanguard_invalid_journal".into(),
            "2011-07-15",
            "2011-01-01 open Assets:Vanguard:VFINX VFINX\n\
             2011-01-01 open Assets:Vanguard:Cash USD\n\
             2011-01-01 open Income:Gains USD\n\
             2011-07-01 * \"BUYMF\"\n  Assets:Vanguard:VFINX  100.000 VFINX {90 USD}\n  \
             Assets:Vanguard:Cash  -9000.000 USD\n\
             2011-07-15 * \"SELLMF\"\n  Assets:Vanguard:VFINX  -42.123 VFINX {} @ 100 USD\n  \
             Assets:Vanguard:Cash  4212.300 USD\n  Income:Gains\n"
                .into(),
        ),
        (
            "ledger2beancount tests_lots".into(),
            "2020-01-10",
            CONTRA_HOLDS_THE_COMMODITY.into(),
        ),
    ];
    for method in ["STRICT", "STRICT_WITH_SIZE"] {
        cases.push((
            format!("booking benchmark {method}"),
            "2002-01-04",
            lot_sale(method, "{100.00 USD, 2002-01-02}"),
        ));
    }
    for method in ["FIFO", "LIFO", "HIFO", "AVERAGE"] {
        cases.push((
            format!("booking benchmark {method}"),
            "2002-01-04",
            lot_sale(method, "{}"),
        ));
    }

    let bin = common::rledger_binary();
    for (name, from, source) in &cases {
        let f = write_fixture(source);
        let path = f.path().to_str().unwrap();
        let check = Command::new(&bin)
            .args(["check", path])
            .output()
            .expect("run rledger check");
        assert!(
            check.status.success(),
            "{name}: fixture must check clean: {}{}",
            String::from_utf8_lossy(&check.stdout),
            String::from_utf8_lossy(&check.stderr),
        );
        assert_windowed_reports_run(&bin, path, from, name);
        let held = |b: Balances| -> Balances {
            nonzero(b)
                .into_iter()
                .filter(|(account, _)| account.starts_with("Assets:"))
                .collect()
        };
        assert_eq!(
            held(balances_report(&bin, f.path(), &["--from", from])),
            held(balances_report(&bin, f.path(), &[])),
            "{name}: the windowed balance sheet ends where the ledger does",
        );
    }
}

/// A lot bought at a total cost opens the window weighing
/// `99.99999999999999999999999999 USD`, its cost amount as beancount's
/// `clamp_opt` weighs it, and every windowed report runs over it. (Beside a
/// second such weight, `register`'s running total can need more digits than
/// a `Decimal` holds, and `register` refuses that sum: #3237.)
#[test]
fn test_windowed_reports_run_over_a_total_cost_lot() {
    const TOTAL_COST: &str = r#"
2020-01-01 open Assets:Broker
2020-01-01 open Assets:Cash USD

2020-01-02 * "Buy"
  Assets:Broker  3 X {{100 USD}}
  Assets:Cash  -100 USD

2020-03-01 * "after"
  Assets:Cash     1 USD
  Assets:Broker  -1 USD
"#;
    let bin = common::rledger_binary();
    let f = write_fixture(TOTAL_COST);
    let path = f.path().to_str().unwrap();
    assert_windowed_reports_run(&bin, path, "2020-02-01", "total cost");
    let v = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "journal",
            "--from",
            "2020-02-01",
        ],
    );
    let contra: Vec<&str> = v
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|t| t["postings"].as_array().unwrap())
        .filter(|p| p["account"] == "Equity:Opening-Balances")
        .map(|p| p["amount"].as_str().unwrap())
        .collect();
    assert_eq!(contra, ["-99.99999999999999999999999999", "100"], "{v}");
}

/// #3260: a sale flagged `!` on the day of the `*` buy of its lot. The
/// window's clamp broke a day's ties by each entry's Display string, so the
/// sale (`!` sorts before `*`) was booked before the buy and the report
/// refused a ledger `check` and bean-check accept (`No matching lot`).
const SALE_FLAGGED_AHEAD_OF_ITS_BUY: &str = r#"
2020-01-01 open Assets:Broker "STRICT"
2020-01-01 open Assets:Cash
2020-01-01 open Income:Gains

2020-01-30 * "Buy"
  Assets:Broker  56 BOLT {143 USD}
  Assets:Cash  -8008 USD

2020-01-30 ! "Sell"
  Assets:Broker  -19 BOLT {} @ 150 USD
  Assets:Cash  2850 USD
  Income:Gains  -133 USD
"#;

/// #3260, the same with both flagged `*`: the narrations alone ("Apple"
/// before "Zebra") sorted the sale ahead of its buy.
const SALE_NARRATED_AHEAD_OF_ITS_BUY: &str = r#"
2020-01-01 open Assets:Broker "FIFO"
2020-01-01 open Assets:Cash
2020-01-01 open Income:Gains

2020-09-12 * "Zebra buy"
  Assets:Broker  6 BOLT {250 USD}
  Assets:Cash  -1500 USD

2020-09-12 * "Apple sell"
  Assets:Broker  -2 BOLT {} @ 260 USD
  Assets:Cash  520 USD
  Income:Gains
"#;

/// `balances` restricted to the accounts `pick` selects.
fn only(balances: &Balances, pick: impl Fn(&str) -> bool) -> Balances {
    balances
        .iter()
        .filter(|(account, _)| pick(account))
        .map(|(account, positions)| (account.clone(), positions.clone()))
        .collect()
}

/// `report <name> -f json --from <from>`'s account rows, as [`Balances`].
fn report_rows(bin: &PathBuf, path: &str, report: &str, from: &str) -> Balances {
    let v = json(bin, &["report", path, "-f", "json", report, "--from", from]);
    balances_from_rows(v["accounts"].as_array().unwrap(), "amount")
}

/// A day's transactions are booked in the order `check` books them (the
/// file's), whatever their flags and narrations, by every windowed report,
/// whether the window starts on that day or before it. The figures are
/// beancount 3.2.3's `clamp_opt(entries, <from>, …)`, realized, which keeps
/// the buy ahead of the sale.
#[test]
fn test_windowed_reports_keep_a_days_file_order() {
    let bin = common::rledger_binary();
    for (label, source, windows, want) in [
        (
            "sale flagged !",
            SALE_FLAGGED_AHEAD_OF_ITS_BUY,
            ["2020-01-28", "2020-01-30"],
            oracle(&[
                ("Assets:Broker", "BOLT {143 USD}", "37"),
                ("Assets:Cash", "USD", "-5158"),
                ("Income:Gains", "USD", "-133"),
            ]),
        ),
        (
            "sale narrated first",
            SALE_NARRATED_AHEAD_OF_ITS_BUY,
            ["2020-09-01", "2020-09-12"],
            oracle(&[
                ("Assets:Broker", "BOLT {250 USD}", "4"),
                ("Assets:Cash", "USD", "-980"),
                ("Income:Gains", "USD", "-20"),
            ]),
        ),
    ] {
        let f = write_fixture(source);
        let path = f.path().to_str().unwrap();
        for from in windows {
            let label = format!("{label}, --from {from}");
            assert_windowed_reports_run(&bin, path, from, &label);
            assert_eq!(
                nonzero(balances_report(&bin, f.path(), &["--from", from])),
                want,
                "{label}: balances",
            );
            assert_eq!(
                nonzero(report_rows(&bin, path, "balsheet", from)),
                only(&want, |a| a.starts_with("Assets:"))
                    .into_iter()
                    .chain([(
                        "Equity:Earnings:Current".to_string(),
                        at_cost(&want, |a| a.starts_with("Income:")),
                    )])
                    .collect(),
                "{label}: balsheet",
            );
            assert_eq!(
                nonzero(report_rows(&bin, path, "income", from)),
                only(&want, |a| a.starts_with("Income:")),
                "{label}: income",
            );
            // The journal lists the day as the file does.
            let v = json(
                &bin,
                &["report", path, "-f", "json", "journal", "--from", from],
            );
            let narrations: Vec<&str> = v
                .as_array()
                .unwrap()
                .iter()
                .map(|t| t["narration"].as_str().unwrap())
                .collect();
            let want_order: &[&str] = if source == SALE_FLAGGED_AHEAD_OF_ITS_BUY {
                &["Buy", "Sell"]
            } else {
                &["Zebra buy", "Apple sell"]
            };
            assert_eq!(narrations, want_order, "{label}: journal");
        }
    }
}

/// #3260's panic, minimized. `check_closing` rewrites the stream, and a
/// plugin's round trip drops booking's per-posting decisions. With the day
/// out of order the undecided sale opened a short, the undecided buy then
/// reduced it by more than it held, and `apply`'s rollback guard, which
/// counted a positive posting as a possible reduction only when booking had
/// recorded it as one, had opened no undo log: `report balances` panicked
/// (`rollback_needed() returned false`). Every windowed report now runs,
/// with beancount 3.2.3's `clamp_opt` figures.
#[test]
fn test_windowed_reports_run_after_a_plugin_rewrite() {
    const REWRITTEN: &str = r#"
plugin "beancount.plugins.check_closing"

2020-01-01 open Assets:Broker "STRICT"
2020-01-01 open Assets:Cash
2020-01-01 open Income:Gains

2020-01-30 * "Buy"
  Assets:Broker  56 BOLT {143 USD}
  Assets:Cash  -8008 USD

2020-01-30 ! "Sell"
  Assets:Broker  -19 BOLT {} @ 150 USD
  Assets:Cash  2850 USD
  Income:Gains  -133 USD

2020-02-01 * "Sell the rest"
  Assets:Broker  -37 BOLT {} @ 150 USD
    closing: TRUE
  Assets:Cash  5550 USD
  Income:Gains  -259 USD
"#;
    let bin = common::rledger_binary();
    let f = write_fixture(REWRITTEN);
    let path = f.path().to_str().unwrap();
    for from in ["2020-01-28", "2020-01-30"] {
        assert_windowed_reports_run(&bin, path, from, "check_closing");
        assert_eq!(
            nonzero(balances_report(&bin, f.path(), &["--from", from])),
            oracle(&[
                ("Assets:Cash", "USD", "392"),
                ("Income:Gains", "USD", "-392")
            ]),
            "--from {from}",
        );
    }
}
