//! BQL `PRINT` prints the entry stream the `FROM` clause gives (#2411), each
//! entry through the canonical formatter (#2426).
//!
//! It printed every directive of the ledger, whatever `OPEN ON` / `CLOSE` /
//! `CLEAR` said, through a formatter of its own that dropped costs, prices,
//! metadata and the booking method, and escaped nothing.
//!
//! Every expected text below is bean-query's (beanquery 0.2.0, beancount
//! 3.2.3) on the same ledger, byte for byte, except the column padding of the
//! `open`, `price` and `balance` lines: beancount's printer pads those to fixed
//! columns, and rledger prints them as `rledger format` writes them.

use std::path::Path;

use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::executor::SummaryAccounts;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:B USD,X "FIFO"
2024-01-01 open Assets:C USD
2024-01-01 open Assets:Old USD
2024-01-01 open Income:G USD
2024-01-01 open Expenses:Food USD
2024-01-01 commodity X
  name: "Ex"
2024-01-02 * "Broker" "buy \"quoted\"" #tag ^link
  key: "value"
  Assets:B  3 X {100 USD, "lot-a"}
    pmeta: 1
  Assets:C
2024-01-03 price X 110 USD
2024-01-03 price X 111 USD
2024-01-04 balance Assets:C  -300 USD
2024-01-05 note Assets:C "a note"
2024-01-06 close Assets:Old
2024-01-07 * "lunch"
  Expenses:Food  12.50 USD
  Assets:C
2024-01-08 balance Expenses:Food  12.50 USD
2024-02-01 * "sell"
  Assets:B  -1 X {} @ 120 USD
  Assets:C  120 USD
  Income:G
2024-02-03 price X 125 USD
2024-02-05 * "lunch2"
  Expenses:Food  7.25 USD
  Assets:C
2024-02-10 balance Expenses:Food  19.75 USD
"#;

/// `PRINT`.
const FULL: &str = r#"2024-01-01 open Assets:B USD,X "FIFO"
2024-01-01 open Assets:C USD
2024-01-01 open Assets:Old USD
2024-01-01 open Income:G USD
2024-01-01 open Expenses:Food USD

2024-01-01 commodity X
  name: "Ex"

2024-01-02 * "Broker" "buy \"quoted\"" #tag ^link
  key: "value"
  Assets:B     3 X {100 USD, 2024-01-02, "lot-a"}
    pmeta: 1
  Assets:C  -300 USD

2024-01-03 price X 110 USD
2024-01-03 price X 111 USD

2024-01-04 balance Assets:C -300 USD

2024-01-05 note Assets:C "a note"

2024-01-06 close Assets:Old

2024-01-07 * "lunch"
  Expenses:Food   12.50 USD
  Assets:C       -12.50 USD

2024-01-08 balance Expenses:Food 12.50 USD

2024-02-01 * "sell"
  Assets:B   -1 X {100 USD, 2024-01-02, "lot-a"} @ 120 USD
  Assets:C  120 USD
  Income:G  -20 USD

2024-02-03 price X 125 USD

2024-02-05 * "lunch2"
  Expenses:Food   7.25 USD
  Assets:C       -7.25 USD

2024-02-10 balance Expenses:Food 19.75 USD
"#;

/// `PRINT FROM OPEN ON 2024-02-01`.
const OPENED: &str = r#"2024-01-01 open Assets:B USD,X "FIFO"
2024-01-01 open Assets:C USD
2024-01-01 open Income:G USD
2024-01-01 open Expenses:Food USD

2024-01-03 price X 111 USD

2024-01-31 S "Opening balance for 'Assets:B' (Summarization)"
  Assets:B                    3 X {100 USD, 2024-01-02, "lot-a"}
  Equity:Opening-Balances  -300 USD

2024-01-31 S "Opening balance for 'Assets:C' (Summarization)"
  Assets:C                 -312.50 USD
  Equity:Opening-Balances   312.50 USD

2024-01-31 S "Opening balance for 'Equity:Earnings:Previous' (Summarization)"
  Equity:Earnings:Previous   12.50 USD
  Equity:Opening-Balances   -12.50 USD

2024-02-01 * "sell"
  Assets:B   -1 X {100 USD, 2024-01-02, "lot-a"} @ 120 USD
  Assets:C  120 USD
  Income:G  -20 USD

2024-02-03 price X 125 USD

2024-02-05 * "lunch2"
  Expenses:Food   7.25 USD
  Assets:C       -7.25 USD
"#;

/// `PRINT FROM CLOSE ON 2024-02-02 CLEAR`.
const CLOSED_CLEARED: &str = r#"2024-01-01 open Assets:B USD,X "FIFO"
2024-01-01 open Assets:C USD
2024-01-01 open Assets:Old USD
2024-01-01 open Income:G USD
2024-01-01 open Expenses:Food USD

2024-01-01 commodity X
  name: "Ex"

2024-01-02 * "Broker" "buy \"quoted\"" #tag ^link
  key: "value"
  Assets:B     3 X {100 USD, 2024-01-02, "lot-a"}
    pmeta: 1
  Assets:C  -300 USD

2024-01-03 price X 110 USD
2024-01-03 price X 111 USD

2024-01-04 balance Assets:C -300 USD

2024-01-05 note Assets:C "a note"

2024-01-06 close Assets:Old

2024-01-07 * "lunch"
  Expenses:Food   12.50 USD
  Assets:C       -12.50 USD

2024-01-08 balance Expenses:Food 12.50 USD

2024-02-01 * "sell"
  Assets:B   -1 X {100 USD, 2024-01-02, "lot-a"} @ 120 USD
  Assets:C  120 USD
  Income:G  -20 USD

2024-02-01 T "Transfer balance for 'Expenses:Food' (Transfer balance)"
  Expenses:Food            -12.50 USD
  Equity:Earnings:Current   12.50 USD

2024-02-01 T "Transfer balance for 'Income:G' (Transfer balance)"
  Income:G                  20 USD
  Equity:Earnings:Current  -20 USD
"#;

/// `PRINT FROM has_account('Assets:C')`.
const HAS_ACCOUNT: &str = r#"2024-01-01 open Assets:C USD

2024-01-02 * "Broker" "buy \"quoted\"" #tag ^link
  key: "value"
  Assets:B     3 X {100 USD, 2024-01-02, "lot-a"}
    pmeta: 1
  Assets:C  -300 USD

2024-01-04 balance Assets:C -300 USD

2024-01-05 note Assets:C "a note"

2024-01-07 * "lunch"
  Expenses:Food   12.50 USD
  Assets:C       -12.50 USD

2024-02-01 * "sell"
  Assets:B   -1 X {100 USD, 2024-01-02, "lot-a"} @ 120 USD
  Assets:C  120 USD
  Income:G  -20 USD

2024-02-05 * "lunch2"
  Expenses:Food   7.25 USD
  Assets:C       -7.25 USD
"#;

fn load(source: &str) -> rustledger_loader::Ledger {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", source);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new("main.beancount"))
        .expect("loads");
    process(raw, &LoadOptions::default()).expect("processes")
}

/// The PRINT rows concatenated, as the CLI writes them.
fn print(query: &str) -> String {
    let ledger = load(LEDGER);
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor.set_account_types(ledger.options.to_account_types());
    executor.set_booking_method(ledger.booking_method);
    executor.set_summary_accounts(SummaryAccounts::from_options(&ledger.options));
    let result = executor
        .execute(&parse(query).expect("parses"))
        .unwrap_or_else(|e| panic!("{query}: {e}"));
    assert_eq!(result.columns, ["directive"]);
    result
        .rows
        .iter()
        .map(|row| match row.as_slice() {
            [Value::String(text)] => text.as_str(),
            other => panic!("{query}: {other:?}"),
        })
        .collect()
}

/// Costs with their booked date and label, the price annotation, transaction,
/// posting and commodity metadata, the booking method, an escaped narration,
/// and every directive type, separated as beancount's printer separates them.
#[test]
fn print_renders_entries_through_the_canonical_formatter() {
    assert_eq!(print("PRINT"), FULL);
}

/// `OPEN ON`: the `open`s still active (not `Assets:Old`), the last price of
/// each pair, the summaries, then the entries from the date on, without the
/// `balance` on `Expenses:Food`, which the summary cleared.
#[test]
fn print_from_open_on_prints_the_summarized_stream() {
    assert_eq!(print("PRINT FROM OPEN ON 2024-02-01"), OPENED);
}

/// `CLOSE ON` truncates; `CLEAR` appends the transfers.
#[test]
fn print_from_close_on_and_clear_prints_the_truncated_stream() {
    assert_eq!(
        print("PRINT FROM CLOSE ON 2024-02-02 CLEAR"),
        CLOSED_CLEARED
    );
}

/// The filter reads every entry as beanquery's `entries` table does:
/// `has_account()` keeps the `open`, `balance` and `note` that name the
/// account, and `narration` is NULL on them.
#[test]
fn print_filters_every_entry_type() {
    assert_eq!(print("PRINT FROM has_account('Assets:C')"), HAS_ACCOUNT);
    let lunches = print("PRINT FROM narration ~ 'lunch'");
    assert!(lunches.starts_with("\n2024-01-07 * \"lunch\""), "{lunches}");
    assert_eq!(lunches.matches(" * ").count(), 2, "{lunches}");
    assert_eq!(
        print("PRINT FROM type = 'price' AND date < 2024-02-01"),
        "2024-01-03 price X 110 USD\n2024-01-03 price X 111 USD\n"
    );
    // A filter and OPEN ON together: the filter runs on the summarized stream.
    assert!(
        print("PRINT FROM narration ~ 'Summarization' OPEN ON 2024-02-01")
            .contains("Opening balance for 'Assets:B'")
    );
}

/// The printed ledger loads back to the same ledger.
#[test]
fn printed_text_loads_back_clean() {
    let printed = load(&print("PRINT"));
    assert!(printed.errors.is_empty(), "{:?}", printed.errors);
    assert_eq!(printed.directives.len(), load(LEDGER).directives.len());
}

/// `has_account()` on `#entries` is the same predicate PRINT filters with:
/// beanquery's `regex ~? any(accounts)`. It was an unknown function there.
#[test]
fn has_account_reads_the_accounts_of_an_entries_row() {
    let ledger = load(LEDGER);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    let result = executor
        .execute(&parse("SELECT type FROM #entries WHERE has_account('Assets:C')").expect("parses"))
        .expect("runs");
    let types: Vec<String> = result
        .rows
        .iter()
        .map(|row| match &row[0] {
            Value::String(s) => s.clone(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        types,
        [
            "open",
            "transaction",
            "balance",
            "note",
            "transaction",
            "transaction",
            "transaction"
        ]
    );
}

/// Each printed entry is already in `rledger format`'s canonical form: PRINT
/// renders through `canonicalize_directives`, the one function that turns a
/// typed directive into that form. Rendering with `rustledger_core::format`
/// directly printed its intermediate text instead (`price X  110 USD`, which
/// `rledger format` rewrites to `price X 110 USD`).
///
/// Entry by entry, because `rledger format` aligns the postings of a whole
/// file and PRINT, like bean-query, aligns each entry on its own.
#[test]
fn every_printed_entry_is_in_rledger_formats_canonical_form() {
    let ledger = load(LEDGER);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor.set_account_types(ledger.options.to_account_types());
    executor.set_booking_method(ledger.booking_method);
    executor.set_summary_accounts(SummaryAccounts::from_options(&ledger.options));
    for query in [
        "PRINT",
        "PRINT FROM OPEN ON 2024-02-01",
        "PRINT FROM CLOSE ON 2024-02-02 CLEAR",
    ] {
        let result = executor
            .execute(&parse(query).expect("parses"))
            .expect("runs");
        assert!(result.rows.len() > 5, "{query}: {} rows", result.rows.len());
        for row in &result.rows {
            let [Value::String(text)] = row.as_slice() else {
                panic!("{query}: {row:?}");
            };
            let entry = text.trim_start_matches('\n');
            assert_eq!(
                rustledger_parser::format::format_source(entry),
                entry,
                "{query}: not in canonical form",
            );
        }
    }
}

/// Metadata keys come out in the order the file wrote them, on an entry and
/// on a posting, as bean-query 0.2.0 prints them (#3232; this expected text
/// is its output on the same ledger). They were sorted by key.
#[test]
fn test_print_writes_metadata_in_source_order() {
    let ledger = load(
        "2024-01-01 open Assets:A\n  zz: \"1\"\n  aa: \"2\"\n\
         2024-01-01 open Assets:B\n\
         2024-01-02 * \"x\"\n  zz: \"1\"\n  aa: \"2\"\n  \
         Assets:A  1 USD\n    pz: 1\n    pa: 2\n  Assets:B  -1 USD\n",
    );
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    let result = executor
        .execute(&parse("PRINT").expect("parses"))
        .expect("runs");
    let printed: String = result
        .rows
        .iter()
        .map(|row| match row.as_slice() {
            [Value::String(text)] => text.as_str(),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        printed,
        "2024-01-01 open Assets:A\n  zz: \"1\"\n  aa: \"2\"\n\
         2024-01-01 open Assets:B\n\
         \n2024-01-02 * \"x\"\n  zz: \"1\"\n  aa: \"2\"\n  \
         Assets:A   1 USD\n    pz: 1\n    pa: 2\n  Assets:B  -1 USD\n"
    );
}

/// A lot whose units and cost carry 31 places between them leaves an exact
/// `CLOSE` residual of `-2.4150E-27 GBP`. Its `Decimal` was padded to that
/// scale, past the 28 a `Decimal` may carry, and `PRINT` panicked displaying
/// it (`CapacityError: insufficient capacity`); so did `PRINT FROM OPEN ON`.
/// The residual is read at 28 places.
#[test]
fn test_print_from_close_on_a_residual_past_28_places() {
    let ledger = load(
        "2018-01-01 open Assets:P\n\
         2018-01-01 open Equity:O\n\
         2018-01-01 * \"x\"\n  Assets:P  11.7230 N {{25.61 GBP}}\n  Equity:O\n",
    );
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let run = |query: &str| {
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
            .map(|row| match row.as_slice() {
                [Value::String(text)] => text.clone(),
                other => panic!("{query}: {other:?}"),
            })
            .collect::<String>()
    };
    let closed = run("PRINT FROM CLOSE ON 2018-01-02");
    assert!(
        closed.contains(
            "2018-01-01 C \"Conversion for (-25.61 GBP, 11.7230 N {2.184594387102277573999829395 GBP, 2018-01-01})\"\n"
        ),
        "{closed}"
    );
    assert!(
        closed
            .contains("Equity:Conversions:Current  0.0000000000000000000000000024 GBP @ 0 NOTHING"),
        "{closed}"
    );
    let opened = run("PRINT FROM OPEN ON 2018-01-02");
    assert!(opened.contains("Equity:Opening-Balances"), "{opened}");
}

/// The PRINT rows of `ledger`, concatenated.
fn print_ledger(ledger: &rustledger_loader::Ledger) -> String {
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    let result = executor
        .execute(&parse("PRINT").expect("parses"))
        .expect("runs");
    result
        .rows
        .iter()
        .map(|row| match row.as_slice() {
            [Value::String(text)] => text.clone(),
            other => panic!("{other:?}"),
        })
        .collect()
}

/// A one-letter currency is beancount's lone capital, a token only before a
/// space, a tab or a `\n`: glued to the `,` or `}` after it, it is an invalid
/// token (`G,`, `G}`). The typed-directive printer wrote `{1 G, 2024-01-01}`
/// and `open A G,H`, the canonical formatter's reparse failed, and `PRINT`
/// errored on a valid ledger ("invalid token 'G,'"). Every cost shape, a
/// price and an open's currency list now print with a blank after the
/// currency, and the printed text loads back to a ledger that prints the
/// same.
///
/// Stricter than bean-query 0.2.0 (beancount 3.2.3), which prints
/// `{1 G, 2024-01-02}` and `G,H`, text its own bean-check rejects.
#[test]
fn test_print_one_letter_currency_reads_back() {
    let ledger = load(
        "2024-01-01 open Assets:Broker\n\
         2024-01-01 open Assets:Cash G , H\n\
         2024-01-01 commodity G\n\
         2024-01-02 * \"buy\"\n  \
         Assets:Broker  1 X {1 G }\n  \
         Assets:Broker  1 X {1 G , 2024-01-01}\n  \
         Assets:Broker  1 X {1 G , \"label\"}\n  \
         Assets:Broker  1 X {{1 G }}\n  \
         Assets:Broker  1 X {1 # 2 G }\n  \
         Assets:Broker  1 Y @ 1 G\n  \
         Assets:Cash   -8 G\n",
    );
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let printed = print_ledger(&ledger);
    assert_eq!(
        printed,
        "2024-01-01 open Assets:Broker\n\
         2024-01-01 open Assets:Cash G ,H\n\
         \n2024-01-01 commodity G\n\
         \n2024-01-02 * \"buy\"\n  \
         Assets:Broker   1 X {1 G , 2024-01-02}\n  \
         Assets:Broker   1 X {1 G , 2024-01-01}\n  \
         Assets:Broker   1 X {1 G , 2024-01-02, \"label\"}\n  \
         Assets:Broker   1 X {1 G , 2024-01-02}\n  \
         Assets:Broker   1 X {3 G , 2024-01-02}\n  \
         Assets:Broker   1 Y @ 1 G\n  \
         Assets:Cash    -8 G\n"
    );
    let reloaded = load(&printed);
    assert!(reloaded.errors.is_empty(), "{:?}", reloaded.errors);
    assert_eq!(print_ledger(&reloaded), printed);
}

/// A booked `{{total}}` lot whose total does not divide evenly by its units
/// printed as its rounded per-unit cost: `3 ABC {{100 EUR}}` became
/// `{33.33333333333333333333333333 EUR, …}`, which read back weighs
/// `99.99999999999999999999999999 EUR` and fails `check` (`E3001 … residual
/// -1E-26 EUR`) where the printed ledger passed (#3462). Such a lot (bought at
/// a total, a cost solved from the residual, a compound cost, a sale that
/// takes the lot whole) now prints as its total, which books the same lot.
/// A lot that divides evenly prints per-unit as beancount prints it, and so
/// does a sale's rounded share of a lot, the form that names its lot.
///
/// Stricter than bean-query 0.2.0 (beancount 3.2.3), which prints the
/// per-unit form for every booked lot; bean-check rejects the uneven
/// purchases with whole-number amounts in the first place.
#[test]
fn test_print_uneven_total_cost_reads_back() {
    let opens = "2023-01-01 open Assets:A \"FIFO\"\n\
                 2023-01-01 open Assets:Avg \"AVERAGE\"\n\
                 2023-01-01 open Assets:Cash\n\
                 2023-01-01 open Income:Gains\n";
    let ledger = load(&format!(
        "{opens}\
         2023-01-02 * \"uneven\"\n  Assets:A  3 ABC {{{{100 EUR}}}}\n  Assets:Cash  -100 EUR\n\
         2023-01-03 * \"even\"\n  Assets:A  4 DEF {{{{100 EUR, \"lot\"}}}}\n  Assets:Cash  -100 EUR\n\
         2023-01-04 * \"solved\"\n  Assets:A  3 Y {{EUR}}\n  Assets:Cash  -10 EUR\n\
         2023-01-05 * \"compound\"\n  Assets:A  17.125 ACME {{286.04 # 2.75 EUR}}\n  Assets:Cash\n\
         2023-01-06 * \"averaged\"\n  Assets:Avg  3 W {{{{100 EUR}}}}\n  Assets:Cash  -100 EUR\n\
         2023-02-01 * \"share\"\n  Assets:A  -1 ABC {{}}\n  Assets:Cash  40 EUR\n  Income:Gains\n\
         2023-02-02 * \"whole\"\n  Assets:A  -3 Y {{}}\n  Assets:Cash  12 EUR\n  Income:Gains\n\
         2023-02-03 * \"average sale\"\n  Assets:Avg  -2 W {{}}\n  Assets:Cash  70 EUR\n  Income:Gains\n"
    ));
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let printed = print_ledger(&ledger);
    let costs: Vec<&str> = printed
        .lines()
        .filter(|line| line.contains('{'))
        .map(str::trim)
        .collect();
    assert_eq!(
        costs,
        [
            "Assets:A        3 ABC {{100 EUR, 2023-01-02}}",
            "Assets:A        4 DEF {25 EUR, 2023-01-03, \"lot\"}",
            "Assets:A       3 Y {{10 EUR, 2023-01-04}}",
            "Assets:A          17.125 ACME {{4901.18500 EUR, 2023-01-05}}",
            "Assets:Avg      3 W {{100 EUR, 2023-01-06}}",
            "Assets:A                                -1 ABC {33.33333333333333333333333333 EUR, 2023-01-02}",
            "Assets:A      -3 Y {{10 EUR, 2023-01-04}}",
            "Assets:Avg                              -2 W {33.33333333333333333333333333 EUR}",
        ]
    );

    let reloaded = load(&printed);
    assert!(reloaded.errors.is_empty(), "{:?}", reloaded.errors);
    assert_eq!(print_ledger(&reloaded), printed);

    // The same lots: every posting's per-unit cost, and every purchase's
    // total. (A share's printed per-unit weighs `per_unit × units`, which
    // is within the tolerance of the share it was booked at, not equal.)
    let lots = |ledger: &rustledger_loader::Ledger| -> Vec<(String, String, Option<String>)> {
        ledger
            .directives
            .iter()
            .filter_map(|d| match &d.value {
                rustledger_core::Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .flat_map(|t| t.postings.iter().map(|p| &p.value))
            .filter_map(|p| {
                let units = p.amount()?.number;
                let number = p.cost.as_ref()?.number.as_ref()?;
                let total = (units > rust_decimal::Decimal::ZERO)
                    .then(|| number.total_for(units).map(|t| t.normalize().to_string()))
                    .flatten();
                Some((
                    format!("{} {units}", p.account),
                    number.per_unit()?.normalize().to_string(),
                    total,
                ))
            })
            .collect()
    };
    assert_eq!(lots(&reloaded), lots(&ledger));
}

/// A `custom` directive's string values are escape-decoded on read (as
/// beancount 3.2.3 does), so `PRINT` re-escapes them and the printed text
/// reads back to the same values. They were read with the backslashes kept,
/// and `PRINT` doubled them: `"a\tb"` printed as `"a\\tb"`.
///
/// Stricter than bean-query 0.2.0, which prints the decoded values raw
/// (`"q"q"`, a real tab and newline inside the quotes), text that does not
/// read back to the same directive.
#[test]
fn test_print_custom_string_escapes_read_back() {
    let ledger = load(r#"2024-01-01 custom "x" "a\tb\nc" "q\"q" "b\\s" "end\\" "plain""#);
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let custom_values = |ledger: &rustledger_loader::Ledger| {
        ledger
            .directives
            .iter()
            .find_map(|d| match &d.value {
                rustledger_core::Directive::Custom(c) => Some(c.values.clone()),
                _ => None,
            })
            .expect("a custom directive")
    };
    let values = custom_values(&ledger);
    assert_eq!(
        values,
        ["a\tb\nc", "q\"q", "b\\s", "end\\", "plain"]
            .map(|s| rustledger_core::MetaValue::String(s.to_string()))
    );
    let printed = print_ledger(&ledger);
    assert_eq!(
        printed,
        "2024-01-01 custom \"x\" \"a\\tb\\nc\" \"q\\\"q\" \"b\\\\s\" \"end\\\\\" \"plain\"\n"
    );
    let reloaded = load(&printed);
    assert!(reloaded.errors.is_empty(), "{:?}", reloaded.errors);
    assert_eq!(custom_values(&reloaded), values);
    assert_eq!(print_ledger(&reloaded), printed);
}
