//! Every surface that lists or counts a ledger's currencies agrees with the
//! canonical walk (#3559).
//!
//! #3547 moved `rledger report commodities` and `report stats` onto
//! `rustledger_core::LedgerCurrencies` (over `visit_currencies`). Two more
//! surfaces walked currencies their own way and missed costs, prices, account
//! constraints, metadata and `custom` values:
//!
//! - the WASM `getCurrencies()` export, which the MCP server's
//!   `list_commodities` and `ledger_stats` answer from, must list exactly what
//!   `rledger report commodities` lists;
//! - the WASM editor hover's "Used in" count must be the LSP hover's (both
//!   now `ParseResult::currency_usage_count`).
//!
//! The fixture carries a currency at every position `visit_currencies` walks.

use clap::Parser;
use lsp_types::{
    HoverContents, HoverParams, Position, TextDocumentIdentifier, TextDocumentPositionParams,
};
use rustledger_lsp::handlers::utils::{LineIndex, PositionEncoding};
use std::collections::BTreeMap;

/// One currency at each position `visit_currencies` walks, with a declared
/// currency that is used (USD) and one that is not (UNUSED). The same ledger
/// as `rustledger/tests/report_commodities_test.rs`'s `EVERY_POSITION`, plus a
/// currency in a `commodity` directive's metadata (META, a use, not a
/// declaration).
const EVERY_POSITION: &str = r#"2024-01-01 commodity USD
  alias: META
2024-01-01 commodity UNUSED
2024-01-01 open Assets:Broker STOCK,CONSTR
  limit: 5 OPENMETA
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Fees
2024-01-02 * "buy"
  fee: 1 TXNMETA
  Assets:Broker  1 STOCK {10 CAD}
    lot-note: 2 POSTMETA
  Assets:Cash   -7 USD @@ 10 CAD
2024-01-03 * "fee"
  Expenses:Fees  1 EUR @ 1.1 USD
  Assets:Cash   -1.1 USD
2024-01-04 balance Assets:Cash -8.1 USD
2024-01-05 price STOCK 11 GBP
2024-01-06 price CHF 1.1 USD
2024-01-07 note Assets:Cash "rate"
  rate: AUD
2024-01-08 custom "budget" Assets:Cash "monthly" 100 JPY
"#;

/// Every currency of [`EVERY_POSITION`], sorted.
const EXPECTED: &[&str] = &[
    "AUD", "CAD", "CHF", "CONSTR", "EUR", "GBP", "JPY", "META", "OPENMETA", "POSTMETA", "STOCK",
    "TXNMETA", "UNUSED", "USD",
];

/// `rledger report commodities --format json`, run in-process through the
/// library entry point the binary runs.
fn cli_commodities(source: &str) -> Vec<String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(&path, source).expect("write ledger");
    let args = rustledger::cmd::report_cmd::Args::parse_from([
        "report".as_ref(),
        "--no-cache".as_ref(),
        "--format".as_ref(),
        "json".as_ref(),
        path.as_os_str(),
        "commodities".as_ref(),
    ]);
    let mut out = Vec::new();
    let mut warnings = rustledger::cmd::report_cmd::DiagnosticsToWriter(Vec::new());
    let mut err = Vec::new();
    rustledger::cmd::report_cmd::run_with_writer(
        &path,
        args.report.as_ref().expect("a report"),
        false,
        true,
        &rustledger::cmd::report_cmd::OutputFormat::Json,
        &mut out,
        &mut warnings,
        &mut err,
    )
    .expect("rledger report commodities");
    serde_json::from_slice(&out).expect("report commodities JSON")
}

#[test]
fn test_wasm_get_currencies_matches_report_commodities() {
    let cli = cli_commodities(EVERY_POSITION);
    assert_eq!(cli, EXPECTED, "`rledger report commodities`");

    let parsed = rustledger_wasm::surface_probe::parsed_ledger_currencies(EVERY_POSITION);
    assert_eq!(
        parsed, cli,
        "ParsedLedger.getCurrencies vs `report commodities`"
    );

    let files = [("main.beancount".to_owned(), EVERY_POSITION.to_owned())];
    let ledger = rustledger_wasm::surface_probe::ledger_currencies(files, "main.beancount")
        .expect("Ledger.fromFiles");
    assert_eq!(ledger, cli, "Ledger.getCurrencies vs `report commodities`");
}

/// The number a hover's `**Used in:** N ...` line states.
fn used_in(markdown: &str) -> usize {
    let rest = markdown
        .split("**Used in:** ")
        .nth(1)
        .unwrap_or_else(|| panic!("no usage count in {markdown:?}"));
    rest.split_whitespace()
        .next()
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("no usage count in {markdown:?}"))
}

/// The LSP hover markdown at `(line, character)`.
fn lsp_hover(
    source: &str,
    parse_result: &rustledger_parser::ParseResult,
    line: u32,
    character: u32,
) -> Option<String> {
    let params = HoverParams {
        text_document_position_params: TextDocumentPositionParams {
            text_document: TextDocumentIdentifier {
                uri: "file:///ledger.beancount".parse().expect("uri"),
            },
            position: Position::new(line, character),
        },
        work_done_progress_params: Default::default(),
    };
    let hover = rustledger_lsp::handlers::hover::handle_hover(
        &params,
        source,
        parse_result,
        None,
        PositionEncoding::Utf16,
    )?;
    match hover.contents {
        HoverContents::Markup(markup) => Some(markup.value),
        other => panic!("unexpected hover contents {other:?}"),
    }
}

#[test]
fn test_wasm_hover_currency_count_matches_lsp() {
    let parse_result = rustledger_parser::parse(EVERY_POSITION);
    assert!(parse_result.errors.is_empty(), "{:?}", parse_result.errors);
    let line_index = LineIndex::new(EVERY_POSITION, PositionEncoding::Utf16);

    // Hover each currency at every one of its occurrences.
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for occurrence in &parse_result.currency_occurrences {
        let currency = occurrence.value.to_string();
        let (line, character) = line_index.offset_to_position(occurrence.span.start());
        let lsp = lsp_hover(EVERY_POSITION, &parse_result, line, character)
            .unwrap_or_else(|| panic!("LSP: no hover on {currency} at {line}:{character}"));
        let wasm = rustledger_wasm::surface_probe::hover(EVERY_POSITION, line, character)
            .unwrap_or_else(|| panic!("WASM: no hover on {currency} at {line}:{character}"));
        assert!(lsp.contains(&format!("`{currency}`")), "LSP hover: {lsp}");
        assert!(
            wasm.contains(&format!("`{currency}`")),
            "WASM hover: {wasm}"
        );
        assert_eq!(
            used_in(&wasm),
            used_in(&lsp),
            "{currency} at {line}:{character}: WASM hover {wasm:?} vs LSP hover {lsp:?}"
        );
        counts.insert(currency, used_in(&lsp));
    }

    // Every currency was hovered, and the count is the exhaustive one: USD is
    // used in two prices, two units and a balance (its declaration does not
    // count); STOCK in a constraint, units and a `price` directive; CAD in a
    // cost and a total price; UNUSED nowhere; the rest once each.
    let expected: BTreeMap<String, usize> = EXPECTED
        .iter()
        .map(|c| {
            let n = match *c {
                "USD" => 5,
                "STOCK" => 3,
                "CAD" => 2,
                "UNUSED" => 0,
                _ => 1,
            };
            ((*c).to_owned(), n)
        })
        .collect();
    assert_eq!(counts, expected);
}
