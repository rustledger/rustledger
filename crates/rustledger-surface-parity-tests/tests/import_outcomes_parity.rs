//! Drift guard: `rledger extract` and the WIT component's
//! `importer.extract-outcomes` report the same row outcomes (#3398).
//!
//! The same statement and the same `importers.toml` entry go through both
//! surfaces, each called natively as Rust: `extract` with a diagnostics sink
//! (what `ag-rledger` receives, one record per row) and the component's
//! export body. Every importer diagnostic must agree exactly: its code, the
//! physical line of the row it is about, and its message. The component's
//! plain `extract` warnings must carry the same codes and lines.

use clap::Parser;
use rustledger::cmd::extract_cmd;
use rustledger::cmd::report_cmd::CollectedDiagnostics;
use rustledger_ffi_component::surface_probe::{self, SourceRef};

/// One diagnostic as both surfaces can say it: code, line, message.
type Outcome = (String, Option<u32>, String);

/// `rledger extract <file> --config <config> --importer <importer>`, with the
/// importer's own diagnostics as `ag-rledger` receives them (records
/// whose code is an import code; the command's other warnings are not the
/// importer's).
fn cli(file: &std::path::Path, config: &std::path::Path, importer: &str) -> Vec<Outcome> {
    let args = extract_cmd::Args::parse_from([
        "extract".as_ref(),
        file.as_os_str(),
        "--config".as_ref(),
        config.as_os_str(),
        "--importer".as_ref(),
        importer.as_ref(),
    ]);
    let mut out = Vec::new();
    let mut err = Vec::new();
    let mut sink = CollectedDiagnostics::default();
    extract_cmd::run_with_writer(&args, file, &mut out, Some(&mut sink), &mut err)
        .unwrap_or_else(|e| panic!("rledger extract: {e:#}\n{}", String::from_utf8_lossy(&err)));
    sink.0
        .into_iter()
        .filter(|d| {
            d.code
                .as_deref()
                .and_then(rustledger_importer::ImportCode::from_code)
                .is_some()
        })
        .map(|d| {
            if d.line.is_some() {
                assert_eq!(d.file.as_deref(), Some(file.to_str().unwrap()), "{d:?}");
            }
            (
                d.code.unwrap(),
                d.line.map(|l| u32::try_from(l).unwrap()),
                d.message,
            )
        })
        .collect()
}

/// The component's `extract-outcomes`, as the same triples, plus the same
/// for its plain `extract` warnings.
fn component(filename: &str, content: &str, entry: &str) -> (Vec<Outcome>, Vec<Outcome>) {
    let outcomes =
        surface_probe::import_extract_outcomes(filename, content.as_bytes(), entry).unwrap();
    let detailed = outcomes
        .diagnostics
        .into_iter()
        .map(|d| {
            let line = match &d.source {
                Some(SourceRef::Row(r)) => r.line,
                _ => None,
            };
            (d.code, line, d.message)
        })
        .collect();
    let plain = surface_probe::import_extract(filename, content.as_bytes(), entry)
        .unwrap()
        .warnings
        .into_iter()
        .map(|w| {
            (
                w.code.expect("an import warning has a code"),
                w.line,
                w.message,
            )
        })
        .collect();
    (detailed, plain)
}

/// CLI records and component diagnostics agree, as a multiset: the CLI
/// groups a reason's rows together for its summary line, the component
/// keeps the importer's order.
fn assert_same(mut cli: Vec<Outcome>, mut component: Vec<Outcome>, what: &str) {
    cli.sort();
    component.sort();
    assert_eq!(cli, component, "{what}");
}

#[test]
fn extract_row_outcomes_agree_across_cli_and_component() {
    let csv = "\
Date,Description,Amount
2024-01-02,Coffee,-4.50
2024-01-03,Waived,0.00
,Total,-4.50
bad,Tea,-2.00
2024-01-04,Short
2024-01-05,\"two
lines\",-1
2024-01-06,Refund,0
";
    let ofx = "OFXHEADER:100\n<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS><CURDEF>USD<BANKTRANLIST>\n\
        <STMTTRN><DTPOSTED>20240102<TRNAMT>-4.50<FITID>A1<NAME>SHOP</STMTTRN>\n\
        <STMTTRN><DTPOSTED>2024<TRNAMT>-1<FITID>B2<NAME>BAD DATE</STMTTRN>\n\
        <STMTTRN><DTPOSTED>20240103<TRNAMT>x<NAME>BAD AMOUNT</STMTTRN>\n\
        </BANKTRANLIST><LEDGERBAL><DTASOF>20240131</LEDGERBAL></STMTRS></STMTTRNRS>\n\
        </BANKMSGSRSV1></OFX>\n";
    let csv_entry = "name = \"bank\"\naccount = \"Assets:Bank\"\ncurrency = \"USD\"\n\
                     date_column = \"Date\"\nnarration_column = \"Description\"\n\
                     amount_column = \"Amount\"\n";
    let ofx_entry =
        "name = \"bank-ofx\"\ntype = \"ofx\"\naccount = \"Assets:Bank\"\ncurrency = \"USD\"\n";

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let config = dir.join("importers.toml");
    std::fs::write(
        &config,
        format!("[[importers]]\n{csv_entry}\n[[importers]]\n{ofx_entry}"),
    )
    .unwrap();

    for (name, content, importer, entry) in [
        ("bank.csv", csv, "bank", csv_entry),
        ("bank.ofx", ofx, "bank-ofx", ofx_entry),
    ] {
        let file = dir.join(name);
        std::fs::write(&file, content).unwrap();
        let from_cli = cli(&file, &config, importer);
        let (detailed, plain) = component(name, content, entry);
        assert!(
            from_cli.len() >= 3,
            "{name}: the fixture exercises several codes: {from_cli:?}"
        );
        assert_same(
            from_cli.clone(),
            detailed,
            &format!("{name}: extract-outcomes"),
        );
        assert_same(from_cli, plain, &format!("{name}: extract warnings"));
    }
}
