//! `rledger report` writes stdout through a buffer (it was one `write` syscall
//! per line, a near-fixed ~20 ms of `report balances`). The buffer must not
//! change a byte: every report the terminal writes is compared with what
//! `run_with_writer`, which writes into memory unbuffered, renders for the
//! same arguments, on a ledger whose reports are several times the buffer.

mod common;

use std::io::{Read, Write};
use std::process::{Command, Stdio};

use clap::Parser;
use rustledger::cmd::report_cmd::{Args, CollectedDiagnostics, run_with_writer};

/// Accounts in the fixture: enough that every report below is larger than
/// the 64 KB buffer, so it is flushed mid-report as well as at the end.
const ACCOUNTS: usize = 800;

fn ledger() -> String {
    let mut s = String::from(
        "option \"operating_currency\" \"USD\"\n\
         2024-01-01 open Equity:Opening\n\
         2024-01-01 commodity HOOL\n\
         2024-01-02 price HOOL 150.00 USD\n",
    );
    for i in 0..ACCOUNTS {
        s.push_str(&format!(
            "2024-01-01 open Assets:Bank:Checking-Account-At-A-Bank-With-A-Long-Name:A{i:04}\n\
             2024-01-01 open Assets:Broker:Brokerage-Account-At-A-Broker-With-A-Long-Name:B{i:04}\n\
             2024-01-01 open Income:Employer:Salary-From-An-Employer-With-A-Long-Name-And-Title:J{i:04}\n\
             2024-01-03 * \"salary {i}\"\n  Assets:Bank:Checking-Account-At-A-Bank-With-A-Long-Name:A{i:04}  {i}.25 USD\n  Income:Employer:Salary-From-An-Employer-With-A-Long-Name-And-Title:J{i:04}\n\
             2024-01-04 * \"buy {i}\"\n  Assets:Broker:Brokerage-Account-At-A-Broker-With-A-Long-Name:B{i:04}  2 HOOL {{150.00 USD}}\n  Equity:Opening\n"
        ));
    }
    s
}

fn fixture() -> tempfile::NamedTempFile {
    let mut f = tempfile::Builder::new()
        .prefix("report-buffered-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(ledger().as_bytes()).expect("write fixture");
    f
}

/// What the library renders for `report <args>`, written into memory.
fn in_memory(args: &[&str]) -> Vec<u8> {
    let parsed = Args::try_parse_from(std::iter::once("report").chain(args.iter().copied()))
        .unwrap_or_else(|e| panic!("parse {args:?}: {e}"));
    let mut out = Vec::new();
    run_with_writer(
        parsed.file.as_ref().expect("file"),
        parsed.report.as_ref().expect("report"),
        false,
        true,
        &parsed.format.unwrap_or_default(),
        &mut out,
        &mut CollectedDiagnostics::default(),
        &mut std::io::sink(),
    )
    .unwrap_or_else(|e| panic!("report {args:?}: {e:#}"));
    out
}

#[test]
fn test_report_buffered_stdout_is_byte_identical_to_unbuffered_render() {
    let bin = common::rledger_binary();
    let f = fixture();
    let path = f.path().to_str().unwrap();

    // Every report the issue measured, in text; the buffer is the same for
    // every format, so CSV and JSON are covered once, on `balances`.
    let cases = [
        ("balances", "text"),
        ("balances", "csv"),
        ("balances", "json"),
        ("balsheet", "text"),
        ("income", "text"),
        ("holdings", "text"),
        ("journal", "text"),
        ("register", "text"),
    ];
    for (report, format) in cases {
        let args = [path, report, "-f", format, "--no-cache"];
        let expected = in_memory(&args);
        let out = Command::new(&bin)
            .arg("report")
            .args(args)
            .arg("--no-pager")
            .output()
            .expect("run rledger");
        assert!(
            out.status.success(),
            "report {report} -f {format}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            out.stderr.is_empty(),
            "report {report} -f {format} wrote to stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        // Bigger than the buffer, so this is the flush-mid-report case.
        assert!(
            expected.len() > 64 * 1024,
            "report {report} -f {format} is only {} bytes",
            expected.len()
        );
        assert!(
            out.stdout == expected,
            "report {report} -f {format}: stdout differs from the unbuffered render"
        );
    }
}

#[test]
fn test_report_buffered_stdout_closed_early_exits_zero_silently() {
    let bin = common::rledger_binary();
    let f = fixture();
    let mut child = Command::new(&bin)
        .args([
            "report",
            f.path().to_str().unwrap(),
            "balances",
            "--no-cache",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn rledger");
    // Read the start of the report, then close the pipe, as `| head` does.
    let mut start = [0u8; 16];
    child
        .stdout
        .take()
        .expect("stdout")
        .read_exact(&mut start)
        .expect("read the report's start");
    assert_eq!(&start, b"Account Balances");
    let out = child.wait_with_output().expect("wait for rledger");
    assert!(out.status.success(), "exit {:?}", out.status);
    assert!(
        out.stderr.is_empty(),
        "a closed stdout is not an error: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}
