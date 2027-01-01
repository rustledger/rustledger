//! `rledger lint time-order` — report same-day transactions on one account
//! whose booking order contradicts their `time` metadata (#3472).
//!
//! The convention: a transaction's `time` metadata is an RFC 3339 instant
//! with the offset its source gave (`"2024-01-15T09:31:07+01:00"`). Booking
//! order decides which lots a reduction takes, so rledger never reorders by
//! `time`: booking order (date, then file rank, then position) stays the
//! order. This lint is the opt-in help for someone who wants the files to
//! agree with the clock; it changes nothing.
//!
//! Two transactions are compared when they have the same date and share an
//! account, and both have a valid `time`. The lint reports a transaction
//! whose instant is earlier than that of a transaction before it in booking
//! order. Offsets count: `10:00+02:00` is 08:00Z, before `09:30+01:00`,
//! which is 08:30Z. Equal instants are not an
//! inversion. A transaction with no `time`, or with one that is not RFC 3339,
//! is left out of the comparison: it neither warns nor is compared against.
//! A `time` that is present but not RFC 3339 is reported as its own finding,
//! since `time` is also used for free text and a typo should not pass as
//! "no time".
//!
//! "Before in booking order" is the order the loader books in: date, then
//! file rank (the main file first, then each include in the order the loader
//! reads them), then position in the file. So an included file's transactions
//! come after all of its includer's, wherever the include line sits ([`rustledger_loader::canonical_sort_key`]). The ledger is read as
//! written ([`super::load::load_source`], load errors warned about, as
//! `control-chars` does), so plugin-inserted copies never repeat a finding.
//! A transaction is one source occurrence however many of its postings use an
//! account, and however many inputs include its file.
//!
//! Like every lint, findings are not a failure: the exit code is `0`.

use anyhow::Result;
use clap::Parser;
use jiff::Timestamp;
use rustledger_core::{Directive, MetaValue, NaiveDate, Spanned};
use serde::Serialize;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::PathBuf;
use std::process::ExitCode;

use super::OutputFormat;
use super::load::{load_source, warn_load_errors};
use crate::cmd::messages::Messages;
use crate::cmd::report_cmd::Diagnostics;

/// Report same-day transactions whose booking order contradicts `time`.
#[derive(Parser, Debug)]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// Beancount files to scan. At least one is required.
    #[arg(value_name = "FILE", required = true)]
    pub files: Vec<PathBuf>,

    /// Output format.
    #[arg(long, short = 'f', value_enum, default_value_t = OutputFormat::Text)]
    pub format: OutputFormat,
}

/// One reported transaction.
#[derive(Serialize)]
struct Finding {
    /// `out-of-order` or `invalid-time`.
    kind: &'static str,
    /// Source file of the transaction.
    file: Option<String>,
    /// 1-based line of the transaction.
    line: Option<usize>,
    /// What is wrong.
    message: String,
}

/// The JSON report shape.
#[derive(Serialize)]
struct Report {
    findings: Vec<Finding>,
}

/// A transaction seen so far on an account: where, and its instant.
struct Seen {
    at: Timestamp,
    time: String,
    file: String,
    line: usize,
}

/// Run the lint, writing its report to stdout and its warnings to stderr.
///
/// # Errors
/// Fails if an input file cannot be read.
pub fn run(args: &Args) -> Result<ExitCode> {
    run_with_writer(
        args,
        &mut std::io::stdout().lock(),
        None,
        &mut std::io::stderr().lock(),
    )
}

/// Run the lint, writing the text/JSON report to `out`.
///
/// A file with load errors is read as far as it parsed, with a warning that
/// says so; warnings go to `warnings` when given, else to `err`.
///
/// # Errors
/// Fails if an input file cannot be read.
pub fn run_with_writer<W: std::io::Write>(
    args: &Args,
    out: &mut W,
    warnings: Option<&mut dyn Diagnostics>,
    err: &mut dyn std::io::Write,
) -> Result<ExitCode> {
    let messages = &mut Messages::new(err, warnings);
    let mut findings = Vec::new();
    // A transaction read through several inputs is reported once. Only a
    // reported occurrence enters the set: an input that has nothing to say
    // about a transaction (an included file linted on its own, where its
    // transactions have no includer's before them) must not silence a later
    // input that finds it out of order.
    let mut reported: HashSet<(PathBuf, usize)> = HashSet::new();
    for path in &args.files {
        let loaded = load_source(path)?;
        warn_load_errors(messages, path, &loaded);
        let mut txns: Vec<&Spanned<Directive>> = loaded
            .directives
            .iter()
            .filter(|d| matches!(d.value, Directive::Transaction(_)))
            .collect();
        txns.sort_by_key(|d| rustledger_loader::canonical_sort_key(d));
        // The latest instant so far, per (date, account).
        let mut latest: HashMap<(NaiveDate, String), Seen> = HashMap::new();
        for spanned in txns {
            let Directive::Transaction(txn) = &spanned.value else {
                continue;
            };
            let source = loaded.source_map.get(spanned.file_id as usize);
            let file = source.map(|f| f.display_path().display().to_string());
            let line = source.map(|f| f.line_col(spanned.span.start()).0);
            let occurrence = source.map(|f| (f.display_path().to_path_buf(), spanned.span.start()));
            let mut report = |kind, message| {
                if occurrence
                    .as_ref()
                    .is_none_or(|key| reported.insert(key.clone()))
                {
                    findings.push(Finding {
                        kind,
                        file: file.clone(),
                        line,
                        message,
                    });
                }
            };
            let time = match txn.meta.get("time") {
                None => continue,
                Some(MetaValue::String(s)) => s.as_str(),
                Some(_) => {
                    report("invalid-time", "time is not a string".into());
                    continue;
                }
            };
            // The canonical reading of the `time` convention, shared with the
            // CSV importer; its error says what is wrong with the value.
            let at = match rustledger_core::parse_rfc3339_instant(time) {
                Ok(at) => at,
                Err(e) => {
                    report("invalid-time", format!("time {time:?}: {e}"));
                    continue;
                }
            };
            let accounts: BTreeSet<String> =
                txn.postings.iter().map(|p| p.account.to_string()).collect();
            let mut inversion = None;
            for account in accounts {
                let key = (txn.date, account);
                match latest.get(&key) {
                    Some(seen) if at < seen.at => {
                        inversion.get_or_insert_with(|| {
                            format!(
                                "time {time} is before {} ({}:{}), which is booked before it; both on {} on {}",
                                seen.time, seen.file, seen.line, key.1, key.0
                            )
                        });
                    }
                    Some(seen) if at == seen.at => {}
                    _ => {
                        latest.insert(
                            key,
                            Seen {
                                at,
                                time: time.to_string(),
                                file: file.clone().unwrap_or_default(),
                                line: line.unwrap_or(0),
                            },
                        );
                    }
                }
            }
            if let Some(message) = inversion {
                report("out-of-order", message);
            }
        }
    }

    match args.format {
        OutputFormat::Text => {
            if findings.is_empty() {
                writeln!(out, "No transactions out of time order.")?;
            } else {
                for f in &findings {
                    let loc = match (&f.file, f.line) {
                        (Some(file), Some(line)) => format!("{file}:{line}"),
                        (Some(file), None) => file.clone(),
                        _ => "<unknown>".to_string(),
                    };
                    writeln!(
                        out,
                        "{}: {}: {}",
                        rustledger_plugin::escape_untrusted_line(&loc),
                        f.kind,
                        rustledger_plugin::escape_untrusted_line(&f.message),
                    )?;
                }
                writeln!(out, "\n{} finding(s).", findings.len())?;
            }
        }
        OutputFormat::Json => {
            let report = Report { findings };
            writeln!(out, "{}", crate::cmd::to_json_pretty(&report)?)?;
        }
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    const OPEN: &str = "2024-01-01 open Assets:Cash\n2024-01-01 open Expenses:Food\n2024-01-01 open Expenses:Fun\n";

    fn txn(date: &str, time: Option<&str>, expense: &str) -> String {
        let meta = time.map_or(String::new(), |t| format!("  time: \"{t}\"\n"));
        format!("{date} * \"x\"\n{meta}  Assets:Cash  -1 USD\n  {expense}\n")
    }

    fn lint(files: &[&Path]) -> String {
        let args = Args {
            files: files.iter().map(|p| p.to_path_buf()).collect(),
            format: OutputFormat::Text,
        };
        let mut buf = Vec::new();
        let mut err = Vec::new();
        let _ = run_with_writer(&args, &mut buf, None, &mut err).unwrap();
        String::from_utf8(buf).unwrap()
    }

    fn lint_text(body: &str) -> String {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, format!("{OPEN}{body}")).unwrap();
        lint(&[&path])
    }

    #[test]
    fn warns_on_inversion_across_offsets() {
        // 10:00+02:00 is 08:00Z, before 09:30+01:00 (08:30Z), though 10:00 > 09:30.
        let out = lint_text(&format!(
            "{}{}",
            txn(
                "2024-01-15",
                Some("2024-01-15T09:30:00+01:00"),
                "Expenses:Food"
            ),
            txn(
                "2024-01-15",
                Some("2024-01-15T10:00:00+02:00"),
                "Expenses:Fun"
            ),
        ));
        assert!(
            out.contains("out-of-order") && out.contains("1 finding(s)"),
            "{out}"
        );
    }

    #[test]
    fn silent_when_offsets_make_order_right() {
        // 09:30+01:00 = 08:30Z is after 09:00+02:00 = 07:00Z... booking order matches.
        let out = lint_text(&format!(
            "{}{}",
            txn(
                "2024-01-15",
                Some("2024-01-15T09:00:00+02:00"),
                "Expenses:Food"
            ),
            txn(
                "2024-01-15",
                Some("2024-01-15T09:30:00+01:00"),
                "Expenses:Fun"
            ),
        ));
        assert!(out.contains("No transactions out of time order"), "{out}");
    }

    #[test]
    fn equal_instants_are_not_an_inversion() {
        let out = lint_text(&format!(
            "{}{}",
            txn(
                "2024-01-15",
                Some("2024-01-15T09:00:00+01:00"),
                "Expenses:Food"
            ),
            txn("2024-01-15", Some("2024-01-15T08:00:00Z"), "Expenses:Fun"),
        ));
        assert!(out.contains("No transactions out of time order"), "{out}");
    }

    #[test]
    fn scope_mismatches_and_missing_time_are_silent() {
        // Different account only (Cash is shared, so use a txn without it), different day, no time.
        let other = "2024-01-15 * \"y\"\n  time: \"2024-01-15T01:00:00Z\"\n  Expenses:Food  1 USD\n  Expenses:Fun\n";
        let out = lint_text(&format!(
            "{}{other}{}{}",
            txn("2024-01-15", Some("2024-01-15T09:00:00Z"), "Expenses:Food"),
            txn("2024-01-16", Some("2024-01-16T01:00:00Z"), "Expenses:Food"),
            txn("2024-01-15", None, "Expenses:Food"),
        ));
        // `other` shares Expenses:Food with the first: that one IS an inversion.
        assert!(out.contains("1 finding(s)"), "{out}");
        assert!(out.contains("Expenses:Food"), "{out}");
        let out = lint_text(&format!(
            "{}{}{}",
            txn("2024-01-15", Some("2024-01-15T09:00:00Z"), "Expenses:Food"),
            txn("2024-01-16", Some("2024-01-16T01:00:00Z"), "Expenses:Food"),
            txn("2024-01-15", None, "Expenses:Food"),
        ));
        assert!(out.contains("No transactions out of time order"), "{out}");
    }

    #[test]
    fn duplicate_legs_do_not_warn() {
        let t = |time: &str| {
            format!(
                "2024-01-15 * \"x\"\n  time: \"{time}\"\n  Assets:Cash  -1 USD\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
            )
        };
        let out = lint_text(&t("2024-01-15T09:00:00Z"));
        assert!(out.contains("No transactions out of time order"), "{out}");
    }

    #[test]
    fn malformed_time_is_reported_and_not_compared() {
        let out = lint_text(&format!(
            "{}{}{}{}",
            txn("2024-01-15", Some("09:31"), "Expenses:Food"),
            txn(
                "2024-01-15",
                Some("2024-01-15T09:31+01:00"),
                "Expenses:Food"
            ),
            txn("2024-01-15", Some("2024-01-15T09:31:00"), "Expenses:Food"),
            txn(
                "2024-01-15",
                Some("2024-01-15T09:31:00+01:00[Europe/Paris]"),
                "Expenses:Food"
            ),
        ));
        assert_eq!(out.matches("invalid-time").count(), 4, "{out}");
        assert!(!out.contains("out-of-order"), "{out}");
    }

    /// Whether the lint reports `time` as `invalid-time`, through the lint
    /// itself, so these pin what the lint does, not only what the canonical
    /// reader does.
    fn reported_invalid(time: &str) -> bool {
        lint_text(&txn("2024-01-15", Some(time), "Expenses:Food")).contains("invalid-time")
    }

    #[test]
    fn short_and_non_ascii_times_are_invalid_not_a_panic() {
        for t in ["2024", "2024-01", "2024-01-15T09:00:0é", "é", ""] {
            assert!(reported_invalid(t), "{t}");
        }
    }

    #[test]
    fn rfc3339_shape_is_strict() {
        for ok in [
            "2024-01-15T09:00:00Z",
            "2024-01-15t09:00:00z",
            "2024-01-15T09:00:00.123456+23:59",
            "2024-01-15T09:00:00-01:30",
        ] {
            assert!(!reported_invalid(ok), "{ok}");
        }
        for bad in [
            "2024-01-15T09:00:00+0100",
            "2024-01-15T09:00:00+01",
            "2024-01-15T09:00:00+01:00:30",
            "2024-01-15T09:00:00+24:00",
            "2024-01-15T09:00:00+01:60",
            "2024-01-15T09:00:00,5Z",
            "2024-01-15T09:00:00.Z",
            "2024-01-15T09:00:00Zx",
            "2024-01-15T09:00:00",
            "2024-01-15T09:00Z",
            "2024-02-30T09:00:00Z",
            "2024-01-15T25:00:00Z",
        ] {
            assert!(reported_invalid(bad), "{bad}");
        }
    }

    #[test]
    fn invalid_time_message_says_why() {
        // The shape is wrong: the message names the expected form.
        let out = lint_text(&txn("2024-01-15", Some("09:31"), "Expenses:Food"));
        assert!(
            out.contains(
                "invalid-time: time \"09:31\": not an RFC 3339 date-time with an offset (`2024-01-15T09:31:07+01:00`)"
            ),
            "{out}"
        );
        // The shape is right but the date is not: the message says so.
        let out = lint_text(&txn(
            "2024-01-15",
            Some("2024-02-30T09:00:00Z"),
            "Expenses:Food",
        ));
        let line = out.lines().find(|l| l.contains("invalid-time")).unwrap();
        assert!(line.contains("time \"2024-02-30T09:00:00Z\": "), "{out}");
        assert!(!line.contains("not an RFC 3339"), "{out}");
    }

    #[test]
    fn output_errors_are_returned() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("main.beancount");
        let body = txn("2024-01-15", Some("09:31"), "Expenses:Food");
        std::fs::write(&path, format!("{OPEN}{body}")).unwrap();
        let args = Args {
            files: vec![path],
            format: OutputFormat::Text,
        };
        // An empty slice takes no bytes, so writing the first finding fails.
        let mut full: &mut [u8] = &mut [];
        assert!(run_with_writer(&args, &mut full, None, &mut Vec::new()).is_err());
    }

    #[test]
    fn includes_follow_loader_file_order() {
        let dir = tempfile::tempdir().unwrap();
        let (main, inc) = (
            dir.path().join("main.beancount"),
            dir.path().join("inc.beancount"),
        );
        // File rank, not textual position: main ranks before inc, so main's
        // transaction (after the include line) books first, and inc's earlier
        // time is the one reported.
        std::fs::write(
            &inc,
            txn("2024-01-15", Some("2024-01-15T09:00:00Z"), "Expenses:Food"),
        )
        .unwrap();
        std::fs::write(
            &main,
            format!(
                "{OPEN}include \"inc.beancount\"\n{}",
                txn("2024-01-15", Some("2024-01-15T12:00:00Z"), "Expenses:Fun"),
            ),
        )
        .unwrap();
        let out = lint(&[&main]);
        assert!(
            out.contains("inc.beancount:1: out-of-order") && out.contains("1 finding(s)"),
            "{out}"
        );
        // The other transaction is later in the text but booked first, and
        // the message says booked, not "earlier in the file".
        assert!(
            out.contains(
                "time 2024-01-15T09:00:00Z is before 2024-01-15T12:00:00Z (",
            ) && out.contains("main.beancount:5), which is booked before it; both on Assets:Cash on 2024-01-15"),
            "{out}"
        );
        // The same transactions through two inputs are reported once.
        let out = lint(&[&main, &main]);
        assert!(out.contains("1 finding(s)"), "{out}");
    }

    /// An included file and its includer, both named on the command line:
    /// `b` alone has nothing before its transaction, `a` books `a`'s own
    /// transaction (10:00) before `b`'s (09:00), which is the finding.
    fn included_pair(dir: &Path) -> (PathBuf, PathBuf) {
        let (a, b) = (dir.join("to_a.beancount"), dir.join("to_b.beancount"));
        let t = |desc: &str, time: &str| {
            format!(
                "2024-01-15 * \"{desc}\"\n  time: \"{time}\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
            )
        };
        std::fs::write(&b, t("in b", "2024-01-15T09:00:00Z")).unwrap();
        std::fs::write(
            &a,
            format!(
                "include \"to_b.beancount\"\n{OPEN}{}",
                t("in a", "2024-01-15T10:00:00Z")
            ),
        )
        .unwrap();
        (a, b)
    }

    #[test]
    fn test_run_with_writer_included_file_first_does_not_silence_includer() {
        let dir = tempfile::tempdir().unwrap();
        let (a, b) = included_pair(dir.path());
        // Every argument order reports the one finding, once, at b's
        // transaction. Linting `b` first used to mark its transaction as
        // reported although `b` alone found nothing, so `a` was silenced.
        for files in [vec![&a], vec![&a, &b], vec![&b, &a]] {
            let files: Vec<&Path> = files.iter().map(|p| p.as_path()).collect();
            let out = lint(&files);
            assert_eq!(out.matches("out-of-order").count(), 1, "{files:?}: {out}");
            assert!(
                out.contains("to_b.beancount:1: out-of-order") && out.contains("1 finding(s)"),
                "{files:?}: {out}"
            );
        }
        // `b` on its own has nothing before its transaction.
        let out = lint(&[&b]);
        assert!(out.contains("No transactions out of time order"), "{out}");
    }

    #[test]
    fn test_run_with_writer_reports_each_occurrence_once_across_inputs() {
        let dir = tempfile::tempdir().unwrap();
        let (a, b) = included_pair(dir.path());
        // Through every input that includes it, however many times named.
        let out = lint(&[&b, &a, &b, &a]);
        assert_eq!(out.matches("out-of-order").count(), 1, "{out}");
        // An invalid time, found by every input that reads it, once too.
        std::fs::write(&b, txn("2024-01-15", Some("09:00"), "Expenses:Food")).unwrap();
        let out = lint(&[&b, &a, &b]);
        assert_eq!(out.matches("invalid-time").count(), 1, "{out}");
        assert!(out.contains("1 finding(s)"), "{out}");
    }
}
