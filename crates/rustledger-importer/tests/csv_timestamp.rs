//! A CSV date-time column keeps its time, and the entry is dated in the
//! importer's zone (#3472).
//!
//! Every case is configured the way users do it, through an `importers.toml`
//! entry. Berlin is UTC+1 in winter and UTC+2 in summer; in 2024 the clocks
//! went forward at 02:00 on 31 March (02:00..03:00 does not exist) and back at
//! 03:00 on 27 October (02:00..03:00 happens twice).

#![cfg(feature = "toml-config")]

use rustledger_core::{Directive, MetaValue, Transaction};
use rustledger_importer::csv_importer::CsvImporter;
use rustledger_importer::toml_entry::{ImporterEntry, build_config_from_entry};
use rustledger_importer::{ImportCode, ImportResult, ImportStatus};

const BASE: &str = "name = \"t\"\naccount = \"Assets:Bank\"\ncurrency = \"EUR\"\n\
                    date_column = \"Date\"\nnarration_column = \"Description\"\n\
                    amount_column = \"Amount\"\n";

const OFFSET_FORMAT: &str = "date_format = \"%Y-%m-%dT%H:%M:%S%:z\"\n";
const NAIVE_FORMAT: &str = "date_format = \"%Y-%m-%d %H:%M:%S\"\n";
const RFC3339: &str = "date_format = \"rfc3339\"\n";
const BERLIN: &str = "time_zone = \"Europe/Berlin\"\n";

fn extract(entry: &str, rows: &[&str]) -> ImportResult {
    extract_with_header("Date,Value date,Description,Amount", entry, rows)
}

fn extract_with_header(header: &str, entry: &str, rows: &[&str]) -> ImportResult {
    let entry = ImporterEntry::from_toml_str(&format!("{BASE}{entry}")).unwrap();
    let config = build_config_from_entry(&entry).unwrap();
    let csv = format!("{header}\n{}\n", rows.join("\n"));
    CsvImporter.extract_string(&csv, &config).unwrap()
}

fn build(extra: &str) -> Result<(), String> {
    let entry = ImporterEntry::from_toml_str(&format!("{BASE}{extra}")).unwrap();
    build_config_from_entry(&entry)
        .map(|_| ())
        .map_err(|e| format!("{e:#}"))
}

fn txn(result: &ImportResult, index: usize) -> &Transaction {
    match &result.directives[index] {
        Directive::Transaction(t) => t,
        other => panic!("not a transaction: {other:?}"),
    }
}

fn text<'a>(t: &'a Transaction, key: &str) -> Option<&'a str> {
    match t.meta.get(key) {
        Some(MetaValue::String(s)) => Some(s),
        None => None,
        other => panic!("{key} is not a string: {other:?}"),
    }
}

fn codes(result: &ImportResult) -> Vec<(&'static str, ImportStatus)> {
    result
        .diagnostics
        .iter()
        .map(|d| (d.code.code(), d.status()))
        .collect()
}

#[test]
fn offset_is_kept_as_written() {
    // With and without a zone: the offset the source gave is the one kept.
    for zone in ["", BERLIN] {
        let result = extract(
            &format!("{OFFSET_FORMAT}{zone}"),
            &[
                "2024-01-15T09:31:07+01:00,,Coffee,-4.50",
                "2024-01-15T09:31:07-05:00,,Coffee NY,-4.50",
            ],
        );
        assert_eq!(result.diagnostics, []);
        assert_eq!(
            text(txn(&result, 0), "time"),
            Some("2024-01-15T09:31:07+01:00")
        );
        assert_eq!(
            text(txn(&result, 1), "time"),
            Some("2024-01-15T09:31:07-05:00")
        );
        assert_eq!(txn(&result, 0).date.to_string(), "2024-01-15");
    }
}

#[test]
fn zulu_stays_zulu() {
    let result = extract(RFC3339, &["2024-01-15T09:31:07Z,,Coffee,-4.50"]);
    assert_eq!(result.diagnostics, []);
    assert_eq!(text(txn(&result, 0), "time"), Some("2024-01-15T09:31:07Z"));
}

/// 23:30 UTC on the 15th is already the 16th in Berlin; the time stays as
/// written.
#[test]
fn instant_is_dated_in_the_importer_zone() {
    let rows = [
        "2024-01-15T23:30:00Z,,Late,-1.00",
        "2024-07-15T23:30:00Z,,Late summer,-1.00",
        "2024-01-15T20:30:00-05:00,,Late NY,-1.00",
        "2024-01-15T09:00:00Z,,Early,-1.00",
    ];
    let result = extract(&format!("{RFC3339}{BERLIN}"), &rows);
    let dates: Vec<String> = (0..4).map(|i| txn(&result, i).date.to_string()).collect();
    assert_eq!(
        dates,
        ["2024-01-16", "2024-07-16", "2024-01-16", "2024-01-15"]
    );
    assert_eq!(text(txn(&result, 0), "time"), Some("2024-01-15T23:30:00Z"));
    assert_eq!(
        text(txn(&result, 2), "time"),
        Some("2024-01-15T20:30:00-05:00")
    );

    // No declared zone: dated as written.
    let result = extract(RFC3339, &rows[..1]);
    assert_eq!(txn(&result, 0).date.to_string(), "2024-01-15");
}

/// A local time gets the zone's offset at that instant, on both sides of a
/// DST change.
#[test]
fn naive_time_takes_the_offset_of_its_zone() {
    let result = extract(
        &format!("{NAIVE_FORMAT}{BERLIN}"),
        &[
            "2024-03-30 12:00:00,,Before,-1.00",
            "2024-03-31 03:00:00,,Just after the gap,-1.00",
            "2024-04-01 12:00:00,,After,-1.00",
            "2024-10-27 03:00:00,,Just after the fold,-1.00",
        ],
    );
    assert_eq!(result.diagnostics, []);
    let times: Vec<_> = (0..4).map(|i| text(txn(&result, i), "time")).collect();
    assert_eq!(
        times,
        [
            Some("2024-03-30T12:00:00+01:00"),
            Some("2024-03-31T03:00:00+02:00"),
            Some("2024-04-01T12:00:00+02:00"),
            Some("2024-10-27T03:00:00+01:00"),
        ]
    );
    assert_eq!(txn(&result, 1).date.to_string(), "2024-03-31");
}

/// No instant is guessed for a local time that does not exist or happens
/// twice, but the money row and its calendar date are kept: `TIME_OMITTED`.
#[test]
fn dst_gap_and_fold_keep_the_row_and_omit_the_time() {
    let result = extract(
        &format!("{NAIVE_FORMAT}{BERLIN}"),
        &[
            "2024-03-31 02:30:00,,In the gap,-1.00",
            "2024-10-27 02:30:00,,In the fold,-1.00",
            "2024-10-27 04:30:00,,Fine,-1.00",
        ],
    );
    assert_eq!(result.directives.len(), 3);
    assert_eq!(
        codes(&result),
        [
            ("TIME_OMITTED", ImportStatus::Accepted),
            ("TIME_OMITTED", ImportStatus::Accepted)
        ]
    );
    for d in &result.diagnostics {
        assert!(d.message.contains("Europe/Berlin"), "{}", d.message);
    }
    let dates: Vec<String> = (0..3).map(|i| txn(&result, i).date.to_string()).collect();
    assert_eq!(dates, ["2024-03-31", "2024-10-27", "2024-10-27"]);
    assert_eq!(text(txn(&result, 0), "time"), None);
    assert_eq!(text(txn(&result, 1), "time"), None);
    assert_eq!(
        text(txn(&result, 2), "time"),
        Some("2024-10-27T04:30:00+01:00")
    );
}

/// With both columns timed, a row is one diagnostic however many of its
/// times are left out, so the terminal's row counts stay right.
#[test]
fn secondary_dst_and_both_columns_count_rows_once() {
    let entry = format!(
        "{NAIVE_FORMAT}{BERLIN}secondary_date_column = \"Value date\"\n\
         secondary_date_format = \"%Y-%m-%d %H:%M:%S\"\n"
    );
    let result = extract(
        &entry,
        &[
            "2024-03-31 02:30:00,2024-10-27 02:30:00,Both,-1.00",
            "2024-03-30 12:00:00,2024-10-27 02:30:00,Only second,-1.00",
            "2024-03-30 12:00:00,2024-03-30 13:00:00,None,-1.00",
        ],
    );
    assert_eq!(result.directives.len(), 3);
    assert_eq!(
        codes(&result),
        [
            ("TIME_OMITTED", ImportStatus::Accepted),
            ("TIME_OMITTED", ImportStatus::Accepted)
        ]
    );
    assert_eq!(result.diagnostics[0].directive, Some(0));
    assert_eq!(result.diagnostics[1].directive, Some(1));
    assert!(result.diagnostics[0].message.contains("value_date"));
    let second = txn(&result, 1);
    assert_eq!(text(second, "time"), Some("2024-03-30T12:00:00+01:00"));
    assert!(second.meta.contains_key("value_date"));
    assert_eq!(text(second, "value_date_time"), None);
    assert_eq!(
        text(txn(&result, 2), "value_date_time"),
        Some("2024-03-30T13:00:00+01:00")
    );
}

/// `date_format = "rfc3339"` is RFC 3339 with an offset and nothing wider:
/// `jiff` alone would take annotations and compact forms.
#[test]
fn rfc3339_sentinel_is_strict() {
    let bad = [
        "2024-01-15T09:31:07+01:00[America/New_York]",
        "2024-01-15T09:31:07Z[!Europe/Paris]",
        "20240115T093107Z",
        "2024-01-15T09:31:07+0100",
        "2024-01-15T09:31:07+01",
        "2024-01-15T09:31Z",
        "2024-01-15T09:31:07",
        "2024-01-15",
        "+01:00",
        "2024-01-15T09:31:07,5Z",
        "2024-02-30T09:31:07Z",
        "2024-01-15T09:31:07.Z",
    ];
    let rows: Vec<String> = bad.iter().map(|b| format!("\"{b}\",,Bad,-1.00")).collect();
    let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
    let result = extract(RFC3339, &rows);
    assert!(result.directives.is_empty());
    assert_eq!(result.diagnostics.len(), bad.len());
    assert!(
        result
            .diagnostics
            .iter()
            .all(|d| d.code == ImportCode::InvalidDate)
    );
}

/// The source spelling is kept: `Z`, `z`, the fraction and a leap second.
#[test]
fn rfc3339_sentinel_keeps_the_source_spelling() {
    let good = [
        "2024-01-15T09:31:07Z",
        "2024-01-15t09:31:07z",
        "2024-01-15T09:31:07.123456789+01:00",
        "2024-01-15T09:31:07.50-05:00",
        "2016-12-31T23:59:60Z",
    ];
    let rows: Vec<String> = good.iter().map(|g| format!("{g},,Ok,-1.00")).collect();
    let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
    for zone in ["", BERLIN] {
        let result = extract(&format!("{RFC3339}{zone}"), &rows);
        assert_eq!(result.diagnostics, []);
        for (i, g) in good.iter().enumerate() {
            assert_eq!(text(txn(&result, i), "time"), Some(*g));
        }
    }
    // The leap second is 2017-01-01 in Berlin; no `:59` is written.
    let result = extract(&format!("{RFC3339}{BERLIN}"), &rows[4..]);
    assert_eq!(txn(&result, 0).date.to_string(), "2017-01-01");
}

/// A strftime source is written as RFC 3339 without changing its instant;
/// an offset RFC 3339 cannot write is omitted, not rounded.
#[test]
fn strftime_offsets_are_canonical_or_omitted() {
    let result = extract(
        "date_format = \"%Y-%m-%d %H:%M:%S %z\"\n",
        &[
            "2024-01-15 09:31:07 +0100,,Compact,-1.00",
            "2024-01-15 09:31:07 -0000,,Zero,-1.00",
            "2024-01-15 23:59:30 +000030,,Seconds,-1.00",
        ],
    );
    assert_eq!(
        text(txn(&result, 0), "time"),
        Some("2024-01-15T09:31:07+01:00")
    );
    assert_eq!(
        text(txn(&result, 1), "time"),
        Some("2024-01-15T09:31:07+00:00")
    );
    assert_eq!(text(txn(&result, 2), "time"), None);
    assert_eq!(txn(&result, 2).date.to_string(), "2024-01-15");
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);

    // Dated from the exact instant 23:59:00Z, which is 00:59 in Berlin.
    let result = extract(
        &format!("date_format = \"%Y-%m-%d %H:%M:%S %z\"\n{BERLIN}"),
        &["2024-01-15 23:59:30 +000030,,Seconds,-1.00"],
    );
    assert_eq!(txn(&result, 0).date.to_string(), "2024-01-16");
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
}

/// A zone name in the cell is not read, and is not a reason to lose the row.
#[test]
fn zone_name_in_cell_omits_the_time_and_keeps_the_row() {
    let result = extract(
        &format!("date_format = \"%Y-%m-%d %H:%M %Q\"\n{BERLIN}"),
        &["2024-01-15 09:31 America/New_York,,Coffee,-1.00"],
    );
    assert_eq!(result.directives.len(), 1);
    assert_eq!(txn(&result, 0).date.to_string(), "2024-01-15");
    assert_eq!(text(txn(&result, 0), "time"), None);
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
    assert!(result.diagnostics[0].message.contains("%Q"));
}

/// The legacy `secondary_date_column = "Time"` stores a date under `time`.
/// It keeps doing so while nothing timed is written, and when the main time
/// would land on the same key the secondary date wins, with a diagnostic.
#[test]
fn legacy_secondary_time_key_is_preserved() {
    const HEADER: &str = "Date,Time,Description,Amount";
    let legacy = "secondary_date_column = \"Time\"\nsecondary_date_format = \"%Y-%m-%d\"\n";
    let date_of = |t: &Transaction| match t.meta.get("time") {
        Some(MetaValue::Date(d)) => d.to_string(),
        other => panic!("time is not a date: {other:?}"),
    };
    // Date-only main column: as before, no diagnostic.
    let result = extract_with_header(
        HEADER,
        &format!("date_format = \"%Y-%m-%d\"\n{legacy}"),
        &["2024-01-15,2024-01-16,Coffee,-1.00"],
    );
    assert_eq!(result.diagnostics, []);
    assert_eq!(date_of(txn(&result, 0)), "2024-01-16");

    // Timed main column: the secondary date keeps `time`, the main time is
    // omitted and says why; a row whose secondary cell is empty keeps it.
    let result = extract_with_header(
        HEADER,
        &format!("{RFC3339}{legacy}"),
        &[
            "2024-01-15T09:31:07Z,2024-01-16,Coffee,-1.00",
            "2024-01-15T09:31:07Z,,Tea,-1.00",
        ],
    );
    assert_eq!(result.directives.len(), 2);
    assert_eq!(date_of(txn(&result, 0)), "2024-01-16");
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
    assert!(result.diagnostics[0].message.contains("`time`"));
    assert_eq!(text(txn(&result, 1), "time"), Some("2024-01-15T09:31:07Z"));
}

/// An explicit `time_key` that provably collides is a configuration error;
/// one that cannot (a date-only column) is not.
#[test]
fn explicit_time_key_collisions_are_refused_only_when_proven() {
    let sec = "secondary_date_column = \"Time\"\n";
    let err = build(&format!("{RFC3339}time_key = \"time\"\n{sec}")).unwrap_err();
    assert!(err.contains("time_key"), "{err}");
    let err = build(&format!("{NAIVE_FORMAT}time_key = \"time\"\n{sec}")).unwrap_err();
    assert!(err.contains("time_key"), "{err}");
    let err = build(&format!("{RFC3339}time_key = \"lineno\"\n")).unwrap_err();
    assert!(err.contains("lineno"), "{err}");
    // Not provable: no time is read from a date-only column.
    build(&format!(
        "date_format = \"%Y-%m-%d\"\ntime_key = \"time\"\n{sec}"
    ))
    .unwrap();
    // Nor with the default key.
    build(&format!("{RFC3339}{sec}")).unwrap();
}

/// No offset and no zone: the date is kept, no offset is invented, and the
/// row says so.
#[test]
fn naive_time_without_a_zone_keeps_only_the_date() {
    let result = extract(NAIVE_FORMAT, &["2024-01-15 09:31:07,,Coffee,-4.50"]);
    assert_eq!(result.directives.len(), 1);
    assert_eq!(txn(&result, 0).date.to_string(), "2024-01-15");
    assert!(txn(&result, 0).meta.is_empty());
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
    assert_eq!(result.diagnostics[0].code, ImportCode::TimeOmitted);
    assert_eq!(result.diagnostics[0].directive, Some(0));
}

/// A date-only column behaves as it always did, zone or not.
#[test]
fn date_only_column_is_unchanged() {
    for extra in ["", BERLIN] {
        let result = extract(
            &format!("date_format = \"%Y-%m-%d\"\n{extra}"),
            &["2024-01-15,,Coffee,-4.50"],
        );
        assert_eq!(result.diagnostics, []);
        assert_eq!(txn(&result, 0).date.to_string(), "2024-01-15");
        assert!(txn(&result, 0).meta.is_empty());
    }
}

#[test]
fn secondary_date_time_goes_under_its_own_key() {
    // The issue's example: a date-time main column and a date value column.
    let result = extract(
        &format!(
            "{RFC3339}{BERLIN}secondary_date_column = \"Value date\"\n\
             secondary_date_format = \"%Y-%m-%d\"\n"
        ),
        &["2024-01-15T09:31:07Z,2024-01-16,Coffee,-4.50"],
    );
    assert_eq!(result.diagnostics, []);
    let t = txn(&result, 0);
    assert_eq!(text(t, "time"), Some("2024-01-15T09:31:07Z"));
    assert!(
        matches!(t.meta.get("value_date"), Some(MetaValue::Date(d)) if d.to_string() == "2024-01-16")
    );
    assert_eq!(text(t, "value_date_time"), None);

    // Both columns carry a time: three different keys, nothing overwritten.
    let result = extract(
        &format!(
            "{RFC3339}{BERLIN}secondary_date_column = \"Value date\"\n\
             secondary_date_format = \"rfc3339\"\n"
        ),
        &["2024-01-15T09:31:07+01:00,2024-01-15T23:30:00Z,Coffee,-4.50"],
    );
    assert_eq!(result.diagnostics, []);
    let t = txn(&result, 0);
    assert_eq!(text(t, "time"), Some("2024-01-15T09:31:07+01:00"));
    assert_eq!(text(t, "value_date_time"), Some("2024-01-15T23:30:00Z"));
    assert!(
        matches!(t.meta.get("value_date"), Some(MetaValue::Date(d)) if d.to_string() == "2024-01-16")
    );
}

/// A secondary time that cannot be kept is a note; the date and the row stay.
#[test]
fn secondary_time_that_cannot_be_kept_is_a_note() {
    let entry = |zone: &str| {
        format!(
            "date_format = \"%Y-%m-%d\"\n{zone}secondary_date_column = \"Value date\"\n\
             secondary_date_format = \"%Y-%m-%d %H:%M:%S\"\n"
        )
    };
    // No zone.
    let result = extract(&entry(""), &["2024-01-15,2024-01-16 10:00:00,Coffee,-4.50"]);
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
    assert_eq!(text(txn(&result, 0), "value_date_time"), None);
    assert!(txn(&result, 0).meta.contains_key("value_date"));

    // A local time in a DST fold.
    let result = extract(
        &entry(BERLIN),
        &["2024-10-27,2024-10-27 02:30:00,Coffee,-4.50"],
    );
    assert_eq!(result.directives.len(), 1);
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
    assert!(txn(&result, 0).meta.contains_key("value_date"));
}

#[test]
fn time_key_is_configurable() {
    let result = extract(
        &format!("{RFC3339}time_key = \"executed_at\"\n"),
        &["2024-01-15T09:31:07Z,,Coffee,-4.50"],
    );
    let t = txn(&result, 0);
    assert_eq!(text(t, "executed_at"), Some("2024-01-15T09:31:07Z"));
    assert_eq!(text(t, "time"), None);
}

#[test]
fn bad_configuration_is_refused() {
    let err = build("time_zone = \"Mars/Olympus_Mons\"\n").unwrap_err();
    assert!(err.contains("invalid time_zone"), "{err}");
    // The date column's time would overwrite the secondary date.
    let err = build(&format!(
        "{RFC3339}time_key = \"value_date\"\nsecondary_date_column = \"Value date\"\n"
    ))
    .unwrap_err();
    assert!(err.contains("time_key"), "{err}");
    // Only what the Beancount lexer reads as a metadata key is one.
    for bad in ["", "a", "1x", "Time", "my key", "a:b", "é1"] {
        let err = build(&format!("time_key = {bad:?}\n")).unwrap_err();
        assert!(err.contains("metadata key"), "{bad:?}: {err}");
    }
    for good in ["time", "executed_at", "t1", "a-b_C"] {
        build(&format!("time_key = {good:?}\n")).unwrap();
    }
}

/// Times that parse as far as the date but cannot be written keep the row and
/// name the reason.
#[test]
fn unwritable_times_keep_the_row_and_say_why() {
    for (format, cell, date, reason) in [
        // Seconds with no minute do not make a time of day.
        (
            "%Y-%m-%d %H %S",
            "2024-01-15 09 31",
            "2024-01-15",
            "has a time of day that cannot be read",
        ),
        // Past the last instant `jiff` can hold.
        (
            "%Y-%m-%d %H:%M:%S %z",
            "9999-12-31 23:00:00 +0000",
            "9999-12-31",
            "is out of range",
        ),
        (
            "%Y-%m-%d %H:%M:%S %z",
            "2024-01-15 09:31:07 +2500",
            "2024-01-15",
            "has a UTC offset past 23:59",
        ),
        (
            "%Y-%m-%d %H:%M:%S %z",
            "-0001-01-15 09:31:07 +0000",
            "-000001-01-15",
            "has a year RFC 3339 cannot write",
        ),
    ] {
        let result = extract(
            &format!("date_format = \"{format}\"\n"),
            &[&format!("{cell},,Coffee,-1.00")],
        );
        assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
        let message = &result.diagnostics[0].message;
        assert!(message.contains(reason), "{cell}: {message}");
        assert_eq!(txn(&result, 0).date.to_string(), date);
        assert_eq!(text(txn(&result, 0), "time"), None);
    }
}

/// The default secondary key is a slug of the column name, so `2nd date`
/// makes `2nd_date_time`, which is not a metadata key.
#[test]
fn secondary_time_under_an_invalid_key_is_a_note() {
    let result = extract_with_header(
        "Date,2nd date,Description,Amount",
        &format!("{RFC3339}secondary_date_column = \"2nd date\"\n"),
        &["2024-01-15T09:31:07Z,2024-01-16T10:00:00Z,Coffee,-1.00"],
    );
    assert_eq!(codes(&result), [("TIME_OMITTED", ImportStatus::Accepted)]);
    let message = &result.diagnostics[0].message;
    assert!(message.contains("is not a metadata key"), "{message}");
    let t = txn(&result, 0);
    assert_eq!(text(t, "time"), Some("2024-01-15T09:31:07Z"));
    assert!(t.meta.contains_key("2nd_date"));
    assert!(!t.meta.contains_key("2nd_date_time"));
}
