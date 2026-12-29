//! A per-type table's `meta` column printed by every output format (#3517).
//!
//! bean-query 0.2.0's column holds the entry's whole metadata, location
//! included, and only its renderer (`MetadataRenderer`) leaves out
//! `filename`, `lineno` and `__*` keys, in text and CSV alike. `str(meta)`
//! and `meta['lineno']` read the whole dict. Expected values are
//! bean-query's (beanquery 0.2.0 on beancount 3.2.3, `-f csv`) on the same
//! file, except that bean-query prints a dict as a Python repr
//! (`{'filename': '...', 'lineno': 2}`), a rendering difference of `str()`
//! kept on purpose (#2822).

mod common;

use std::path::Path;
use std::process::Command;

const LEDGER: &str = "2020-01-01 event \"a\" \"x\"\n\
                      2020-01-02 event \"b\" \"y\"\n  \
                        kind: \"k\"\n  \
                        lineno: 999\n";

fn query(file: &Path, format: &str, bql: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .args(["query", "--no-cache", "-f", format])
        .arg(file)
        .arg(bql)
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "rledger query failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn test_query_type_table_meta_hides_location_keys_only_when_printed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("main.beancount");
    std::fs::write(&file, LEDGER).expect("write ledger");
    let path = file.canonicalize().expect("canonical ledger path");
    let path = path.display();
    let bql = "SELECT meta, meta['lineno'], str(meta) FROM #events";

    assert_eq!(
        query(&file, "csv", bql),
        format!(
            "meta,meta['lineno'],str(meta)\n\
             {{}},1,\"{{filename: {path}, lineno: 1}}\"\n\
             {{kind: k}},999,\"{{filename: {path}, kind: k, lineno: 999}}\"\n"
        )
    );

    let text = query(&file, "text", "SELECT meta FROM #events");
    let cells: Vec<&str> = text.lines().skip(2).map(str::trim_end).collect();
    assert_eq!(cells, ["{}", "{kind: k}"], "{text}");

    let json: serde_json::Value =
        serde_json::from_str(&query(&file, "json", "SELECT meta FROM #events")).expect("json");
    assert_eq!(
        json["rows"],
        serde_json::json!([[{}], [{ "kind": "k" }]]),
        "{json}"
    );
}
