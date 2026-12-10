//! Property tests for the `SimpleFIN` converter (#3397): for generated
//! `SimpleFIN` responses,
//!
//! - the conversion never panics and never fails on a mapped, valid feed;
//! - its entries render, parse, and load and validate cleanly (what
//!   `rledger check` runs), with every transaction balanced;
//! - the order of accounts and transactions in the file changes nothing;
//! - converting again and deduplicating against the first import leaves no
//!   new entry.

#![cfg(feature = "record")]

use proptest::prelude::*;
use rustledger_core::{Directive, FormatConfig, Transaction};
use rustledger_importer::feed_convert::{ConvertOptions, feed_to_entries};
use rustledger_importer::simplefin::{parse_str, to_feed_snapshot};
use rustledger_ops::dedup::{FuzzyDedupConfig, find_import_duplicates};
use rustledger_ops::feed::{FeedAccountMap, SIMPLEFIN_SOURCE};
use serde_json::{Value, json};

/// The window the generated timestamps fall in (2026-11-01 .. 2026-12-10).
const START: i64 = 1_793_491_200;
const DAYS: i64 = 39;

fn txn_strategy() -> impl Strategy<Value = Value> {
    (
        "[A-Z]{1,2}[0-9]{0,2}", // id: short, so ids repeat
        0..DAYS,                // posted day
        prop_oneof![Just(None), (0i64..86_400).prop_map(Some)], // noon, or a real time
        -50_000i64..50_000,     // cents (zero included)
        "[A-Za-z \"'#*/&é]{0,20}", // description
        proptest::option::of("[A-Za-z ]{1,12}"), // payee
        0i64..3,                // days transacted before posted
        prop::bool::weighted(0.15), // pending
    )
        .prop_map(
            |(id, day, time, cents, description, payee, back, pending)| {
                let posted = START + day * 86_400 + time.unwrap_or(43_200);
                let transacted = START + (day - back).max(0) * 86_400 + 43_200;
                let amount = format!(
                    "{}{}.{:02}",
                    if cents < 0 { "-" } else { "" },
                    cents.abs() / 100,
                    cents.abs() % 100
                );
                let mut t = json!({
                    "id": id,
                    "posted": if pending { 0 } else { posted },
                    "amount": amount,
                    "description": description,
                    "payee": payee,
                    "memo": "",
                    "transacted_at": transacted,
                    "mcc": null,
                });
                if pending {
                    t["pending"] = json!(true);
                }
                t
            },
        )
}

fn feed_strategy() -> impl Strategy<Value = Value> {
    prop::collection::vec(prop::collection::vec(txn_strategy(), 0..8), 1..4).prop_map(|accounts| {
        let accounts: Vec<Value> = accounts
            .into_iter()
            .enumerate()
            .map(|(i, transactions)| {
                json!({
                    // One id with a space, as the public demo has.
                    "id": if i == 0 { "Demo Savings".to_string() } else { format!("ACT-{i}") },
                    "name": format!("Account {i}"),
                    "currency": "USD",
                    "balance": "0.00",
                    "balance-date": START + DAYS * 86_400,
                    "transactions": transactions,
                    "holdings": [],
                    "conn_id": "CON-1",
                })
            })
            .collect();
        json!({"errlist": [], "accounts": accounts, "connections": []})
    })
}

fn ledger_opens(feed: &Value) -> String {
    let mut text =
        String::from("2020-01-01 open Expenses:Unknown\n2020-01-01 open Income:Unknown\n");
    for (i, a) in feed["accounts"].as_array().unwrap().iter().enumerate() {
        text.push_str(&format!(
            "2020-01-01 open Assets:Feed{i} USD\n  simplefin-id: {}\n  simplefin-key: \"feed{i}\"\n",
            a["id"]
        ));
    }
    text
}

fn map_of(opens: &str) -> FeedAccountMap {
    let parsed = rustledger_parser::parse(opens);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let directives: Vec<Directive> = parsed.directives.into_iter().map(|s| s.value).collect();
    let map = FeedAccountMap::from_directives(SIMPLEFIN_SOURCE, &directives);
    assert!(map.problems.is_empty(), "{:?}", map.problems);
    map
}

fn options(include_pending: bool) -> ConvertOptions {
    let mut o = ConvertOptions::new(
        jiff::tz::TimeZone::fixed(jiff::tz::offset(-5)),
        "2026-12-31".parse().unwrap(),
    );
    o.include_pending = include_pending;
    o
}

/// Convert `feed` and render its entries as `extract` writes them.
fn convert(feed: &Value, map: &FeedAccountMap, include_pending: bool) -> (Vec<Directive>, String) {
    let doc = parse_str(&feed.to_string(), "feed.json").expect("a generated feed parses");
    let conversion = feed_to_entries(
        &to_feed_snapshot(&doc),
        map,
        &options(include_pending),
        None,
    );
    assert!(conversion.errors.is_empty(), "{:?}", conversion.errors);
    let directives: Vec<Directive> = conversion
        .entries
        .into_iter()
        .map(|e| e.directive)
        .collect();
    let text = rustledger_parser::format::canonicalize_directives(
        directives.iter(),
        &FormatConfig::default(),
    )
    .expect("entries render and re-parse");
    (directives, text)
}

fn reordered(feed: &Value) -> Value {
    let mut feed = feed.clone();
    let accounts = feed["accounts"].as_array_mut().unwrap();
    accounts.reverse();
    for a in accounts {
        a["transactions"].as_array_mut().unwrap().reverse();
    }
    feed
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(64))]

    #[test]
    fn simplefin_feed_converts_to_valid_order_free_deduplicable_entries(
        feed in feed_strategy(),
        include_pending in any::<bool>(),
    ) {
        let opens = ledger_opens(&feed);
        let map = map_of(&opens);
        let (directives, text) = convert(&feed, &map, include_pending);

        // The file's order means nothing.
        let (_, reordered_text) = convert(&reordered(&feed), &map, include_pending);
        prop_assert_eq!(&text, &reordered_text);

        // The entries load and validate: what `rledger check` runs.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ledger.beancount");
        std::fs::write(&path, format!("{opens}\n{text}")).unwrap();
        let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions {
            validate: true,
            ..Default::default()
        })
        .expect("the ledger loads");
        let errors: Vec<String> = ledger
            .errors
            .iter()
            .filter(|e| e.severity == rustledger_loader::ErrorSeverity::Error)
            .map(|e| format!("[{}] {}", e.code, e.message))
            .collect();
        prop_assert!(errors.is_empty(), "{errors:?}\n{text}");

        // Converting again, every entry is already in the ledger.
        let (again, _) = convert(&feed, &map, include_pending);
        let txns = |ds: &[Directive]| -> Vec<Transaction> {
            ds.iter()
                .filter_map(|d| match d {
                    Directive::Transaction(t) => Some(t.clone()),
                    _ => None,
                })
                .collect()
        };
        let (first, second) = (txns(&directives), txns(&again));
        for mapped in &map.mapped {
            let on = |ts: &[Transaction]| -> Vec<Transaction> {
                ts.iter()
                    .filter(|t| t.postings.iter().any(|p| p.account.as_str() == mapped.account))
                    .cloned()
                    .collect()
            };
            let (existing, new) = (on(&first), on(&second));
            let existing_refs: Vec<&Transaction> = existing.iter().collect();
            let new_refs: Vec<&Transaction> = new.iter().collect();
            let dups = find_import_duplicates(
                &new_refs,
                &existing_refs,
                Some(&mapped.account),
                &FuzzyDedupConfig::default(),
            );
            prop_assert_eq!(dups.len(), new.len(), "{}", text);
        }
    }
}
