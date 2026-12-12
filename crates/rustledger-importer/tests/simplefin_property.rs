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

/// `feed` a few days later: every pending transaction has posted, a day
/// after its purchase, under a new id (`SimpleFIN` gives no link between the
/// two).
fn posted_later(feed: &Value) -> Value {
    let mut feed = feed.clone();
    for account in feed["accounts"].as_array_mut().unwrap() {
        for t in account["transactions"].as_array_mut().unwrap() {
            if t.get("pending").and_then(Value::as_bool) == Some(true) {
                let transacted = t["transacted_at"].as_i64().unwrap();
                t["posted"] = json!(transacted + 86_400);
                t["id"] = json!(format!("{}P", t["id"].as_str().unwrap()));
                t["pending"] = json!(false);
            }
        }
    }
    feed
}

/// The decision 18 header edits of `ledger` (text) for the entries `new`,
/// through the same matching and update rule `extract` uses.
fn in_place_edits(
    ledger: &str,
    new: &[Directive],
    map: &FeedAccountMap,
) -> Vec<(usize, rustledger_ops::feed::FeedUpdate)> {
    let parsed = rustledger_parser::parse(ledger);
    let existing: Vec<(usize, &Transaction)> = parsed
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) => Some((d.span.start(), t)),
            _ => None,
        })
        .collect();
    let new: Vec<&Transaction> = new
        .iter()
        .filter_map(|d| match d {
            Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .collect();
    let mut out = Vec::new();
    for mapped in &map.mapped {
        let on = |t: &&Transaction| {
            t.postings
                .iter()
                .any(|p| p.account.as_str() == mapped.account)
        };
        let new_on: Vec<&Transaction> = new.iter().copied().filter(on).collect();
        let existing_on: Vec<(usize, &Transaction)> =
            existing.iter().copied().filter(|(_, t)| on(t)).collect();
        let refs: Vec<&Transaction> = existing_on.iter().map(|(_, t)| *t).collect();
        let dups = find_import_duplicates(
            &new_on,
            &refs,
            Some(&mapped.account),
            &FuzzyDedupConfig::default(),
        );
        let sole =
            rustledger_ops::dedup::sole_matches(&new_on, &refs, Some(&mapped.account), &dups);
        for (m, sole) in dups.iter().zip(sole) {
            let (at, old) = existing_on[m.existing_index];
            if let Some(update) =
                rustledger_ops::feed::feed_update(new_on[m.new_index], old, &m.reason, sole)
            {
                out.push((at, update));
            }
        }
    }
    out
}

fn apply_in_place(ledger: &str, new: &[Directive], map: &FeedAccountMap) -> String {
    use rustledger_parser::header_edit::{FlagChange, HeaderEdit, edit_headers};
    let edits = in_place_edits(ledger, new, map);
    let header_edits: Vec<HeaderEdit<'_>> = edits
        .iter()
        .map(|(at, u)| HeaderEdit {
            at: *at,
            date: u.date,
            flag: u.settle_flag.then_some(FlagChange {
                expect: '!',
                to: '*',
            }),
            links: u.links.iter().map(String::as_str).collect(),
            remove_meta: u.remove_meta.iter().map(String::as_str).collect(),
            ..HeaderEdit::default()
        })
        .collect();
    edit_headers(ledger, &header_edits)
        .expect("the importer's own entries have well-formed headers")
        .text
}

/// Everything of each transaction an in-place update must not touch: all
/// but its date, flag, links and the importer's pending marker.
fn untouchable(text: &str) -> Vec<String> {
    rustledger_parser::parse(text)
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) => Some(format!(
                "{:?} {:?} {:?} {:?} {:?}",
                t.postings.iter().map(|p| (**p).clone()).collect::<Vec<_>>(),
                t.payee,
                t.narration,
                t.tags(),
                {
                    let mut meta = t.meta.clone();
                    meta.remove("rledger-pending");
                    meta
                }
            )),
            _ => None,
        })
        .collect()
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(64))]

    /// Decision 18: importing the feed again after its pending charges
    /// posted updates the pending entries in place. The update never changes
    /// a posting (or payee, narration, tags, metadata), and running it twice
    /// is running it once.
    #[test]
    fn simplefin_in_place_update_keeps_postings_and_is_idempotent(feed in feed_strategy()) {
        let opens = ledger_opens(&feed);
        let map = map_of(&opens);
        let (_, first) = convert(&feed, &map, true);
        let ledger = format!("{opens}\n{first}");
        let (posted, _) = convert(&posted_later(&feed), &map, false);

        let once = apply_in_place(&ledger, &posted, &map);
        // Not vacuous: a pending charge with money in it is always updated.
        let has_pending = feed["accounts"].as_array().unwrap().iter().any(|a| {
            a["transactions"].as_array().unwrap().iter().any(|t| {
                t.get("pending").and_then(Value::as_bool) == Some(true)
                    && !t["amount"].as_str().unwrap().trim_start_matches('-').chars().all(|c| c == '0' || c == '.')
            })
        });
        if has_pending {
            prop_assert_ne!(&once, &ledger);
        }
        prop_assert_eq!(untouchable(&once), untouchable(&ledger));
        // Every entry the update moved to its posting date lost its marker
        // (decision 24): an updated pending entry carries both feed links.
        for d in rustledger_parser::parse(&once).directives {
            if let Directive::Transaction(t) = &d.value
                && t.links().iter().filter(|l| l.as_str().starts_with("simplefin-")).count() > 1
                && t.flag == '*'
            {
                prop_assert!(t.meta.get("rledger-pending").is_none(), "{once}");
            }
        }
        let twice = apply_in_place(&once, &posted, &map);
        prop_assert_eq!(&twice, &once);
    }
}
