//! A parsed query prints back to BQL that parses to the same tree.
//!
//! The same check as the `fuzz_query_roundtrip` fuzz target, with its
//! printer (`fuzz/fuzz_targets/common/print.rs`) and query generator
//! (`common/query_gen.rs`), run on stable so a divergence fails a PR's
//! tests and not only the nightly fuzz run: the committed crash inputs, the
//! FROM filters whose text would read back as a table name, and generated
//! FROM clauses.

use std::path::Path;

use proptest::prelude::*;
use rustledger_query::ast::{Expr, FromClause, Literal, Query};
use rustledger_query::parse;

#[path = "../fuzz/fuzz_targets/common/print.rs"]
mod print;
#[path = "../fuzz/fuzz_targets/common/query_gen.rs"]
mod query_gen;

/// The fuzz target's body: `Err` describes a round trip that changed the
/// tree or does not parse.
fn roundtrip(query: &str) -> Result<(), String> {
    let Ok(tree) = parse(query) else {
        return Ok(());
    };
    let Some(printed) = print::query(&tree) else {
        return Ok(());
    };
    match parse(&printed) {
        Ok(reparsed) if format!("{tree:?}") == format!("{reparsed:?}") => Ok(()),
        Ok(reparsed) => Err(format!(
            "query:   {query:?}\nprinted: {printed:?}\ntree:     {tree:?}\nreparsed: {reparsed:?}"
        )),
        Err(err) => Err(format!(
            "printed query does not parse: {err}\nquery:   {query:?}\nprinted: {printed:?}"
        )),
    }
}

fn from(query: &Query) -> &FromClause {
    match query {
        Query::Select(select) => select.from.as_ref().expect("a FROM clause"),
        other => panic!("not a SELECT: {other:?}"),
    }
}

/// Every committed `fuzz_query_roundtrip` crash input, as the fuzz target
/// reads it.
#[test]
fn test_roundtrip_fuzz_regressions() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("fuzz/regressions/fuzz_query_roundtrip");
    let mut replayed = 0;
    for entry in std::fs::read_dir(&dir).expect("regressions directory") {
        let path = entry.expect("directory entry").path();
        let data = std::fs::read(&path).expect("regression input");
        let query = query_gen::query(&mut query_gen::Choices::new(&data));
        if let Err(divergence) = roundtrip(&query) {
            panic!("{}:\n{divergence}", path.display());
        }
        replayed += 1;
    }
    assert!(
        replayed >= 2,
        "only {replayed} regressions in {}",
        dir.display()
    );
}

/// #3151: the crash input's query, whose FROM filter is the literal `TRUE`.
/// Printed as `FROM TRUE ORDER BY`, it read back as the table `true`.
#[test]
fn test_roundtrip_from_true_filter_crash() {
    let query = "select -3 FROM +TRUE ORDER BY ( account )<0 DESC, x";
    let tree = parse(query).expect("parses");
    assert_eq!(
        from(&tree).filter,
        Some(Expr::Literal(Literal::Boolean(true)))
    );
    assert_eq!(
        print::query(&tree).as_deref(),
        Some("SELECT -3 FROM +TRUE ORDER BY (account) < 0 DESC, x ASC")
    );
    roundtrip(query).unwrap();
}

/// Every FROM filter that prints as one bare word, before every token after
/// which the parser reads such a word as a table name (a clause keyword, the
/// `)` closing a subquery, `;`, the end), prints with a `+` and reads back
/// as the same filter, not a table.
#[test]
fn test_roundtrip_from_bare_word_filters() {
    let filters = [
        ("+TRUE", Expr::Literal(Literal::Boolean(true))),
        ("+false", Expr::Literal(Literal::Boolean(false))),
        ("+NULL", Expr::Literal(Literal::Null)),
        ("+account", Expr::Column("account".to_string())),
        ("+café", Expr::Column("café".to_string())),
    ];
    let afters = [
        "",
        ";",
        " WHERE year = 2024",
        " GROUP BY account",
        " ORDER BY account",
        " HAVING TRUE",
        " LIMIT 1",
        " PIVOT BY account, year",
    ];
    let mut checked = 0;
    for (written, expected) in &filters {
        for after in afters {
            let query = format!("SELECT account FROM {written}{after}");
            let tree = parse(&query).unwrap_or_else(|e| panic!("{query}: {e:?}"));
            assert_eq!(from(&tree).filter.as_ref(), Some(expected), "{query}");
            assert_eq!(from(&tree).table_name, None, "{query}");
            let printed = print::query(&tree).expect("printable");
            assert!(printed.contains(" FROM +"), "{query} printed {printed}");
            roundtrip(&query).unwrap_or_else(|d| panic!("{d}"));
            checked += 1;
        }
        // Inside a subquery, where `)` follows the filter.
        let query = format!("SELECT * FROM (SELECT account FROM {written})");
        roundtrip(&query).unwrap_or_else(|d| panic!("{d}"));
    }
    assert_eq!(checked, filters.len() * afters.len());
}

/// A parenthesized bare word after FROM is a filter too (with a `Paren`
/// node), not a table or a subquery.
#[test]
fn test_parse_from_parenthesized_word_is_filter() {
    for (word, inner) in [
        ("TRUE", Expr::Literal(Literal::Boolean(true))),
        ("NULL", Expr::Literal(Literal::Null)),
        ("account", Expr::Column("account".to_string())),
    ] {
        let query = format!("SELECT account FROM ({word}) ORDER BY account");
        let tree = parse(&query).expect("parses");
        assert_eq!(from(&tree).table_name, None, "{query}");
        assert_eq!(
            from(&tree).filter,
            Some(Expr::Paren(Box::new(inner))),
            "{query}"
        );
        roundtrip(&query).unwrap();
    }
}

/// A FROM clause built from the pieces whose combination decides between a
/// table and a filter: a sign or none, a word, number, string or group, the
/// modifiers on either side, and what follows the clause, at the top level
/// or in a subquery.
///
/// The fuzz generator writes these too, but too rarely among everything
/// else for a stable-channel run of it to reach them (100,000 cases of it
/// did not reach #3151); this one reaches the bare-word filters on most
/// cases.
fn from_query() -> impl Strategy<Value = String> {
    let sign = prop::sample::select(vec!["", "+", "++", "+ ", "-", "NOT "]);
    let operand = prop::sample::select(vec![
        "TRUE",
        "true",
        "False",
        "NULL",
        "null",
        "account",
        "x",
        "_y",
        "café",
        "Total",
        "year",
        "1",
        "2024-01-01",
        "'a'",
        "(TRUE)",
        "(account)",
        "year = 2024",
        "account ~ 'Assets'",
        "#postings",
        "mytable",
    ]);
    let before = prop::sample::select(vec!["", "OPEN ON 2024-01-01 ", "CLOSE ", "CLEAR "]);
    let after = prop::sample::select(vec![
        "",
        " OPEN ON 2024-01-01",
        " CLOSE ON 2024-12-31",
        " CLOSE",
        " CLEAR",
    ]);
    let clause = prop::sample::select(vec![
        "",
        ";",
        " WHERE year = 2024",
        " GROUP BY account",
        " ORDER BY account DESC",
        " LIMIT 3",
        " PIVOT BY account, year",
    ]);
    (sign, operand, before, after, clause, any::<bool>()).prop_map(
        |(sign, operand, before, after, clause, nested)| {
            let from = format!("FROM {before}{sign}{operand}{after}");
            if nested {
                format!("SELECT * FROM (SELECT account {from}){clause}")
            } else {
                format!("SELECT account {from}{clause}")
            }
        },
    )
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(512))]

    /// Every FROM clause `from_query` builds that parses round-trips.
    #[test]
    fn test_roundtrip_from_clause_shapes(query in from_query()) {
        if let Err(divergence) = roundtrip(&query) {
            return Err(TestCaseError::fail(divergence));
        }
    }
}
