#![no_main]
//! Structured fuzz target for the BQL query parser.
//!
//! The bytes drive a query generator (`common/query_gen.rs`), so the fuzzer
//! explores combinations of BQL constructs rather than mostly invalid text.
//! Every generated query must parse to `Ok` or `Err` without panicking, and a
//! query that parses must print (`common/print.rs`) to text that parses back
//! to the same tree: the parser reads what the tree says, so precedence,
//! associativity, literals and clause order survive a round trip.

use libfuzzer_sys::fuzz_target;
use rustledger_query::parse;

#[path = "common/print.rs"]
mod print;
#[path = "common/query_gen.rs"]
mod query_gen;

fuzz_target!(|data: &[u8]| {
    let query = query_gen::query(&mut query_gen::Choices::new(data));
    let Ok(tree) = parse(&query) else {
        return;
    };
    let Some(printed) = print::query(&tree) else {
        return;
    };
    match parse(&printed) {
        Ok(reparsed) => assert_eq!(
            format!("{tree:?}"),
            format!("{reparsed:?}"),
            "\nquery:   {query:?}\nprinted: {printed:?}"
        ),
        Err(err) => panic!("printed query does not parse: {err}\nquery:   {query:?}\nprinted: {printed:?}"),
    }
});
