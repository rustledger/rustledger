#![no_main]
//! Fuzz target for the BQL query parser.
//!
//! Any bytes, read as UTF-8 (lossily, so invalid input still reaches the
//! parser): `parse` must return `Ok` or `Err`, never panic or overflow the
//! stack, and an error's position must be a character boundary within the
//! query (callers slice the query at it to point at the error).

use libfuzzer_sys::fuzz_target;
use rustledger_query::parse;

fuzz_target!(|data: &[u8]| {
    let input = String::from_utf8_lossy(data);
    if let Err(err) = parse(&input) {
        assert!(
            input.is_char_boundary(err.position),
            "error position {} is not a character boundary of a {}-byte query: {err}",
            err.position,
            input.len()
        );
        assert!(!err.to_string().is_empty());
    }
});
