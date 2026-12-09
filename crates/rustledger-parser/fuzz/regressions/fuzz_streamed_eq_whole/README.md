# Regression inputs, kept in tree

Each file here once made the streamed or parallel parse (ADR-0011, with and
without the tree-less parse of ADR-0012) report something other than the
whole-tree parse, the assertion of `fuzz_streamed_eq_whole`. They live beside
the fix rather than only in the durable fuzz corpus branch, so losing that
branch, or `cmin` pruning it, cannot resurrect a closed bug (AGENTS.md,
"Long-lived reference branches"). CI seeds this directory into the target's
corpus, and `cargo test` replays every file here through every streamed,
parallel and tree-less configuration
(`test_streamed_parse_equals_whole_on_fuzz_regressions` in
`tests/streamed_parse_parity.rs`).

Replay one:

```sh
cargo fuzz run fuzz_streamed_eq_whole regressions/fuzz_streamed_eq_whole/<file>
```

| file | what it caught |
|---|---|
| `date-gap-previous-item`, `no-metadata-line-in-next-item`, `open-bad-booking-fuzz`, `open-reads-next-item` | The cross-item rules of ADR-0011 (#3185). |
| `crash-642ba995dc6c5e08bb08b890ffdd8df28e8b1c6a`, `crash-9688096ec42932df8156b421955df60106cc6995`, `crash-cc7b5a3092a1d6f7452ed5997059ad53350d21a6`, `crash-f30f830a29e0d1411444ecf6854d60459ba0b86b` | An indented line with a bad date after a line that starts inside a multi-line string (`"` then `%"`). A chunk ended after the string's item, so `previous_line_is_a_gap` no longer saw the string, read `%"` as a column-0 comment, and kept the indented line's orphan-line error, an extra defect span. A chunk no longer ends on such a line (#3203). |
| `custom-string-escapes` | Not a crash: a seed holding escaped strings in `custom` values, a narration and a metadata value, so every streamed and tree-less configuration is checked to decode them as the whole parse does (the custom value walk once kept the escapes verbatim). |
