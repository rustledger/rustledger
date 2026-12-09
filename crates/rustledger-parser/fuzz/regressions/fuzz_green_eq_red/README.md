# Regression inputs, kept in tree

Each file here once broke an assertion of `fuzz_green_eq_red` (the parser's lossless
round-trip, see `fuzz_targets/common/lossless.rs`). They live beside the fix
rather than only in the durable fuzz corpus branch, so losing that branch, or
`cmin` pruning it, cannot resurrect a closed bug (AGENTS.md, "Long-lived
reference branches"). CI seeds this directory into the target's corpus.
`fuzz_parse` keeps the same files under its own directory.

Replay one:

```sh
cargo fuzz run fuzz_green_eq_red regressions/fuzz_green_eq_red/<file>
```

| file | what it caught |
|---|---|
| `crlf-hash-comment-2769` | A column-0 `#` comment on a CRLF line ran to the `\n`, so it also claimed the `\r` the `\r?\n` newline token starts at. The two tokens overlapped by a byte and the directive after the comment failed with P0012 (#2769, fixed in #2773). |
| `hash-comment-quote-2775` | A `"` in a column-0 `#` comment opened a multi-line string while the lexer skipped the comment token by token, so the directives after it vanished with no error and `rledger format` deleted them (#2775). |
| `org-heading-quote-2778` | A `"` in an org-mode `*` heading opened a string, up to the next `"` or the end of the file, while the heading line was tokenized, so the directives after it vanished with no error (#2778). The round-trip stays lossless here; the heading-line check in `common/lossless.rs` (no token on a column-0 `*` line runs past its end) is what fails. |

The three below are not crashes. Each kills a mutant of `cst/green.rs` that only this
target's durable corpus killed, so that `cargo test` kills it too: they are
replayed by `green_equals_red_on_fuzz_regressions` in
`tests/green_red_properties.rs`, which compares every file here green
against red. Minimized by hand from the corpus inputs that killed them.

| file | what it pins |
|---|---|
| `price-annotation-amount` | A price annotation's amount (`@ 4 USD`) is read from its `AMOUNT` node, once (the `== K::AMOUNT && !amount_present` test in `convert_price_annotation`): with the test inverted green dropped the price's amount where red kept it. |
| `arithmetic-price-annotation` | A price annotation whose amount is arithmetic (`@ 4 *`) makes green bail to red rather than keep a price without an amount (same test). |
| `orphan-sign-in-price-annotation` | `green_has_orphaned_amount_prefix` looks past a node that is not the amount (`@@ +`, no units): with `== K::AMOUNT` inverted it stopped at the price annotation and disagreed with red's `orphaned_amount_prefix`. |

Not a crash either: a seed so the corpus always holds escaped strings in every
value position, `custom` values included (the custom value walk once kept the
escapes verbatim where every other string was decoded):

| file | what it pins |
|---|---|
| `custom-string-escapes` | `\t`, `\n`, `\"`, `\\` and an unknown escape (`\u`) in `custom` values, a narration and a metadata value: green and red decode them alike. |
