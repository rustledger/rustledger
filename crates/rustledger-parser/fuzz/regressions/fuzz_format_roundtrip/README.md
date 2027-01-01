# Regression inputs, kept in tree

Each file here once broke a property of `fuzz_format_roundtrip` (the
formatter round-trip oracle, see `fuzz_targets/common/format_roundtrip.rs`).
They live beside the fix rather than only in the durable fuzz corpus branch,
so losing that branch, or `cmin` pruning it, cannot resurrect a closed bug
(AGENTS.md, "Long-lived reference branches"). CI seeds this directory into the
target's corpus, and `tests/format_roundtrip_properties.rs` replays every file
under `fuzz/regressions/`.

Replay one:

```sh
cargo fuzz run fuzz_format_roundtrip regressions/fuzz_format_roundtrip/<file>
```

| file | what it caught |
|---|---|
| `leading-indented-comment` | `\t;\n\t+`: a file-leading indented comment was moved to column 0. rledger keeps bison's recovery after such a comment quiet, so the indented line after it is clean, and after a column-0 comment it is an error: formatting broke a clean file. |
| `eof-error-after-added-newline` | `/2229-2-3custom""+` (no final newline): the certifier placed the `unexpected end of file` error on the empty line after the newline the formatter adds, outside the item, and kept the whole file as written (ADR 0009). An error at the end of the text belongs to its last line of text. |
| `many-errors-certify-cost` | 4 KB with 1,172 parse errors: the certifier looked up every error line and every item's lines by rescanning the text, quadratic (10 s under the fuzzer). Lines are now looked up in an index. |
| `one-letter-cost-currency` | `1114-2-3#\n\tG:Ψ{1G\t}\n\0et`: the emitter wrote the cost `{1G\t}` as `{1 G}`. beancount lexes a lone capital only before a blank, so `G}` is an invalid token: the posting gained a parse error and the certifier kept it as written. A one-letter currency is now always followed by a blank (`{1 G }`, `{1 G , D}`, `G ,H`). |
| `comment-glued-to-a-tag-before-cr` | `2323-2-3##O;\0\0\0\0\0\r#.33\n\0` (#3612): the lexer ended a comment glued to a tag that ends in a capital (`#O;`) at a mid-line `\r`, taking the tag for a lone capital by its bytes, so `#.33` was a tag of its own. The emitter spaced the comment from the tag (`#O ;`), where the comment ran through the `\r` and took `#.33` with it: the comments changed and the certifier kept the line as written. The lexer now asks the token before the comment, not the byte. |
