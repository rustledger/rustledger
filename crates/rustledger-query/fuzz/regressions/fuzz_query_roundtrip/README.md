# Regression inputs, kept in tree

Each file here once broke an assertion of `fuzz_query_roundtrip` (a parsed
query must print back, through `fuzz_targets/common/print.rs`, to text that
parses to the same tree). They live beside the fix rather than only in the
durable fuzz corpus branch, so losing that branch, or `cmin` pruning it,
cannot resurrect a closed bug. CI seeds this directory into the target's
corpus.

The input is the generator's choice bytes, not query text; the panic message
shows the query they generate.

Replay one:

```sh
cargo fuzz run fuzz_query_roundtrip regressions/fuzz_query_roundtrip/<file>
```

| file | what it caught |
|---|---|
| `from-filter-bare-column` | `select flag FROM +account ORDER BY 0 * account`: a FROM filter that is a bare column printed as `FROM account`, which reads as a table name. The printer now writes such a filter with the unary `+` the tree drops. A printer bug; the parser reads both texts as it did before. |
