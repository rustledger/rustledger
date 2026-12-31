# Regression inputs, kept in tree

Each file here once broke `fuzz_query_execute` (a query the parser accepts
must execute against the target's ledger without panicking or hanging). They
live beside the fix rather than only in the durable fuzz corpus branch, so
losing that branch, or `cmin` pruning it, cannot resurrect a closed bug. CI
seeds this directory into the target's corpus, and
`tests/static_typing_complexity_test.rs` replays every file here in
`cargo test`.

Replay one:

```sh
cargo fuzz run fuzz_query_execute regressions/fuzz_query_execute/<file>
```

| file | what it caught |
|---|---|
| `timeout-5ac3636bf977854c2317c4b718590f8d2fb1ddda`, `timeout-6de3bac8b2e5a536154df59cc6ba8cfd50ee1503`, `timeout-b819d58799cc9eee39c5b5ee03a6da166a381eb6`, `timeout-db34ee32892537be37074372f1cb827cf8be5ab3` | libFuzzer timeouts: `SELECT dect(<dozens of comparisons>) - ...`, an unknown function of many comparisons as an arithmetic operand. Typing the call walked every combination of its arguments' bases (`bool`, `int`), `2^k` for `k` comparisons, so the query never finished (a regression from #3588, which typed arithmetic operands). It now fails at once with `no function matches "dect(bool, int, ...)" name and argument types`. |
