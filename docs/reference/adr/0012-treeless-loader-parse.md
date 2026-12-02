# ADR-0012: The loader converts clean items without building their tree

## Status

Accepted and implemented (December 2026, #3199). On by default in the
loader; `RLEDGER_TREELESS_PARSE=0` turns it off. Amends [ADR-0005](0005-cst-conversion-performance.md) (its
"single-pass converters: do not pursue" conclusion),
[ADR-0010](0010-line-checks-recorded-by-the-tree-builder.md) (a clean item's
verdict now also decides whether it gets a tree) and
[ADR-0011](0011-streamed-loader-parse.md) (a chunk can end before any item
the builder takes out of the tree).

**Amended by [ADR-0013](0013-direct-transaction-parse.md) (proposed):** a
plain transaction, price or balance is converted straight from its tokens,
before it is built even into the flat buffer, under the same conditions for
skipping the tree; `RLEDGER_DIRECT_PARSE=0` turns that off.

## Context

On hledger's benchmark shape at 10,000 transactions, single-threaded,
`rledger check` cost 387M instructions against Tackler's 178M. Of rledger's
~293M parse:

| Stage | Instructions |
|-------|-------------:|
| lexing (logos) | ~39M |
| building the lossless tree (`TreeBuilder::cached`, `finish_node`, emit functions) | ~95M |
| converting the tree into directives (`Conversion::chunk`, `convert_transaction`) | ~81M |

Tackler parses straight into its model in one pass, with no tree.

ADR-0005 declined a rewrite of the converters to walk the green tree instead
of the red one (about 20-25% off the parse) and dropped "single-pass
converters" as performance-neutral. Both measured CPU spent **on top of a
tree that was built anyway**. The tree itself (interning every token,
allocating every node, then every per-item pass of `Conversion::chunk`
walking it) was not on the table: the loader needed one, because the
converters read one. ADR-0011 then made the loader stream the tree a chunk
at a time, which removed it from peak memory but left every byte of it
built.

Since then, three things changed what removing the tree costs:

- The converters that carry the volume (transactions, prices, balances)
  already read **green** nodes only (`green::convert_transaction`,
  `convert_price`, `convert_balance`), with a red fallback for every shape
  they decline.
- The tree builder already reports each line, in the role it gave it, to an
  observer (ADR-0010), and the converter's checks run only where the
  recorder flagged a line. A clean item's checks do nothing.
- The builder already hands a sink each finished chunk (ADR-0011), so the
  loader's parse already decides, item by item, what happens to the tree.

## Decision

The loader's streamed parse builds each top-level item first into a flat,
reused buffer (`cst::flat::FlatItem`) instead of rowan nodes. If the item is
clean and of a shape the green converters take, it is converted straight
from that buffer; otherwise the buffer is replayed into the tree builder and
the item takes the tree path unchanged.

**The choice is the caller's.** The streamed parse takes `treeless` as a
parameter (`parse_streamed_without_occurrences`, `parse_streamed_parallel`);
the parser reads no setting of its own. The loader passes `true` unless
`RLEDGER_TREELESS_PARSE=0`, an escape hatch for bisecting a suspected
divergence, as `RLEDGER_STREAMING_PARSE=0` is for ADR-0011. A frontend for
another grammar brings its own builder and needs neither.

### One grammar, one converter

- **The builder's emit functions are generic over a `TreeSink`**
  (`start_node`, `token`, `finish_node`). `TreeBuilder` implements it (and
  every whole-tree caller monomorphizes to what it compiled to before);
  `FlatItem` records the same calls as a preorder array of
  `(text, kind, next)` entries. Which tokens form which node is decided in
  one place, the emit functions, for both.
- **The green converters are generic over a node view** (`GreenView`,
  `GreenTok`: kind, length, children, text). `&GreenNodeData` implements it,
  and so does a node of a `FlatItem`. The tree path and the tree-less path
  run the same `convert_transaction`, `convert_price` and `convert_balance`.
  No conversion rule is copied (AGENTS.md, Canonical-Function Discipline).
- **Replay is exact.** `FlatItem::replay` makes the same builder calls the
  emit functions made, so an item that falls back gets the tree it would
  have had.

### Which items skip the tree

`StreamedSink::try_direct` takes an item only when what `Conversion::chunk`
would do with it alone is known to be "push one directive, report nothing":

| Condition | Why |
|-----------|-----|
| a `TRANSACTION`, `PRICE_DIRECTIVE` or `BALANCE_DIRECTIVE` | the kinds with a green converter |
| its leading trivia is inside its node (not the file's first content) | its node is the item |
| the pending chunk does not end with an `open` | `open_body_holds_a_failed_line` reads into the next item (ADR-0011) |
| neither the pending chunk nor the item itself ends on a line that starts inside a multi-line string | `previous_line_is_a_gap` reads that string for the next item (ADR-0011, #3203) |
| no `report_no_metadata_continuations` line carried in | that line would be judged against this chunk |
| the recorder recorded nothing for it but column-0 comments: no flag, no walk trigger, no invalid date | every line check, the descendants walk and the invalid-date pass report nothing (ADR-0010) |
| its first content starts its line | `indented_directive_check` reports nothing |
| the green converter returns `Some` | the converter's own "plain shape" rule |

The item's comments come from the recorder (as the walk-free path already
takes them), and `dates_carry` is reset as a chunk with no error resets it.
Everything else in `Conversion::finish` reads the directives, the errors and
the source text, never the tree, and is unchanged. Before an item skips the
tree, the builder hands over the items pending before it as a chunk; after,
the next chunk is padded over it.

### Error parity

An item with anything to report is never converted without a tree: the
recorder's verdict (ADR-0010) is the gate, and every item it flags takes the
tree path with all its checks. The beancount error oracle and the
reconciliation run in `finish`, on the source, as before.

## Why ADR-0005's conclusion does not carry over

ADR-0005 measured two ways of spending less CPU **reading** a tree: fusing
the converters' accessor walks (neutral: the walks that found nothing were
cheap) and walking green instead of red nodes (a ceiling of 20-25% off the
parse, for a risky rewrite of `convert.rs`). Both kept building the tree.
Its own cost model put the tree's construction, and the passes that exist
only because a tree exists, outside what conversion tuning could reach ("not
reachable while keeping the lossless CST, by any amount of conversion
tuning").

This decision keeps the lossless CST for every caller that reads one, and
removes it only where nothing reads it: a clean item in the loader. It
rewrites no converter (they are made generic, not changed), and the risk
ADR-0005 weighed, two conversions drifting apart, does not arise: there is
one grammar and one conversion, and an item that is not clean gets the tree
exactly as before. What made the difference is ADR-0010 (a recorded verdict
per item, so "clean" is known without a tree) and ADR-0011 (a sink that
already decides, item by item, what happens to the tree).

## Consequences

Measured on `main` with #3198 and #3200, all single-threaded instruction
counts (cachegrind, `RAYON_NUM_THREADS=1`, `scripts/instr-bench.py`):

| Workload | Tree | Tree-less | Change |
|----------|-----:|----------:|-------:|
| hledger shape, 10K transactions (`check`) | 389.1M | 283.9M | -27.0% |
| hledger shape, 100K transactions (`check`) | 3.646G | 2.596G | -28.8% |
| `check/simple` | 257.2M | 181.4M | -29.5% |
| `check/investment` | 421.9M | 335.4M | -20.5% |
| `check/tagged` | 413.3M | 302.7M | -26.8% |
| `check/multicurrency` | 397.9M | 281.0M | -29.4% |
| `check/fifo` | 399.8M | 326.5M | -18.3% |
| `check/metadata` | 626.3M | 464.7M | -25.8% |
| `check/hledger` (100K) | 3.31G | 2.54G | -23.3% |
| `check/errors` | 281.8M | 269.0M | -4.6% |
| `check-json/errors` | 150.4M | 137.9M | -8.3% |
| `check/junkline` | 36.1M | 37.1M | +2.9% |
| `query/journal/simple` | 428.5M | 353.6M | -17.5% |
| `query/groupby/simple` | 308.6M | 232.3M | -24.7% |
| `query/groupby/investment` | 536.4M | 446.3M | -16.8% |

When it was built (before #3198 and #3200), the parse of the 10K hledger
journal went from 313M to 209M instructions:
the tree builder's interning and node allocation (about 67M) and the
per-chunk passes over the tree (about 75M) are gone for clean items, and
building the flat item costs about 40M. The flat-item instance of
`convert_transaction` costs what the green one did (48.3M against 48.9M).
What remains is the lexer (39M), the conversion itself, the recorder's line
checks (about 20M) and `Conversion::finish` (11M).

The tree path is unchanged: with `RLEDGER_TREELESS_PARSE=0`, every workload
is within -0.2% to +0.5% of `main` (the emit functions and the builder's `token` are
forced inline so the second instance does not change the first's inlining).
Error-heavy files pay for building a fallback item twice (flat, then the
tree), which the clean items around them more than repay except on a file
that is one long junk line (`check/junkline`, +2.9%).

Coverage on real ledgers (`examples/treeless_stats.rs`): 82.9% of the
61,019 top-level items of the compat corpus's 731 ledgers skip the tree, 57%
of the repository's test ledgers (small and error-oriented), and 99% of the
profile and hledger workloads. The rest of the compat items: kinds with no
green converter (`open`, `commodity`, `close`, `event`, ...: 8.6%), shapes
the green converter declines (a comment inside a transaction, arithmetic,
the deprecated `|`: 4.6%), items the recorder flags (3.0%), and the file's
first item or the item right after an `open` (1.0%). On the fuzz corpus 90%
of the items are unrecognized lines (`ERROR_NODE`), which take the tree.

Wall time, CPU time and peak RSS of `rledger check --no-cache` on the hledger
benchmark journals (`.github/bench/run_bench.py`'s shape), when it was built
(before #3198 and #3200), default threads,
medians of `hyperfine` runs (30, 15 and 5), against Tackler on the same
journals. The machine was shared and noisy (load 3 to 4), so a wall time
within ~10% is not a difference; the CPU times and instruction counts are
steadier.

| Size | rledger tree: wall / CPU / RSS | rledger tree-less: wall / CPU / RSS | Tackler: wall / CPU / RSS |
|------|------|------|------|
| 10K | 31 ms / 63 ms / 29 MB | 25 ms / 47 ms / 26 MB | 15 ms / 15 ms / 35 MB |
| 100K | 265 ms / 531 ms / 118 MB | 215 ms / 398 ms / 106 MB | 136 ms / 135 ms / 151 MB |
| 1M | 2.51 s / 4.82 s / 913 MB | 2.14 s / 3.65 s / 896 MB | 1.77 s / 1.77 s / 1107 MB |

Tackler is single-threaded; rledger's parse runs up to four regions at once
(ADR-0011), so its CPU time is above its wall time. Single-threaded, at 10K,
rledger tree-less costs 284M instructions on today's `main` against
Tackler's 178M (1.6x; 2.2x before ADR-0012 and #3198). The remaining gap is mostly outside the parse: booking and
validation (about 80M), the lexer (39M) and `Conversion::finish` (11M).

### Risks

- **Two shapes of every item exist in the loader.** An item takes one path
  or the other, and the result is held equal by the guards below, not by
  construction. A future pass that reads the tree in `Conversion::chunk`
  must state what it does for an item that has none: either the recorder
  flags the items it could report on (the ADR-0010 rule), or `try_direct`
  must refuse them.
- **Cross-item rules.** The four rules of ADR-0011 hold because a tree-less
  item starts a chunk boundary of its own: it never follows an `open` in the
  same chunk, carries no `report_no_metadata_continuations` line, and resets
  `dates_carry` as a clean chunk would. A fifth cross-item rule must be
  checked against this boundary too.
- **The generic emit functions are built twice** (tree and flat item). The
  tree instance compiles to what it did only because the builder's `token`
  is forced inline; a change that tips the inliner shows up as a tree-path
  regression in `instr-bench` (`format/metadata` was +1.1% before the fix).
- **Error-heavy input** builds each fallback item twice (+2.9% on a file of
  one long junk line).

### Next

Green converters for `open`, `close` and `commodity` would take the next
8.6% of real items off the tree, at no cost to the tree path: a kind joins
the tree-less path by having a green converter, nothing else.

## Guards

- `tests/streamed_parse_parity.rs` runs every comparison of the streamed and
  parallel parses with `treeless` off and on, each against the whole-tree
  parse, on the generated ledgers, the repository's ledgers and, in CI, the
  pinned fuzz and compat corpora; `test_treeless_parse_equals_tree_parse_*`
  compares the two settings with each other directly, and asserts that the
  tree-less path both skipped the tree and fell back.
- `fuzz_streamed_eq_whole` runs every one of its configurations in both
  settings.
- Debug builds convert every tree-less item again through the tree path
  (`debug_check_direct`: replay, `Conversion::chunk` on that item alone) and
  assert the same directive, starts and no error.

## Alternatives considered

- **A second, direct parser** (tokens to directives, as Tackler or the
  deleted `winnow` parser). Rejected: two grammars drift, which is what
  ADR-0003 removed.
- **Minimal green nodes for clean items only** (build a rowan node per item
  but skip the cache). Most of the tree's cost is the per-node and per-token
  allocation and the interning, which a green node needs either way.
