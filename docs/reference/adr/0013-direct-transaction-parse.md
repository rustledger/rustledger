# ADR-0013: The loader converts plain items straight from their tokens

## Status

Accepted and implemented (December 2026, #3208). On by default in the
loader; `RLEDGER_DIRECT_PARSE=0` turns it off. Amends
[ADR-0012](0012-treeless-loader-parse.md) (a plain item is not built at all,
not even into the flat buffer) and
[ADR-0010](0010-line-checks-recorded-by-the-tree-builder.md) (for such an
item the recorder is told only its tokens, not its lines).

## Context

With the tree-less parse (ADR-0012), the faster lexer (#3202) and #3204,
`rledger check --no-cache` on the 10,000-transaction benchmark ledger
(`r10000.beancount`, hledger's shape: 10,000 transactions, 10,000 prices,
1,000 `open`s), single-threaded, cost about 265M instructions, of which the
parse was 193M:

| Stage | Instructions |
|-------|-------------:|
| lexing | ~33M |
| building each item into the flat buffer (`emit_*`: `emit_posting_line` 15M, `emit_amount` 8M, `emit_through_terminator` 7M) | ~40M |
| the recorder's line rules (`Recorder::header`, `::posting`, ...) | ~20M |
| converting the buffer (`green::convert_transaction` 46.5M, `convert_price` 7.4M) | ~54M |
| chunking, `Conversion::finish`, the token window | ~45M |

Tackler parses the same journal in about 178M instructions for its whole
run, with a combinator parser that goes from text to its model in one pass.

For the items nearly every ledger is made of, three of those passes find
what the shape already says. The builder cuts the item into the nodes the
converter expects, the recorder's rules find no defect, and the converter
walks the buffer again to read values the builder has just passed over.

## Decision

The loader's streamed parse offers each item, before it is built at all, to
a direct parse (`cst::direct`). The direct parse reads the item from the
builder's token window, one token at a time, and returns its directive. It
returns `None` for any shape it does not read, and the item then takes the
tree-less path (or the tree) unchanged.

**The choice is the caller's**, as for ADR-0012. The streamed parse takes a
`StreamedBuild` (`Tree`, `Treeless`, `Direct`) instead of ADR-0012's
`treeless: bool`. The loader passes `Direct` unless `RLEDGER_DIRECT_PARSE=0`
(then `Treeless`) or `RLEDGER_TREELESS_PARSE=0` (then `Tree`). The parser
reads no setting. `Direct` is one more instance of the streamed parse
(`StreamedSink<STOPS, TREELESS, DIRECT>`), so the other two compile as
before.

### What it reads

```text
transaction : DATE WS flag (WS STRING){0,2} (WS (TAG | LINK))* [WS] NL line*
flag        : STAR | PENDING_KW | TXN_KW
line        : WS ACCOUNT [WS amount [WS cost] [WS price]] [WS [COMMENT]] NL
            | WS META_KEY token* NL
amount      : [MINUS] NUMBER WS CURRENCY
cost        : L_BRACE [WS] R_BRACE | L_BRACE [WS] comp ([WS] COMMA [WS] comp)* [WS] R_BRACE
comp        : NUMBER WS CURRENCY | DATE | STRING           (each at most once)
price       : (AT | AT_AT) WS NUMBER WS CURRENCY
price_dir   : DATE WS PRICE_KW WS CURRENCY WS NUMBER WS CURRENCY [WS] NL
balance_dir : DATE WS BALANCE_KW WS ACCOUNT WS NUMBER WS CURRENCY [WS] NL
```

The direct parse also requires all of the following:

- every currency has two or more characters;
- no string holds a line break;
- every number parses;
- a metadata line holds no link and passes the recorder's metadata rules;
- no metadata key repeats, and a posting does not write its own `filename`
  or `lineno`;
- a cost and a price on the same posting are in the same currency;
- the item's leading trivia is blank lines only, and a `price` or `balance`
  has none at all, because the green converter declines one there.

This is the rledger builder's own grammar, restricted. It is written from
`cst::parser`'s emit functions and the recorder's rules, not from beancount's
grammar files.

### Why it is the same result

The sink accepts a directly parsed item only under ADR-0012's conditions for
skipping the tree (`try_direct`), checked against the tokens:

- the item's node holds its leading trivia;
- the pending chunk may end before it (not after an `open`, nor on a line
  inside a string);
- no `report_no_metadata_continuations` line is carried in;
- its first content starts its line;
- it does not end on a line inside a string;
- the recorder recorded nothing in it at the token level (no invalid token,
  BOM or invalid date: `Recorder::is_clean`).

It is then committed exactly as a tree-less item is (`commit_direct`).

The direct parse matches the tree-less path on three counts:

- **The same nodes.** On these shapes the emit functions open a `POSTING`
  per `WS ACCOUNT` line, attach a metadata line to the open posting when it
  is indented at least as deep, and end the item at the first line that is
  not indented content. The direct parse takes the same decisions.
- **Nothing to report.** These lines are ones the recorder's rules pass:
  - the transaction header is grammatical;
  - a posting is `is_plain_posting`'s shape, with none of
    `posting_builder_error`'s cases;
  - a metadata line passes the recorder's own metadata rules, which the
    direct parse calls on the same tokens (`is_plain_meta_line`, else
    `first_meta_defect`, `unevaluable_meta_value` and
    `meta_number_beyond_precision`);
  - no key repeats.
- **The same values.** Every token becomes a value through the helper the
  green converter calls (Canonical-Function Discipline, AGENTS.md):
  - dates, numbers and signs: `parse_date_token`, `parse_decimal_token` and
    `negate_python`;
  - the header: `decode_string_token`, `txn_header::header_strings` and
    `green::flag_char`;
  - costs and metadata values: `cost_spec_from_tokens` and
    `meta_value_from_tokens`;
  - interned names and metadata maps: `ParseStrings`, `MetaKeys` and
    `drop_posting_location_keys`.

  The direct parse owns only which token is which, and the spans.

That is an argument, not a construction: the direct parse is a second
reading of the builder's grammar for a subset of it, which ADR-0012 rejected
in general ("two grammars drift"). It is held equal by guards (below), as
ADR-0012's two shapes of an item are. The subset is narrow, it never reports
an error, and any shape it does not read is `None`.

This is a deliberate exception to the Canonical-Function Discipline
(AGENTS.md, rule 2), documented at both sites: the module docs of
`cst::direct` and the comment above the emit functions in `cst::parser` name
each other, list the guards, and give the revisit condition. Revisit when the
emit functions change how they cut a transaction, posting or metadata line,
or when a line check is added to the recorder: the direct parse must then
follow, decline the shape, or be replaced by one grammar description both
paths are generated from.

## Consequences

All counts are instructions, single-threaded unless noted, measured against
`main` at d22836a (with #3206 and #3207), the base this was rebased onto.

### `scripts/instr-bench.py compare` against `main`

| Workload | `main` | direct | Change |
|----------|-------:|-------:|-------:|
| `check/simple` | 166.7M | 130.2M | -21.9% |
| `check/investment` | 313.2M | 259.3M | -17.2% |
| `check/tagged` | 262.2M | 210.5M | -19.7% |
| `check/multicurrency` | 261.2M | 210.3M | -19.5% |
| `check/fifo` | 309.7M | 259.5M | -16.2% |
| `check/metadata` | 408.6M | 354.1M | -13.3% |
| `check/hledger` (100K) | 2.35G | 1.80G | -23.7% |
| `check/errors` | 250.3M | 245.7M | -1.9% |
| `check-json/errors` | 129.3M | 124.5M | -3.7% |
| `check/junkline` | 31.6M | 31.6M | +0.03% |
| `check-json/junkline` | 45.2M | 45.2M | +0.02% |
| `query/journal/simple` | 321.3M | 284.7M | -11.4% |
| `query/groupby/simple` | 221.4M | 184.9M | -16.5% |
| `query/groupby/investment` | 426.5M | 372.6M | -12.6% |
| `format/*`, `check-warm/simple` | | | 0.0% |

### Callgrind, `rledger check --no-cache`, `RLEDGER_PARALLEL_PARSE=0 RLEDGER_BOOKING_THREADS=1`

| Ledger | Phase | `main` | direct | Change |
|--------|-------|-------:|-------:|-------:|
| `r10000` | whole run | 260.6M | 205.6M | -21.1% |
| `r10000` | parse (`parse_source`) | 193.1M | 138.0M | -28.6% |
| `r10000` | everything else | 67.5M | 67.6M | 0.0% |
| `r100000` | whole run | 2.388G | 1.837G | -23.1% |
| `r100000` | parse (`parse_source`) | 1.826G | 1.276G | -30.1% |
| `r100000` | everything else | 561.4M | 561.4M | 0.0% |

The off switch is the tree-less parse as it was: under
`RLEDGER_DIRECT_PARSE=0` the 10K run costs 260.65M against `main`'s 260.61M
(+0.02%), and the 100K run 2.3882G against 2.3878G (+0.02%).

**The gains stack with #3207's** (which skips re-interning the names a
one-file parse already shares). Before the rebase, against `main` at b7cb4f1,
this change took the 10K run from 264.7M to 210.8M and the 100K run from
2.424G to 1.885G. #3207 took `main` down by 4.1M and 36M. Across the same
rebase, this branch went down by 5.2M and 47M. None of #3207's gain was lost:
the direct parse hands out names from the same shared table (`ParseStrings`)
as the tree-less path, so #3207's skip applies to it as well. The
`parse_shares_names_drift_guard` test of #3207 now runs the direct builds
too.

### Coverage

`examples/treeless_stats.rs`, top-level items:

| Ledgers | Items | Direct | Tree-less (direct declined) | Tree |
|---------|------:|-------:|----------------------------:|-----:|
| `r10000.beancount` | 21,026 | 95.1% | 0 | 4.9% (the `open`s and `option`s) |
| `r100000.beancount` | 201,026 | 99.5% | 0 | 0.5% |
| `instr-bench` workloads `simple` through `tagged` | ~10,000 each | 99.9% | 0 | 0.1% |
| `instr-bench` `errors` | 2,335 | 65.4% | not split | not split |
| compat corpus (751 ledgers) | 61,466 | 75.8% | 6.9% | 17.3% |
| the repository's tracked ledgers (513) | 4,349 | 56.8% | 0.3% | 43.0% |

Of the items the tree-less path would take without a tree, the direct parse
reads 100% on the benchmark ledgers, 91.7% on the compat corpus and 99.5% on
the repository's ledgers. The compat items it hands on are shapes outside
the grammar above (for example one-letter currencies, posting flags,
<span v-pre>`{{ }}`</span> total costs, negative cost numbers). Which shapes they are was not
measured; it is the place to look for more coverage.

### Wall time against Tackler

`hyperfine -N`, release build with `mimalloc` (what ships), default threads,
`rledger check --no-cache` against
`tackler --config tackler.toml --input.file` on the same journals, means of
30 runs (10K) and 15 runs (100K), `main` at d22836a. The machine was shared
but quiet at the time (load about 1.5-2.6 on 16 cores).

| Size | `main` | direct | Tackler |
|------|-------:|-------:|--------:|
| 10K | 20.8 ± 0.8 ms (user 29.8 ms) | 20.0 ± 1.0 ms (user 26.1 ms) | 16.8 ± 0.8 ms (user 13.1 ms) |
| 100K | 138.2 ± 4.0 ms (user 240 ms) | 123.0 ± 3.4 ms (user 197 ms) | 134.6 ± 1.0 ms (user 122 ms) |

At 100K rledger is now faster than Tackler in wall time (on more than one
core); at 10K the difference to `main` is within the noise, and both carry
about 24 ms of system time that Tackler does not (3.5 ms), which this change
does not touch. Single-threaded, rledger's whole 10K run is now 206M
instructions against Tackler's 178M (1.16x, from 1.46x on this `main`).

### What remains of the parse

Of the 138M left at 10K (the parts measured before the rebase; the rebase
moved the parse by 1M):

| Part | Instructions |
|------|-------------:|
| the lexer | ~33M |
| the direct parse | 44M |
| the token window and item loop | ~20M |
| the sink: commits, `take_chunk`, chunking the `open`s | ~16M |
| the recorder's per-token pass | ~6.5M |
| `Conversion::finish` | 6.7M |

Most of the direct parse's 44M is the values themselves, which every parser
pays: dates, decimals, interned names, and the directive's allocations. The
walk itself is about 4M. Two dates are still parsed twice (once by the
recorder's token pass for its invalid-date check, once for the value), about
2.8M. The goal set before this work, a parse of 110-130M, is not reached.
What is left is mostly not structure: the lexer, the per-token window, and
the values.

### Risks

- **A second reading of the grammar.** If the emit functions change how
  they cut a line, the direct parse must change with them, or decline that
  shape. The debug replay fails the first test that disagrees, and the
  property and fuzz comparisons catch a release-only difference.
- **A recorder rule that the direct parse does not call.** A new line check
  must state what it does for a directly parsed item. Either the direct
  parse calls it, or the item's shape is one the check provably passes
  (ADR-0010's rule, one level further).
- **A late decline costs twice.** An item the direct parse reads most of and
  then declines is built again by the tree-less path. Before metadata lines
  were read by the recorder's rules, a numeric metadata value cost
  `check/metadata` +15.7% this way. A shape that is common and declined late
  should be read, or declined early.

## Guards

- **Debug replay.** In debug builds every directly parsed item is also:
  - built into a flat item by the emit functions, with a fresh recorder,
    which must end where the direct parse did and record nothing;
  - converted by the green converter, which must give the same directive;
  - converted by the tree path (`debug_check_direct`), which must give the
    same directive, the same starts and no error.

  Every debug test run replays it.
- **`tests/streamed_parse_parity.rs`** runs every comparison at all three
  settings, each against the whole-tree parse, on the simple cases, the
  generated ledgers, the repository's ledgers and, in CI, the fuzz and
  compat corpora. Three tests compare the settings with each other directly:
  - `test_direct_parse_equals_treeless_parse_on_generated_ledgers`, a
    property test of direct against tree-less and against the tree;
  - `test_direct_parse_equals_treeless_parse_and_reads_plain_items`, which
    asserts that the direct parse both read items and handed some on;
  - the simple-case test, which asserts that the direct parse ran.
- **`fuzz_streamed_eq_whole`** runs every configuration at all three
  settings.

## Alternatives considered

- **Keep the flat buffer, skip only the recorder.** The emit functions and
  the second walk of the buffer are most of what this removes. The recorder
  alone is about 20M of the 54M saved.
- **A complete second parser** (tokens to directives for every shape,
  errors included, as Tackler's). Rejected for ADR-0003's and ADR-0012's
  reason: two full grammars drift. The subset here reports no error and
  declines what it does not read, so the full grammar keeps a single
  definition.
- **Generate both from one grammar description.** That would remove the
  second reading, but it means rewriting the builder, out of proportion to
  this change. It is the revisit condition below.
