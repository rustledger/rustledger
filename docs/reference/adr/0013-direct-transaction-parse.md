# ADR-0013: The loader converts plain items straight from their tokens

## Status

Proposed (December 2026, an experiment). Amends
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

## Consequences

All counts are instructions, single-threaded unless noted.

### `scripts/instr-bench.py compare` against `main`

| Workload | `main` | direct | Change |
|----------|-------:|-------:|-------:|
| `check/simple` | 168.5M | 133.2M | -21.0% |
| `check/investment` | 315.9M | 263.1M | -16.7% |
| `check/tagged` | 264.1M | 213.5M | -19.2% |
| `check/multicurrency` | 263.7M | 213.9M | -18.9% |
| `check/fifo` | 312.2M | 263.1M | -15.7% |
| `check/metadata` | 410.1M | 356.7M | -13.0% |
| `check/hledger` (100K) | 2.39G | 1.84G | -22.8% |
| `check/errors` | 250.8M | 246.2M | -1.8% |
| `check-json/errors` | 129.7M | 125.1M | -3.6% |
| `check/junkline` | 31.7M | 31.7M | +0.2% |
| `query/journal/simple` | 323.2M | 287.8M | -11.0% |
| `query/groupby/simple` | 223.3M | 187.8M | -15.9% |
| `query/groupby/investment` | 429.1M | 376.3M | -12.3% |
| `format/*`, `check-warm/simple` | | | 0.0% |

### Callgrind, `rledger check --no-cache`, `RLEDGER_PARALLEL_PARSE=0 RLEDGER_BOOKING_THREADS=1`

PHASE_TABLE

### Coverage

COVERAGE

### Wall time against Tackler

WALL_TABLE

### What remains of the parse

PARSE_REMAINS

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
  second reading, but it means rewriting the builder, and it is out of scope
  for an experiment.
