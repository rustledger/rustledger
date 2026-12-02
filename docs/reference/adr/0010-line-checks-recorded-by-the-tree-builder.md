# ADR-0010: The tree builder records which lines the defect checks read

## Status

Accepted and implemented.

**Amended by [ADR-0011](0011-streamed-loader-parse.md):** in the loader's streamed
parse the converter takes the recorder's verdicts a chunk at a time
(`Recorder::take_chunk`). The builder reads the next item's tokens before an
item ends, so the walk triggers and the invalid dates are recorded as
positions, not flags, and split at the chunk's end.

**Amended by [ADR-0012](0012-treeless-loader-parse.md):** in the loader's
parse the recorder's verdict also decides whether an item gets a tree at all:
an item with nothing recorded (no flag, walk trigger or invalid date) is
converted without one, since every check would report nothing on it.

## Context

Since #2802 the converter holds every line of a ledger to beancount's
grammar: the transaction header rule (`txn_header`), the directive header,
posting and metadata rules (`directive_header`), the posting builder's checks
on a cost or a price, the transaction-body rule, repeated metadata keys, and
invalid dates. Each check was written as a pass over the finished CST: it
walked the tree again, re-collected a line's tokens (flattening `AMOUNT`,
`COST_SPEC` and `PRICE_ANNOTATION` nodes for a posting), and ran its rule. The
descendants walk, which collects the column-0 comments, the invalid tokens'
errors and three node-shape rules, was one more whole-tree pass.

All of that ran on every line of every file. On a clean ledger it found
nothing, and it was the largest part of the clean-path regression against
v0.24.0 (`rledger check`, 10,000 transactions: +17.6% on `simple`, +21.4% on
the metadata-heavy workload with #3105 and #3106 applied).

The tree builder (`cst::parser`) already cut each of those lines out of the
token stream and decided what each one is: it is the code that opens a
`POSTING` or a `META_ENTRY`. A check that re-derived the line from the tree
was a second reading of a decision the builder had made, the shape the
Canonical-Function Discipline (AGENTS.md) warns against.

## Decision

The builder reports each line, in the role it gave it, to a `BuildObserver`
(`cst::parser`): every token as it leaves the lexer, then per top-level item
its header line, each posting line, each metadata line (and whether it hangs
on a posting), each other transaction body line, and each `COST_SPEC`. The
lines are the builder's own token slices. `()` observes nothing and is what
`parse_structured` builds with, so the formatter, the LSP and every other
caller of the plain builder pay nothing.

The converter builds with `line_checks::Recorder`, which runs the **same**
canonical rules on those slices, once, and keeps only a verdict per
top-level item: which check could report there (`HEADER`, `POSTING`, `META`,
`BODY`, `DUP_META`), whether any `DATE` is not a calendar date, and whether
anything needs the descendants walk (an invalid token or a second BOM, a cost spec with a
shape defect or no closing brace, a link as a metadata value, a `custom` or
`pushmeta` directive). It also collects the column-0 comments by the walk's
own rule as the tokens go by.

The checks keep everything that decides **what** is reported (the errors
already on the line, the message, the span) and run where they did, on the
tree, but only for the items the recorder flagged. A clean ledger flags
nothing, so no check walks it again, and a lean parse
(`parse_without_occurrences`, the loader's) skips the descendants walk too.

A verdict is a superset: "a rule found something on this line". The check may
still report nothing there. Skipping an unflagged item therefore hides no
error, provided the recorder reads the same tokens the check reads, which is
pinned three ways:

- **One extraction.** Which tokens form a header or metadata line is one
  function each (`txn_header_tokens`, `header_line_tokens`), shared by the
  checks and the recorder.
- **Debug replay.** In debug builds every check still runs on every item the
  recorder did not flag, the descendants walk on every file it skipped, and
  each asserts it reports nothing (or, for the walk, exactly the comments the
  recorder collected). Every debug test run, and the debug corpus run, replays
  them.
- **Red parity.** The red parse path (`parse_red_only`) records nothing and
  runs every check and the walk, so the green/red parity tests
  (`green_red_properties`, `fuzz_green_eq_red`) compare the two paths in
  release builds; `lean_equals_red_on_generated_ledgers` does the same for
  the lean parse.

## Consequences

- The builder decides a line's role and the recorder reads that decision;
  nothing re-derives it from the tree for a clean line.
- The recorder is beancount's: it calls the beancount frontend's rules. The
  observer interface is the builder's, and the builder is the beancount
  frontend's too, so no format-neutral layer learns a beancount rule. A
  frontend for another grammar brings its own builder and observer, or none.
- A new line check must say which recorder flag gates it, and the recorder
  must set that flag wherever the check could report. The debug replay fails
  the first test that disagrees.
- Errors are unchanged: the checks, their order and their messages are as
  before. Output is byte-identical (no cache bump).
