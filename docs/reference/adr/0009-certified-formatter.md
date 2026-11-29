# ADR-0009: The formatter certifies its own output

## Status

Accepted and implemented: phase A (the certifier), phase B (one frame,
fixed-point idempotence) and phase C (range formatting on the driver, the
format-neutral frontend trait); see [Phase plan](#phase-plan).

## Context

`rledger format` (and every surface built on the same function: the LSP's
document and range formatting, the WASM and FFI `format` calls, `doctor
roundtrip`) makes five promises about its output:

1. **Meaning.** Beancount reads the output as it reads the input: the same
   directives, decimal scale included; the same errors on the same
   statements; the same comments in the same slots.
1. **Idempotence.** `f(f(x)) == f(x)`.
1. **No loss.** Text the formatter does not own (a line it cannot parse, a
   comment) is never deleted or altered.
1. **Canonical form.** A clean ledger has exactly one formatted form, a pure
   function of its parse tree (#1262, PR #1284; the gofmt-style design, kept).
1. **Range = whole.** Formatting a range gives what formatting the whole file
   gives, restricted to that range.

Only promise 4 held by construction. The others rested on a stack of
exceptions, each counting lines or bytes in its own frame: a pre-parse fold of
`\r\n` into `\n`; `RepairedLines`, which undoes the fold where the fold
repaired a broken line; `keep_bom_before_a_second`; `ErrorRanges::keep_cr` and
its BOM offset; the last-line newline rules; the string-aware
`crlf_to_lf_outside_strings` / `lf_to_crlf_outside_strings` scanners. Where two
of those frames disagreed, the formatter broke a promise, and the nightly
fuzzer kept finding such disagreements (#3084: an input that gained a `\n` on
every pass; its root cause was two token streams that disagreed about a
second BOM, fixed in #3085). An exhaustive sweep of short inputs found a
meaning bug of the same family: `2024-01-01 A; ` (a broken line without a
final newline) formatted to `2024-01-01 A;\n`, which reads a comment the
input did not have.

Each fix closed one disagreement. None closed the class: the promises were
properties of the interaction of the exceptions, checked only after the fact
by a test oracle (`fuzz/fuzz_targets/common/format_roundtrip.rs`).

## Decision

**The formatter checks its own output, item by item, and keeps as written any
item whose canonical form does not read back as the original did.** Three
stages:

1. **Classify.** Parse the source as written, once, in one frame (no text is
   rewritten before the parse: the lexer reads `\r\n` as a line ending and a
   stray `\r` run as trivia). Split the file into items: each top-level node of the tree
   (a directive, or a region the parser could not read) is one, and the text
   between them (blank lines, file-level comments, a BOM) is the separator.
   An item holding a parse error (reported, or quieted by bison's recovery
   window: `ParseResult` errors and `defect_spans`, the oracle-calibrated
   classification, not a second classifier) is **opaque**: copied byte for
   byte, from its first non-blank line to the end of its last one, that
   line's own line ending included. Every other item is **clean**: rebuilt by
   the canonical emitter.
1. **Emit.** Clean items through the existing canonical `emit_*` functions,
   unchanged; opaque items verbatim; the separator by the driver's spacing
   rules. The driver owns every byte it writes: the blank lines and comments
   between items, the final newline (not after an opaque last line, which
   would be a change to text it does not own), the leading BOM (dropped,
   unless a second BOM follows), and the line ending of every line it or the
   emitter writes, `\n` or, as an option, `\r\n` (the LSP on a CRLF
   document). The writer records the line endings it writes, so the emitter
   finds the end of a line it wrote without reading its output again, and
   no decision anywhere reads the text through a second lexer pass: one
   token stream, the tree's, is behind every one (the #3085 lesson). The
   walk records the output range of each item.
1. **Certify and demote.** Reparse the output and check, per item: the output
   holds exactly one node in the item's range (same boundaries); the item's
   directives, options, includes and plugins are the same (structural
   equality, plus decimal scale and sign and metadata key order, which
   `PartialEq` does not see: `same_directive`); its comment stream is the
   same (same text in the same slot); every line holding a reported error is
   kept verbatim and no line gains one that the input did not already hold
   (reported or quieted). An item that fails is **demoted** to opaque and the
   file is emitted again.
1. **Fixed point.** The certified output `y` is returned only if certifying
   `y` again gives `y`. Formatting `y` then runs that same certification
   first, gets its own input back, and returns it: `f(f(x)) == f(x)` holds by
   construction, not by the emitter's good behavior. When `y` is not a
   fixed point, the item at the first difference is demoted and `x`
   certified again; when that item is already opaque, `x` is returned.

Demotion only grows the set of opaque items, so the loop terminates. When a
failure cannot be pinned on an item the formatter can still demote (the item
is already opaque, or the failure is in the separator), the file is returned
unchanged. All-opaque is the identity, and the identity keeps every promise
trivially.

### One definition of "the same meaning"

The certifier's checks are a production version of the round-trip oracle, in
`crates/rustledger-parser/src/cst/certify.rs`: `same_directive`, the comment
stream, the error-line rules. The oracle calls the same functions (through
`#[doc(hidden)]` re-exports) to check whole files, so the product and its
tests share one definition (AGENTS.md, Canonical-Function Discipline).
Directives are compared structurally, not through `Debug` text: `PartialEq`
plus a walk of every decimal (`rustledger_core::visit::visit_numbers`,
compared by exact representation) and every metadata block's key order
(`visit_metadata`). Both walks are exhaustive matches, so a new field that
carries a number cannot be skipped silently.

### The certifier hides emitter bugs from users, not from us

A demotion means the canonical emitter produced something wrong. Users get
the safe output; the tests do not accept it:

- The fuzz target and the corpus sweeps (`format_roundtrip_properties`)
  require **zero demotions** (`__format_source_report`), so a fuzz find is
  still an emitter bug to fix.
- `test_format_exhaustive_short_inputs` runs every string of up to four
  symbols over the bytes the frame bugs were made of (a BOM, `"`, `\n`,
  `\r`, `\r\n`, `A`, `;`, `*`, a space, a date) and pins the inputs the
  certifier demotes in `tests/format_roundtrip_common/exhaustive_demotions.manifest`.
  The list may only shrink: a new entry is a new emitter bug, and a fix
  removes its lines. It is empty since phase B. Every input of the sweep
  must keep every promise.

### The frontend trait

The driver and the certifier (`crates/rustledger-parser/src/cst/certify.rs`)
name no grammar. A `Frontend` reads a text (`read`) and supplies, for a
reading:

- *segment*: `items`, the top-level items with their byte range, whether
  they are opaque (hold an error, or lie outside the range being
  formatted) and whether they have content; and `node_contents`, where each
  top-level node's content starts and ends, for the boundary check;
- *emit*: `emit`, the formatted text under a `Plan` (the items forced
  opaque), recording where each item went;
- *meaning*: `meanings` (each value with the span it was read from) and
  `same` (equality of two values), `comments` (the comment stream, with
  frontend-named structure markers), `errors` and `defects` (where reported
  and quieted errors start).

The beancount frontend is `Beancount` in `format.rs` (the emitter) and
`meaning.rs` (`same_directive`, the comment stream, the oracle hooks).
Everything about beancount's bytes stays in the frontend: the leading BOM
the parser strips, the CST frame, which nodes are directives.

The leading BOM keeps one rule in the frontend's emitter: it is dropped,
unless a second BOM follows it (the parser reads that one as text, and with
the first gone it would become the leading BOM the next pass drops). Making
it a certifier decision (drop it, and keep it only when dropping changes the
reading) was considered and not done: the BOM is in no item, so the
certifier would need a pseudo-item for it and a rule to blame it for the
failures no item explains, in the format-neutral driver, for a byte only one
grammar has. The rule is one condition on the tree's first token.

### Range formatting

Range formatting runs the same driver. The selection is snapped to the
top-level directives and comments it touches, as before (a snap covering an
unparsable region declines); then the whole text is formatted with every
element outside the snap copied as written, its spacing included, and its
items reported opaque. The replacement is the output between the unchanged
prefix and suffix. The result is certified and a fixed point, like the
whole file's, and equals whole-file formatting restricted to the range
(`range_format_equals_whole`: formatting a ledger one item at a time by
range edits ends where formatting it whole does). Text in no range (a gap
before the first directive, the leading BOM) is only normalized by
whole-file formatting.

### Prior art

- **Black** (Python) checks, in its default safe mode, that the reformatted
  AST is equivalent to the original and that a second pass is stable. On
  failure it refuses the whole file and reports an internal error.
- **rustfmt** leaves untouched what it cannot format (a macro it cannot
  parse, a line it cannot fit) and formats the rest.
- **gofmt** formats only what parses, and refuses a file that does not.

We certify like Black, but demote per item like rustfmt, and fall back to
Black's whole-file refusal (as the identity, not an error) only when no item
can be blamed. A broken file still formats around its broken lines, as it did
before (#1335, #2794).

### Costs

- **Time.** Certification reparses the output and formats it once more.
  Measured with `crates/rustledger-parser/benches/parser_bench.rs`
  (`format_source_vs_with_parsed`, 1000 transactions; before the certifier,
  phase A, phase B): `format_source` 4.0, 9.9, 8.6 ms;
  `format_source_with_parsed` 1.5, 7.1, 6.5 ms; the same ledger with CRLF
  line endings 17.0 ms in phase A (a second parse of the raw source),
  9.0 ms in phase B. The floor is one parse of the output and one emit of
  it beyond the uncertified cost. An input that
  is already canonical (format-on-save of a formatted file, `format --check`
  on a clean tree) is returned without certification, at the old cost:
  output equal to input reads as the input by being it.
- **Hidden bugs.** A demotion degrades the output silently (the item keeps
  its author's layout). The zero-demotion property of the fuzz target and
  the manifest ratchet keep such bugs visible to developers.
- **The checks can be too strict.** A failure the certifier cannot attribute
  returns the whole file unchanged. That is safe, but unformatted; the
  corpus pins it at zero.
- **What certification does not skip.** Five shortcuts were considered
  and rejected because the certifier could then accept a change of meaning:
  - *Not comparing an item whose formatted bytes equal its input.* Identical
    bytes need not read the same: the push stack (`pushtag`, `pushmeta`)
    reaches the transactions after it, and bison's recovery window quiets
    errors across items. A `pushtag` the emitter rewrote wrongly changes
    only the transactions after it, which may be byte-identical.
  - *Reparsing only the items that changed.* The same context crosses item
    boundaries, and the fixed point formats the whole output again, whose
    alignment is a property of the whole file.
  - *Comparing token streams without trivia instead of values.* The values
    read trivia: a comment is part of a posting's value, and a line break
    decides what is a posting. The stream is not provably as strong as the
    values it would stand in for.
  - *Reading the output's meaning from its tree instead of converting it.*
    The meaning compared is what the parse yields (directives, options,
    includes, plugins, errors), and the conversion is the one definition of
    it. Facts rebuilt from the green tree would be a second derivation of
    the same values, which can drift from the first without any check
    noticing (AGENTS.md, Canonical-Function Discipline). The output's parse
    already skips what the comparison does not read (the LSP's occurrence
    indices).
  - *Skipping the fixed-point pass when the certified output is what the
    second emit reads.* It always is: the pass is formatting `y` itself,
    `emit(read(y))`, compared with `y`. It reuses the reading certification
    made, so it costs one emit and no parse; skipping it would make
    `f(f(x)) == f(x)` a property of the emitter again rather than of the
    driver.

  The one shortcut kept is the whole file: output equal to input reads as
  the input by being it.
- **Freeing the two parses.** Dropping a parse walks every directive,
  posting, metadata value and tree node it holds; for the input's and the
  output's together that was 7-9% of `rledger format`. The certifier still
  makes both parses and checks everything they yield; only the freeing is
  skipped, and only where the process exits right after: the `rledger`
  binary, on the last file it formats
  (`__try_format_source_grouped_at_exit`, the output's parse through
  `Frontend::discard`). Every library entry point, `run_with_writer`
  (`ag-rledger`) and every file but the last still free them.

## Phase plan

- **Phase A** (0.25, #3086): wrap the existing formatter in the
  certifier and the demotion loop at the public entry points
  (`format_source`, `format_source_grouped`, `format_source_with_parsed`,
  `format_source_with_parsed_grouped`, `try_format_source*`, the LSP's
  document formatting). The frame exceptions stay; the certifier makes their
  disagreements safe.
- **Phase B** (done): segment the original bytes in one frame (no pre-parse fold),
  with the driver owning separators, the final newline, line endings and the
  BOM, and delete the exceptions (`RepairedLines`, `keep_bom_before_a_second`,
  `keep_cr`, the last-line rules, the string-aware scanners where nothing
  needs them). The LSP's CRLF-preserving mode becomes a driver option applied
  to the bytes the driver writes. Every decision reads the tree's one token
  stream (the #3085 lesson). Also: the fixed-point check replaced the
  phase-A idempotence check (a second emit with the same items forced),
  and opaque items are copied byte for byte (phase A trimmed their
  trailing blanks, folded their CRLFs and added a final newline, which is
  how `2024-01-01 A; ` gained a comment).
- **Phase C** (done): range formatting on the same driver, with the items
  outside the range forced opaque (deleting the separate range path), and the
  driver and certifier made format-neutral behind a frontend trait (segment,
  emit, meaning), beancount being the first frontend: other grammars (ledger,
  hledger) are planned. See [The frontend trait](#the-frontend-trait) and
  [Range formatting](#range-formatting). CI runs the ratchet as its own job
  (`Formatter certifier ratchet`, part of the `build` gate): the exhaustive
  sweep at depth 5, the corpus sweeps and the range property, each asserted
  to have run.

## Consequences

### Positive

- Promises 1-3 hold for every input by construction of the loop, not by the
  absence of a known counterexample: the worst outcome is an item, or the
  file, kept as written.
- The definition of "the same meaning" exists once, in production code.
- Phase B deleted the frame exceptions without risk to users: a mistake
  would have become a demotion the tests report, not corrupted output. The
  exhaustive sweep (every string of up to six symbols, 1.1M inputs) has no
  demotion left.

### Negative, and accepted

- Formatting a file that is not yet canonical costs about twice what it did
  before the certifier (more for the cached-parse entry).
- A demoted item is left unformatted without telling the user. The CLI and
  the LSP do not surface demotions yet.
