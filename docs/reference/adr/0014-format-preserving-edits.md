# ADR-0014: Format-preserving edits change one entry and certify the result

## Status

Accepted; the core is implemented as an internal library,
`rustledger-edit` (`publish = false`), with no CLI or other user-facing
surface. Roadmap decision P7 (a staged core, exposed over WIT once an
outside consumer needs it), narrowed: library first, internal; see
[No user-facing surface yet](#no-user-facing-surface-yet).

## Context

Everything that writes to a ledger today either appends (`rledger add`,
`rledger extract`) or rewrites the whole file (`rledger format`, `split`,
`merge`). What the next steps need is narrower and harder: change ONE entry
of a hand-kept file and leave everything else exactly as the user wrote it.
Merge-on-re-extract (step 2 of the agreed order) has to update an imported
transaction in place; a GUI or an editor action has to set a metadata key or
fix an amount; none of them may touch a comment, a blank line, an
indentation choice, a tab, a CRLF line ending, a BOM or a missing final
newline anywhere else in the file.

The parser already has what this needs. Its concrete syntax tree is lossless
(the tree's text is the file, byte for byte), and its Directive-Terminator
Rule (`rustledger_parser::cst`, the `trivia` module) says exactly which text
an entry owns: its content, its same-line comment, its body lines, its
terminating newline; NOT the comments and blank lines above it, which lead
it but belong to the file. The formatter's canonical renderer
(`canonicalize_directives`) writes a new entry the way `rledger format` and
`rledger add` would, and the formatter's meaning check (`same_directive`,
ADR-0009) says when two directives mean the same thing.

## Decision

### Operations: a minimal core

| Operation | Text written | Text touched |
|-----------|--------------|--------------|
| `Insert { entry, side }` | the entry, canonical, with a blank line between it and its neighbours | nothing: a pure insertion at a line start between entries |
| `Replace { entry }` | the entry, canonical; refused if the entry has comments inside it | the target entry's own text |
| `Delete` | nothing | the target entry's own text |
| `SetMeta { key, value }` | the value (existing key), or one `key: value` line | the value's tokens, or nothing (insertion inside the entry) |
| `RemoveMeta { key }` | nothing | that metadata line |
| `SetPostingAmount { posting, amount }` | the amount | the posting's amount tokens (or nothing, for an auto posting) |

`Insert` before an entry goes above the comment lines directly over it (no
blank line between): they describe that entry and stay with it. `Delete`
and `Replace` leave those comments where they are.

`Replace` refuses an entry with comments INSIDE it (a same-line comment on
its header, a posting or a metadata line, or a comment line among its
postings and metadata), with `EditError::InnerComments` naming their lines.
The replacement is rendered from a value, which holds no comments, so they
would be lost; a format-preserving edit never drops what the user wrote
without being asked. A caller that wants to change such an entry uses the
finer operations, which keep the comments, or removes the comments first.

Rendering reuses the canonical functions, never a copy: whole entries through
`rustledger_parser::format::canonicalize_directives`, metadata values through
`rustledger_core::format::format_meta_value`, amounts through
`format_amount_with`. A new line takes the file's habits where the file shows
them: the entry's line ending (CRLF in a CRLF file, never inside a
multi-line string, where a line break is the value), the indent of the
entry's existing metadata or postings.

### Addressing is pluggable

An edit names its entry through the `Address` trait, which resolves to one
of the file's entries. Today an entry is named by where it is: `ByteOffset`,
`Line`, or `SpanStart` (the span a parse or a load reported for the
directive, so a caller holding a loaded directive can name it). Stable
identity per decision S3 (written ID, then registered source IDs, then rule
identity, then content hash with a stored fingerprint, a mismatch reported
stale and never rebound) is one more `Address` implementation; the engine
and the grammars do not change for it.

### The byte guarantee is structural, and the meaning is certified

The engine (`rustledger_edit::apply`) is grammar-neutral:

1. The grammar parses the file. A file with parse errors is refused, as
   `split`/`merge` refuse one: which text belongs to which entry is only
   known for text the parser understood.
2. The address resolves to entry *i*.
3. The grammar plans ONE text edit (a byte range and its replacement).
4. The engine refuses the plan unless its range lies inside entry *i*'s own
   text, or, for an insertion, is an empty range at a line start inside no
   entry. This check does not trust the grammar: a grammar bug cannot touch
   a byte outside the entry.
5. The engine splices the edit in. Everything outside the range is the
   source's bytes, by construction; `Edited` reports the old and new range.
6. The grammar certifies the result: it parses cleanly, and its entries are
   the original entries with exactly the requested change applied, compared
   with the formatter's `same_directive` (decimal scale and metadata order
   included). An edit that does not certify is refused, and nothing is
   written. This catches what text-level reasoning cannot, such as an entry
   inserted inside a `pushtag` block, which would silently gain the tag.

A property test (`crates/rustledger-edit/tests/edit_properties.rs`) draws
random ledgers from the formatter's generator (every directive kind,
comments in every slot, tabs, sloppy spacing, CRLF, BOM, no final newline)
and random edits, and asserts: every byte outside the reported range is
unchanged, the range lies inside the target entry (or is an insertion point
between entries), and the result re-parses to the expected directives.

### Per-grammar: a `Grammar` trait

What an operation becomes as text, and what the edited file must mean, is
the grammar's: `Grammar` (`parse`, `plan`, `certify`, with associated
`Entry`, `MetaValue` and `Amount` types) is all a grammar implements.
`Beancount` is the first implementation, over `rustledger-parser`'s CST.
A ledger or hledger grammar is another implementation, with its own entry
type; the engine, the addresses and the byte guarantee are shared. This is
the same split as the formatter's format-neutral `Frontend` trait
(ADR-0009, `cst/certify.rs`): the two are siblings rather than one trait
because the formatter certifies a whole file item by item and the editor
certifies one change; if a second grammar implements both, merge them then.

### Multi-file ledgers

An edit applies to one file, the one holding the entry. A loaded
directive's span is in its own file's byte frame, so a caller passes that
file's text with `SpanStart`; an insertion goes to whichever file the caller
names (beancount gives a new entry no home by itself). Nothing here reads
or writes files: the engine is text in, text out, and whoever calls it
does the I/O.

### A crate of its own

`rustledger-edit` is a new crate rather than a module of
`rustledger-parser`:

- the parser crate is beancount's frontend; the engine, the `Grammar` and
  `Address` traits and the byte guarantee name no grammar, and a second
  grammar must be able to plug in without depending on beancount's parser
  (pluggable parsing);
- addressing will grow past what a parser knows (S3 identity needs source
  IDs and rule identities, which come from the importer and the loader), so
  the crate will depend on more than the parser, and the parser must not;
- one direction of dependency: `rustledger-edit` → `rustledger-parser` →
  `rustledger-core`, and its consumers (the LSP first) → `rustledger-edit`.

It is `publish = false`: nothing published depends on it yet, so it needs no
crates.io release (and no hand-published first version). It becomes
publishable when a published crate depends on it.

### No user-facing surface yet

The library has no CLI, no LSP command, no WASM or WIT export of its own.
Two reasons:

- **The tool does not write the journal** (decision S3). A command that
  rewrites the user's file is a different product decision from a library
  that computes an edit; it waits until that decision is taken for it.
- **Line or offset addressing is too weak for a user-facing surface.** A
  line names whatever is on that line now: run the same command after an
  unrelated edit above it and it changes a different entry. A surface for
  users waits for S3 stable identity (written ID, source IDs, rule identity,
  content hash with fingerprint), which will be an `Address`.

**Edits as data** is the intended shape of any future user-facing surface:
it returns the planned `TextEdit` (or a diff) for the caller to review and
apply, rather than writing the file itself. `Edited` already reports the
exact byte ranges, so this needs no change to the engine.

First consumers, in order:

1. **LSP code actions.** Where a handler builds its `TextEdit`s by hand for
   an operation this crate provides (adding or changing metadata, a posting
   amount, inserting an entry), it calls `apply` and returns the edit
   instead. A follow-up, not part of the PR that adds the crate.
2. **Ingestion merge-on-re-extract** (step 2 of the agreed order): updating
   an imported transaction in place, addressed by its source ID once S3
   lands.

## Consequences

- Every edit leaves the rest of the file byte-identical, checked by the
  engine on every call and by the property test on random ledgers.
- An edit the parser would read back differently from what was asked is
  refused rather than written.
- A file with parse errors anywhere cannot be edited yet.
- `Replace` cannot change an entry that has comments inside it.
- Nothing user-facing changes: the crate is internal until its consumers
  land.

## Deferred

- Stable identity addressing (S3) as an `Address`.
- Batches: several edits in one call, certified once (each call reparses
  the file, so N edits cost N parses).
- Editing a file that has parse errors elsewhere (certify only the edited
  entry's neighbourhood against the same errors).
- `Replace` that carries an entry's inner comments over to the
  replacement (by matching postings and metadata lines), instead of
  refusing.
- Posting-level metadata, adding and removing postings, cost and price
  edits, tags and links, payee and narration.
- `Insert` by date (after the last entry on or before the new entry's date)
  and into the right file of a multi-file ledger.
- `Insert`/`Replace` inside a `pushtag`/`pushmeta` block (refused today by
  certification).
- LSP code actions calling `apply` where they now build `TextEdit`s by hand
  (the first consumer; a follow-up).
- Any user-facing surface (CLI, WIT / component, WASM), after S3 identity,
  in the edits-as-data shape.
- Re-aligning the amount column of the other postings after
  `SetPostingAmount` (deliberately not done: it would touch other lines).
