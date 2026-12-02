# ADR-0011: The loader parses a file a chunk of items at a time

## Status

Accepted and implemented (#3185); parallel regions (#3191). Amends [ADR-0005](0005-cst-conversion-performance.md)
(what the loader's parse keeps in memory) and
[ADR-0010](0010-line-checks-recorded-by-the-tree-builder.md) (the recorder's
verdicts are split by chunk).

**Amended by [ADR-0012](0012-treeless-loader-parse.md):** a clean item is
converted without a tree. The builder hands over the chunk pending before
such an item, and pads the next chunk over it; the cross-item rules below
hold at that boundary too (ADR-0012, "Which items skip the tree").

## Context

The loader parsed each file the way every other caller does: the tree builder
built the whole file's lossless tree, then the converter walked it into the
`ParseResult`. At the end of conversion the whole green tree and every
converted directive were alive together, and that was the heap peak of
`rledger check`. On the 100,000-transaction journal of hledger's benchmark
shape (`check/hledger` in `scripts/instr-bench.py`) the peak was 194 MB, of
which the tree was 79 MB (about 790 bytes a transaction, 0.8 GB at a million),
and freeing the tree at the end cost 77M instructions.

Only the formatter (ADR-0009) and the LSP need a file's whole tree. `check`,
`query`, `report` and the other loader users read the directives, errors,
options, includes and plugins, never the tree. ADR-0005 declined to rewrite
the converters for CPU time; this ADR is about memory, and rewrites none of
them.

## Decision

The loader's parse (`rustledger_parser::parse_streamed_without_occurrences`)
converts the tree a **chunk** of top-level items at a time, as the tree builder
finishes them, and drops each chunk's tree after it is converted. Every other
caller (`parse`, `parse_without_occurrences`, `parse_structured`, the
formatter, the LSP, WASM and FFI formatting) still builds the whole tree.

### Design

- **The builder hands chunks to a sink.** `cst::parser::ChunkSink` is a
  parameter of the builder with a no-op implementation, `()`, which every
  whole-tree caller passes (its code is compiled out). Between two top-level
  items, once the items built since the last chunk span at least the chunk
  size, the builder takes the root's finished children out
  (`TreeBuilder::take_top_level`) and hands them over as a tree of their own.
- **A chunk keeps its offsets.** A chunk's root is a `SOURCE_FILE` whose
  first child is a `PAD` node (`SyntaxKind::PAD`) as long as all the text
  before the chunk, built from shared leaves (`cst::parser::Padding`, a few
  dozen children whatever its length). Every node in the chunk therefore has
  its offset in the whole file, and every converter and check reads a chunk
  exactly as it reads the whole tree. No conversion logic is duplicated: the
  whole-tree parse is the same code run on one chunk.
- **Conversion is split in two.** `convert::Conversion::chunk` runs every
  pass that reads a tree (the descendants and top-level walks, the directive
  converters and their line checks, the invalid-date, no-metadata and
  repeated-metadata passes) and appends its results; `Conversion::finish`
  runs what needs the whole file's directives and errors (the push/pop
  replay, the error order, the reconciliation with beancount's errors, the
  span fixup). A chunk's errors are collected apart and appended, so the
  stable sort by position in `finish` orders a streamed parse's errors as it
  orders the whole tree's.
- **The recorder's verdicts are split by chunk** (amends ADR-0010). The
  builder reads the next item's tokens before an item ends, so the recorder
  records the walk triggers and the invalid dates as positions, not flags,
  and `Recorder::take_chunk(end)` takes out what lies before the chunk's end.
- **State that outlives a chunk is detached from it.** The push and pop
  directives are kept as nodes of their own (`SyntaxNode::new_root` of their
  green node) with their span; the span fixup keeps each directive's start,
  content start and end instead of its node. Nothing holds a chunk's tree
  once it is converted.
- **The builder's token cache is bounded.** The cache that shares equal
  tokens and small nodes (`tree_builder::TreeCache`) keeps every distinct
  token it has seen alive, which in a streamed parse would be most of the
  tree's text again. It is emptied between chunks once it holds more than the
  bound. Sharing decides memory only, never output.

The streamed `ParseResult::syntax_root` is an empty `SOURCE_FILE`, so the
tree-reading `ParseResult` methods (`alignment`, `is_currency_flag_at`,
`is_stray_bom_at`) have nothing to read. The loader calls none of them, and no
`ParseResult` leaves the loader.

### Cross-item rules

Most passes read one top-level item. Five read past it, and each is carried
across the chunk boundary:

| Rule | Reads | How the boundary preserves it |
|------|-------|-------------------------------|
| `open_body_holds_a_failed_line` (an `open` with an invalid booking method) | the tokens after the `open`, into the next item (`next_token()`) | a chunk never ends right after an `open` (comments at both sites) |
| `report_no_metadata_continuations` | the line after an `option`, `pushtag`, ... header, which can be the next item | a line past the chunk's end is carried to the next chunk and decided against its errors (the header's errors are judged in its own chunk) |
| `report_invalid_dates` / `previous_line_is_a_gap` | errors on the line before an indented line, which can be the previous item | each chunk hands the next the starts of its errors that swallow the next line, as the pass would have seen them |
| `report_invalid_dates` / `previous_line_is_a_gap` (#3203) | the multi-line string the line before an indented line starts inside, and the line that string starts on, which can be the previous item's | a chunk never ends after an item whose last line starts inside a multi-line string (`parser::last_line_starts_in_a_string`) |
| the line-check recorder (ADR-0010) | the next item's tokens, read ahead by the builder | positions, split at the chunk's end (above) |

The tag and metadata stacks (`pushtag`/`pushmeta`), the oracle's
reconciliation and `directives_beancount_drops` need no carrying: they run in
`finish` or on the source text.

**Rule for future passes.** A pass that reads anything outside the top-level
item it is converting (a sibling node, `next_token`/`prev_token` across a
node's end, an error on another item's line, a whole-file flag) must be
checked against the streaming boundary: either it runs in `finish`, or what it
reads is carried from chunk to chunk like the rules above. The guards below
run every item boundary as a chunk boundary, so such a pass fails them unless
it is carried.

### Defaults

Chosen from a sweep on the 100k hledger and metadata journals (peak RSS,
instructions under cachegrind):

| Setting | Value | Why |
|---------|-------|-----|
| Smallest chunk (`STREAMED_CHUNK_BYTES`) | 2 KiB of source | Peak RSS is flat from 1 KiB to 64 KiB chunks (116 to 121 MB on hledger 100k). Instructions are lowest at 1 to 2 KiB (most likely because a small chunk is converted while its tree is still in cache): on hledger 100k at the 16k bound, 4.26G at 2 KiB, 4.30G at 4 KiB, 4.33G at 64 KiB. One item per chunk costs about 8% more (each chunk pays for its root, padding and recorder split). |
| Token-cache bound (`STREAMED_MAX_CACHED_TOKENS`) | 16,384 tokens | Peak RSS falls with the bound down to 16k (hledger 100k: 134 MB unbounded, 121 MB at 64k, 116 MB at 16k; metadata 100k: 241, 204, 201 MB) and no further at 4k, which re-creates more tokens (+0.8% instructions). |

Both are constants of the parser, not settings: the sweep found no workload
that wants another value.

### Guards

- `tests/streamed_parse_parity.rs` compares every observable of the
  `ParseResult` (directives with spans, errors in order, options, includes,
  plugins, comments, warnings, the BOM flag, the defect spans) between the
  streamed and the whole-tree parse at four settings, the smallest one item
  per chunk with the token cache emptied after each: on generated ledgers
  rich in the cross-item constructs (a property test, every `cargo test`),
  on the repository's ledgers, and in CI on the pinned fuzz corpus and the
  compat corpus (`STREAMED_PARITY_DIRS`, the `parse-error-parity` job in
  `compat.yml`).
- `fuzz_streamed_eq_whole` (cargo-fuzz, `fuzz.yml`) does the same on fuzz
  input at every item boundary; its corpus starts from the parser fuzz
  corpora and the in-tree seeds of the divergences the spike found.
- Debug builds still replay every check the recorder skipped (ADR-0010), now
  per chunk.
- `RLEDGER_STREAMING_PARSE=0` makes the loader build the whole tree, a
  debugging escape hatch for bisecting a suspected divergence, not a setting.

### Parallel regions (#3191)

A file's regions are parsed on several threads, on by default for a file of
two of the smallest regions (128 KiB) or more.

**Regions.** `parse_streamed_parallel` (`cst/convert/parallel.rs`) cuts the
stripped text into regions of `parallel_region_bytes(len)`: an eighth of the
file (`PARALLEL_REGIONS_PER_FILE`), at least `PARALLEL_MIN_REGION_BYTES`
(64 KiB) and at most `PARALLEL_REGION_BYTES` (512 KiB). A byte scan
(`region_starts`) puts each cut at a likely item boundary: right after a
transaction's last indented line, with only blank and column-0 comment lines
before the next dated line. Such a boundary carries nothing: it is not after
an `open`, nor after a directive whose next line
`report_no_metadata_continuations` reads. Each region runs the streamed parse
above unchanged: the same builder, recorder and `Conversion::chunk`, started
at the region's start (the lexer at a line start, `seen_first_content` set,
the first chunk padded to the start) and stopped at the first item boundary at
or past the next region's start (`ChunkSink::stop_at`). The regions' results
are appended in order and `finish` runs once, as for one region. No converter
is copied.

**Speculation, validated by the merge.** A region's parse assumes that its
start is an item boundary of the whole parse and that nothing is carried into
it. The merge checks both against the region before: the previous region
must have stopped exactly at this one's start, and left `dates_carry` and
`no_meta_carried` empty (`Conversion::carries_nothing`). When either fails,
the region's result is dropped and the region is parsed again from where the
previous one really stopped, with what it really carries, on the merging
thread. The scan therefore decides only how much runs in parallel, never the
result. A region also never stops right after an `open` or after a line that
starts inside a multi-line string (the chunk rules), nor
where a lexer line-at-a-time span (a stray quote's failed string scan, #2784)
crosses the boundary (`KindTokenIter::restartable_at`), nor at the end of the
text, whose trailing trivia and last chunk are the last region's. The
recorder's lookahead past a region's end is dropped with the region; the
next region records it again. On every clean profile workload no region is
re-parsed; the fuzz and compat corpora at one region per boundary re-parse
about 1% of them.

The cross-item rules above, at a region boundary:

| Rule | Across a region boundary |
|------|--------------------------|
| `open_body_holds_a_failed_line` | a region never stops right after an `open` |
| `previous_line_is_a_gap` (a multi-line string) | a region never stops after an item whose last line starts inside a multi-line string |
| `report_no_metadata_continuations` | `no_meta_carried` must be empty, else the next region is re-parsed with it |
| `report_invalid_dates` | the same for `dates_carry` |
| the recorder's lookahead | dropped with the region, recorded again by the next |
| push/pop, error order, reconciliation, span fixup | in `finish`, once |

**Four threads at most.** At most `PARALLEL_PARSE_THREADS` (4) regions of a
file are parsed at once, and never more than the rayon pool has: the regions
are taken from a shared counter by that many pool tasks, in waves of two
regions per thread, each wave appended and dropped before the next (keeping
every region's result until the end cost +15% peak RSS on a 1M-transaction
journal). Past four threads the wall time hardly moves, because what is left
of it is the sequential rest of the load (booking, validation): on hledger's
1M-transaction journal `check` took 3.53 s sequential, 2.45 s on 4 threads and
2.16 s on 16, for +17% and +80% CPU time. The tasks run on the global pool,
so a file parsed inside the loader's parallel include parse shares the same
threads and adds none. One thread (a one-core pool, or the cap set to 1), a
file under two regions, the parser built without its `parallel` feature, and
wasm targets all take the sequential streamed parse, which is unchanged in
instruction count: the region stop test is a const generic
(`ChunkSink::STOPS`) compiled out of it. `RLEDGER_PARALLEL_PARSE=0` turns the
parallel parse off; `RLEDGER_PARSE_THREADS=N` changes the cap.

**Region size and the size floor.** Regions were first a fixed 512 KiB,
chosen on the million-transaction journal. That left every file under
1 MiB on one thread, and a typical 10,000-transaction ledger (1 to 2 MB) on
two to four regions, the last one short, for four threads. A sweep of
32 KiB to 512 KiB regions on 2 and 4 threads, over the hledger, simple and
metadata profile shapes from 100 to a million transactions and hledger's
benchmark ledger (`.github/bench`) from 5,000 to 100,000 (`rledger check
--no-cache`, 16-core machine, medians in ms), found no one size that fits:

| File | Size | Sequential | 512 KiB | 64 KiB | An eighth |
|------|-----:|-----:|-----:|-----:|-----:|
| hledger profile 1,000 | 181 KB | 10.2 | 9.6 (one region) | 8.8 | 8.8 (64 KiB) |
| hledger profile 2,000 | 322 KB | 14.5 | 13.9 (one region) | 11.4 | 11.4 (64 KiB) |
| benchmark 5,000 | 879 KB | 23.2 | 22.8 (one region) | 17.4 | 17.1 |
| simple 10,000 | 1.0 MB | 26.3 | 26.8 (one region) | 17.2 | 17.4 |
| hledger profile 10,000 | 1.4 MB | 35.9 | 25.3 | 23.4 | 23.4 |
| benchmark 10,000 | 1.7 MB | 41.2 | 29.6 | 28.3 | 25.6 |
| hledger profile 20,000 | 2.9 MB | 68.6 | 44.6 | 47.1 | 42.5 |
| benchmark 20,000 | 3.4 MB | 78.0 | 49.5 | 58.8 | 49.6 |
| benchmark 100,000 | 17 MB | 366 | 244 | 272 | 252 (512 KiB) |

(4 threads; the first two rows are from a run with
booking on one thread.) Small regions win while a file has too few large
ones to fill four threads; large ones win once it has plenty, since each
region pays for its own token cache and name table and the merge copies
its result. So a region is an eighth of the file, two per thread at the
default cap and one wave of the merge, between 64 KiB and 512 KiB: it
matches or beats the faster fixed size on every file measured, and a file
of 4 MiB or more is cut exactly as before.

The 64 KiB floor sets the size floor: a file of two regions, 128 KiB (about
700 transactions of the benchmark shape), is parsed in parallel. At 64 KiB
every file of two regions or more was faster than the sequential parse, on
2 threads and on 4: from 1,000 to 5,000 transactions by 14% to 38%, for 13%
to 36% more CPU time and 1 to 3 MB more peak RSS. 32 KiB still gains on a
100 KB file, but costs a 55 KB one about 0.5 ms, and 5% to 10% more CPU
time than 64 KiB on larger files. A file under 128 KiB (a few hundred
transactions, under 10 ms) keeps the sequential parse.

The booking pass's threshold (`parallel_booking`, 16,384 directives) was
swept with it and is unchanged. With the pipeline forced on at every size,
chunks of 512 to 4,096 directives on 2 and 4 threads, the wall time from
1,000 to 20,000 transactions (2,000 to 42,000 directives) is the sequential
pass's within the noise, for 5% to 16% more CPU time; it falls only at
100,000 hledger transactions (11% to 14%). The booking loop, not the
pre-booking, bounds a short stream, so a lower threshold buys no wall time.

**The nesting guard and work stealing.** Only the outermost parse on a thread
reconciles its errors with the oracle (`oracle::NestingGuard`, a thread-local
depth): the reconciler's own sub-parses must not. A rayon thread waiting for
regions can take up any other task of the pool meanwhile, a whole parse of
another included file among them. Holding the guard across the regions made
that parse see a depth of two and skip its reconciliation, so its errors came
out unreconciled (the parity test caught it, with two tests sharing a pool).
The parallel parse now decides whether it is outermost first, releases the
guard while the regions run, and enters it again only around `finish`. Any
thread-local state a parse reads must be treated the same way.

**Rule for future passes, extended.** A pass that reads across top-level
items must be checked against region boundaries as well as chunk
boundaries: what it carries from chunk to chunk must be part of what
`Conversion::carries_nothing` checks and what a re-parsed region is given,
or a speculative region starts without it. The parity guards run a region at
every boundary the scan finds, on pools of 1, 2, 4 and 16 threads, so such a
pass fails them.

**Guards.** `tests/streamed_parse_parity.rs` compares the parallel parse with
the whole-tree parse at four settings (regions of one byte, so one at every
boundary the scan finds, with the cap of 4 and without), on pools of 1, 2, 4
and 16 threads; the `parse-error-parity` job runs it with
`--features parallel` on the fuzz and compat corpora and asserts that regions
ran. `fuzz_streamed_eq_whole` fuzzes it beside the streamed parse.

## Consequences

- The loader's peak memory no longer holds the file's tree: peak RSS of
  `rledger check` is about half (hledger shape: 179 to 92 MB at 100k, 1,687
  to 815 MB at 1M; metadata-heavy: 3,713 to 1,815 MB at 1M), and it runs
  1.7% to 3.3% fewer instructions on the `check` workloads (numbers in
  #3185).
- `SyntaxKind` has a `PAD` variant that only the converter sees.
- The converter has one more contract: a pass that reads across items says
  how the boundary carries it (above), and the parity guards fail when it
  does not.
