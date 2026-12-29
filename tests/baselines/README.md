# Output baselines

This directory holds the parser-output baseline and the CST baseline for
the compatibility corpus under `tests/compatibility/files/`. It implements phase 0 of
the parser-CST migration tracking issue
([#1262](https://github.com/rustledger/rustledger/issues/1262)).

The formatter-output baseline that lived here through phases 0-3 was
retired when phase 4.1 landed the opinionated CST-backed formatter
(#1284). That formatter has its own canonical-form unit tests in
`rustledger-parser::cst::format::tests` instead of a corpus gate, since
the canonical form is a closed property over each AST shape rather
than a byte-fingerprint of arbitrary input files.

## Contract

One file, rebuilt from the corpus on every CI run. Each line is:

```text
relative/path<TAB>source_blake3<TAB>output_blake3
```

The TWO hashes per line let the gate distinguish "the compatibility
corpus drifted upstream" from "the parser changed":

- Source hash matches AND output hash matches: no change.
- Source hash matches AND output hash differs: real drift, fails CI.
- Source hash differs: the file is not the one the manifest was
  written from. The output hash is NOT compared (different input,
  different output is expected). In default mode this is an `info:`
  line; strict mode (CI) fails, as it does on a corpus file with no
  entry and an entry with no file: the corpus is pinned (below), so
  none of these can happen without a change in the PR.

Manifest:

- `parser-corpus.manifest` — output hash covers a canonical
  serialization of the full `ParseResult` (directives via
  `serde_json::to_value` so metadata maps sort deterministically,
  plus `Debug` of `options`, `includes`, `plugins`, `comments`,
  `errors`, `warnings`, `currency_occurrences`, and the
  `has_leading_bom` flag). The runtime test
  `fingerprint_covers_every_parse_result_field` plus a compile-time
  exhaustive-destructure sentinel in `rustledger-parser` keep the
  field list and the hash in sync as `ParseResult` evolves.
- `cst-corpus.manifest` — `parse_structured`'s CST
  (`crates/rustledger-parser/tests/cst_baseline.rs`). Each line has two
  output hashes after the source hash: the leaf token sequence and the
  node shape. The source must also round-trip byte for byte.

The manifest is sorted lexically by path so diffs are localized.

## CI behavior

The `Parser Baselines` workflow (`.github/workflows/parser-baselines.yml`)
runs on every PR and push to main. It:

1. Restores or fetches the compat corpus.
2. Runs both baseline tests (`corpus_baseline` and `cst_baseline`) with
   `STRICT_BASELINE=1`.
3. Fails if any committed manifest entry has a different current hash,
   any corpus file has no entry or any entry no file, or the corpus is
   smaller than the manifest expects.

Strict mode is what makes the gate a gate. In default mode (no env
var), the test passes when no entries overlap; local devs without
the corpus see the test skip, not fail.

## The compat corpus is pinned

`scripts/fetch-compat-test-files.sh` fetches every upstream repository at a
commit it lists (`fetch_repo NAME OWNER/REPO SHA [BRANCH]`), so the
downloaded corpus is a function of that script: every machine that runs it
gets the same bytes, and CI caches it under a key that hashes the script
(`compat-files-v4-<hash>`, no fallback keys). Every manifest in this
directory is checked against that exact corpus, so a downloaded file with no
row, a row with no file, a changed source, or a count off its `#@inputs`
line fails CI, as it does for a tracked fixture (#3557).

Before the pins each repository was cloned at its branch tip, and the cache
key hashed only the script. When the cache was evicted the next run
refetched from upstream HEAD and the corpus changed under unchanged
manifests (on 2026-12-18, CI compared 757 compat files, the semantic
manifest said 730, a local fetch gave 732), so the harnesses could only warn
about a downloaded file, and the warnings went unread.

A pinned fetch that fails is an error, after three attempts: a partial
corpus would not be the pinned one. A repository that disappears upstream
is removed from the script in a reviewed change.

### Bumping the pins

A bump is a reviewed change that regenerates every manifest reading the
corpus, in the same PR:

```bash
# One repository: edit its SHA in scripts/fetch-compat-test-files.sh. All of
# them: --bump fetches every branch tip and rewrites the SHAs in place
# (--at-head fetches the tips and prints `pin-bump` lines, leaving the pins).
./scripts/fetch-compat-test-files.sh --bump
./scripts/regen-corpus-baselines.sh          # parser and CST
# then the parse-error and semantic parity manifests with --update, as
# their sections below show (CI's tools: beancount 3.2.3, ptadiff at the
# manifest's revision, the plugins in tests/compatibility/plugin-requirements.txt)
git diff --stat scripts/fetch-compat-test-files.sh tests/baselines/
```

Explain the manifest changes in the PR: with the corpus pinned, every one
of them comes from the bump or from a code change in the same PR.

## Drift behind the pins

What no PR sees is upstream moving on behind the pins: new files, changed
files, deleted ones. Before the pins it surfaced at random, on whichever PR
ran after a cache eviction, which then carried unrelated churn it had to
explain (#2186).

`Corpus Baseline Drift` (`.github/workflows/corpus-baseline-drift.yml`)
reports it. Weekly, it fetches every repository **at its branch tip**
(`--at-head`, not from the cache), regenerates the parser and CST
manifests, and opens an issue describing what a bump would change,
separating new-file/changed-hash/removed-file cases because they need
different responses. Its fetch log's `pin-bump` lines are the new pins. It
reports; it never gates, and it closes its own issue when both manifests
match the tips again. It checks both manifests; the CST one was left out
until #2511 and had fallen ~26 entries behind.

It refuses to report at all when the fetch comes up more than 50 files
short. The branch-tip fetch tolerates a few failed clones, each simply
missing files, and regenerating against a partial corpus would present them
as upstream deletions.

Run it yourself with `python3 scripts/corpus-baseline-drift.py --dry-run`,
which prints what it would file and leaves the manifests as it found them.

## Regenerating the manifests

When a parser change shifts output bytes intentionally:

```bash
# Download the pinned corpus if needed (~2 minutes).
./scripts/fetch-compat-test-files.sh

# Regenerate both manifests.
./scripts/regen-corpus-baselines.sh

# Review the diff. Every changed hash must trace back to a code
# change in the PR. If you can't explain a change, find out why
# before committing.
git diff tests/baselines/

# Commit when satisfied.
git add tests/baselines/
git commit -m 'chore(baselines): regenerate corpus manifests'
```

The regen script gates on a populated corpus and runs the parser test
and the CST test with `BASELINE_UPDATE=1`.

## Parse-error parity (`parse-error-parity.manifest`)

A different kind of baseline: not rledger's output against itself, but
rledger's parse errors against beancount 3.2.3's, input by input (#2872).
For each input both parsers run, and each side's errors are reduced to the
lines they land on and how many each line carries. The harness,
`scripts/compat-parse-error-parity.py`, documents the inputs, the
normalization (BOM, CRLF, line-0 errors) and the mismatch categories.

The manifest pins the current result: one row per tracked or downloaded
ledger (matches included), then, for the stray-character matrix, the fuzz
corpora and a seeded generator sample (`gen`), the ids of the inputs that
do not match, grouped by category. Its `#@fuzz-commit` line pins the
`fuzz-corpus` commit the fuzz inputs come from, and `#@generators` the
generator sample, so the input set only changes when a pin does.

Both sides run through `ptadiff`, pta-standards' differential package
(`tooling/differential` in rustledger/pta-standards), at the commit
`#@ptadiff-rev` pins. ptadiff also names every mismatch with a **category
key** (`#@category-key`, the `shape` key: which side reports more on the
first disagreeing line, that side's error kinds, the line's kind, and the
line's token shape from beancount's black-box lexer). The `@ categories`
section pins how many `fuzz`, `matrix` and `gen` inputs fall in each key
(a row is `count<TAB>key`). The report lists the categories largest first
and minimizes the ten largest examples.

The `Parse-error parity` job in `.github/workflows/compat.yml` runs it on
every PR with `--check`:

- An input pinned as matching that now mismatches is a **regression** and
  fails the job.
- A pinned mismatch that now matches, or changes category, is a **stale
  pin** and also fails, the way the corpus baselines force
  `BASELINE_UPDATE`: run `--update` (below) and commit the manifest. Left
  unpinned, the improvement could be lost by a later PR without anything
  failing.
- A category key whose count differs from its `@ categories` row is a
  stale pin too: the same inputs mismatch, but differently.
- A run that does not cover the pinned inputs fails: a `fuzz`, `matrix`,
  `gen` or `compat` count that differs from the manifest's `#@inputs` line,
  a pinned id of theirs that is not among the inputs (an empty or partial
  fuzz directory or corpus would otherwise read as "no regressions"), or a
  generator sample, category key or ptadiff commit other than the pinned
  ones.
- A downloaded (`compat`) file with no row fails: the corpus is pinned, so
  its content changed with a pin bump that did not run `--update`.
- A tracked ledger with no row (a test `.beancount` added or edited by the
  PR) only warns, and the log prints the `pin-row` line that pins it. Pin
  it with the steps below, or copy the row.

The job is advisory until a maintainer adds it to the branch's required
checks.

To update the pin (after a parser change that improves parity, or to move
to a newer `fuzz-corpus` commit or ptadiff revision):

```bash
# ptadiff at the pinned revision, as CI installs it (to move the pin, use
# another pta-standards commit here; --update records whichever is
# installed, and refuses one it cannot identify):
rev=$(sed -n 's/^#@ptadiff-rev //p' tests/baselines/parse-error-parity.manifest)
pip install "ptadiff @ git+https://github.com/rustledger/pta-standards@${rev}#subdirectory=tooling/differential"
# (or pass a clean pta-standards checkout: --ptadiff PATH/tooling/differential)
# The pinned fuzz commit, as CI reads it:
commit=$(sed -n 's/^#@fuzz-commit //p' tests/baselines/parse-error-parity.manifest)
git fetch origin "$commit"
# Or move the pin to the branch tip instead:
#   git fetch origin fuzz-corpus && commit=$(git rev-parse FETCH_HEAD)
fuzz=$(mktemp -d)   # fresh, so no stale inputs from an earlier extraction
git archive "$commit" fuzz_parse fuzz_green_eq_red | tar -x -C "$fuzz"
cargo build --release -p rustledger-loader --no-default-features --example parse_error_lines
# With beancount 3.2.3 importable (`nix develop .#bench`, or pip):
python3 -I scripts/compat-parse-error-parity.py \
    --rledger target/release/examples/parse_error_lines \
    --fuzz-dir "$fuzz" --fuzz-commit "$commit" \
    --compat-dir tests/compatibility/files --update
git diff --stat tests/baselines/parse-error-parity.manifest
rm -rf "$fuzz"
```

`--update` needs `--fuzz-dir`, `--fuzz-commit` and `--compat-dir`; without
the fuzz corpus it would drop every fuzz pin. It writes a `compat` row for
exactly the files of the run: the pinned corpus is the same on every
machine, so run it on a fresh `./scripts/fetch-compat-test-files.sh`. To pin
a tracked ledger the warning names without a local run, take the `pin-row`
line CI's log prints for it:

```bash
gh run view <run-id> --log --job <job-id> \
  | grep -oP 'pin-row\t\K.*' >> tests/baselines/parse-error-parity.manifest
```

Then run `--update` once more so the rows are sorted into place.

## Semantic parity (`semantic-parity.manifest`)

The parse-error manifest's counterpart for everything after the parser:
what rledger makes of a well-formed ledger after a full load (booking,
interpolation, pads, balance assertions, options and includes, plugins)
against beancount 3.2.3's `loader.load_file`. Each side describes each
ledger with a snapshot in pta-standards' `ptadiff-snapshot/1` schema
(`tooling/differential/SNAPSHOT.md`): errors, booked entries, final
balances and effective options. rledger's side is the `semantic_snapshot`
example of `rustledger-loader`. The harness,
`scripts/compat-semantic-parity.py`, documents the inputs, the
normalization and the `sem` category key; rledger's deliberate differences
are declared in `scripts/semantic_parity_hooks.py`, each pointing at its
section of `docs/reference/compatibility.md`, and counted apart from the
mismatches.

The manifest pins `#@ptadiff-rev`, the generator sample (`#@generators`),
the count of every category key (`@ categories`) and every deliberate
deviation (`@ deviations`), the id and key of every generated ledger that
does not match (`@ mismatches`), and one row per downloaded compat file
(`@ ledgers`). The `Semantic parity` job in `.github/workflows/compat.yml`
runs it on every PR with `--check`, with the same rules as the parse-error
job: a ledger pinned as matching (or as a deviation) that now mismatches is
a regression; any pin that moved (a ledger that now matches, a changed
category, a category or deviation count) is a stale pin, fixed by
`--update`; a run that does not cover the pinned inputs fails (a
generated, `compat` or `compat-in-tree` count off its `#@inputs` line, or a
pinned compat file the run did not see); and a compat file with no row,
tracked or downloaded, fails with its `pin-row` (#3546, #3557). `--update`
writes exactly the run's compat files, so run it on the pinned corpus.

To update the pin:

```bash
rev=$(sed -n 's/^#@ptadiff-rev //p' tests/baselines/semantic-parity.manifest)
pip install "ptadiff @ git+https://github.com/rustledger/pta-standards@${rev}#subdirectory=tooling/differential"
# (or pass a clean pta-standards checkout: --ptadiff PATH/tooling/differential)
cargo build --release -p rustledger-loader --example semantic_snapshot
python3 -I scripts/compat-semantic-parity.py \
    --rledger target/release/examples/semantic_snapshot \
    --compat-dir tests/compatibility/files --update
git diff --stat tests/baselines/semantic-parity.manifest
```

Add `--minimize 10 --report report.md` to see the largest categories with
minimized examples. pta-standards' nightly `semantic-differential` workflow
runs a far larger sample against `main`.

## Phase-3-of-#1262 staleness

When `rustledger-cst::parse` becomes the production parser (phase 3.2
of #1262), this gate still runs against the OLD `rustledger-parser`
until phase 5.1. Between those phases the gate measures a parser
users no longer invoke. A phase-3.5+ PR should add a parallel CST
baseline alongside this one, or this gate should be removed when
phase 5.1 lands. The current manifest scheme (path + source_hash +
output_hash) lets a parallel CST baseline reuse the corpus and
source hashes cheaply.

## Why this exists

The parser-CST migration in #1262 stands up a parallel parser and
gates equivalence via a differential test. Before that work starts,
we need a contract for "the current parser's output is what it is."
Without this baseline, an unrelated PR could silently shift parser
output between the start of phase 1 and the differential test in
phase 2, and we'd discover the regression at the worst possible
moment — when the new parser disagreed with the old.

The baseline is independently valuable: it makes drift detection
explicit on every PR, not just when something downstream fails. We
keep it after #1262 closes.

## Local workflow

Run the baseline test as part of your normal cycle when you change
parsing:

```bash
# Default mode: tolerates empty corpus, skips silently. CI uses
# STRICT_BASELINE=1.
cargo test -p rustledger-parser --test corpus_baseline

# Strict mode locally (must have corpus populated):
STRICT_BASELINE=1 cargo test -p rustledger-parser --test corpus_baseline
```

If a failure surprises you, **don't regenerate yet**. Look at the
diff first, find the code change that caused it, and decide whether
the new output is correct.
