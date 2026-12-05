| `RLEDGER_FAST_AUTOMATIC_META_SKIP=0` | After the regular plugins, no pass removes booking's interpolation mark (`__automatic__`) when booking marked nothing and no plugin changed the stream | The mark removed from every posting | No posting may carry the mark |
| `RLEDGER_FAST_PARALLEL_VALIDATION=0` | Early validation judges a stream of 4,096 directives or more on several threads, and applies the findings in the stream's order | One thread walks | The walk runs on one thread too and must find the same errors and held judgments, in the same order |
# Fast-path switches and verify mode

Many stages of the pipeline have a **fast path**: a shortcut that gives the
same result as the general, canonical code for the inputs it takes, and hands
every other input to the canonical code. Each is held to its canonical path by
parity tests and by **drift guards**: checks that compute the result both ways
and compare. Most drift guards ran only in debug builds, and the
binary we ship is a release (and PGO) build, so nothing checked a fast path
against its canonical path in the program users run.

Two environment controls close that gap:

- **An off switch per fast path.** With the switch set, the process takes the
  canonical path instead. Output must not change; if it does, the fast path is
  wrong. Use them to bisect a suspected divergence.

- **Verify mode, `RLEDGER_VERIFY=1`.** Every guarded fast path computes its
  result both ways in the same process and compares them, in a release build
  too. A difference ends the run with a diagnostic naming the fast path, its
  off switch and where in the input it happened, and a non-zero exit (a panic,
  exit status 101):

  ```text
  rledger verify: the `average` fast path disagrees with its canonical path (RLEDGER_FAST_AVERAGE=0 switches it off)
    at: ledger.beancount:1234
    quotient_to_decimal(… / …) differs from the exact division
    left:  "Some(1.2345…)"
    right: "Some(1.2346…)"
  ```

Debug builds run the drift guards they always ran, verify mode or not.

## The switches

Every switch is an environment variable read once, at startup. A value of `0`
switches the fast path off (`RLEDGER_BOOKING_THREADS` takes a thread count,
and `1` is the single-threaded booking); any other value, or none, leaves it
on. `RLEDGER_FAST_PATHS=0` switches every fast path off at once. The names are
a stable interface: tests, CI and the random-ledger differential use them.

| Switch | Fast path | Canonical path | Guard in verify mode |
|--------|-----------|----------------|----------------------|
| `RLEDGER_STREAMING_PARSE=0` | The loader parses a file a chunk of items at a time and drops each chunk's tree (ADR-0011) | The whole file's tree | The whole-tree parse runs beside every streamed parse and must report the same directives, errors, options, includes, plugins, comments, warnings, BOM flag and defect spans |
| `RLEDGER_PARALLEL_PARSE=0` | A large file's regions parsed on several threads | One region | The whole-tree parse comparison above |
| `RLEDGER_TREELESS_PARSE=0` | Clean items converted without their tree (ADR-0012) | Each item's tree, converted | Each tree-less item is replayed through the tree and must convert to the same directive and starts, with no error |
| `RLEDGER_DIRECT_PARSE=0` | Plain items converted straight from their tokens (ADR-0013) | The tree-less (green) conversion | Each direct item is rebuilt by the tree builder and must end at the same token, record nothing, and convert (green, then tree) to the same directive |
| `RLEDGER_FAST_LINE_CHECKS=0` | The converter skips a line check, and the descendants walk, where the line-check recorder (ADR-0010) found nothing to report | Every check, every walk | Each skipped check and walk runs and must report nothing |
| `RLEDGER_FAST_LEXER=0` | The common tokens lexed from their first byte (`lex_fast`), and the CST path's tokens taken without their text | logos, and the full token step | Each parsed file is lexed with and without the first-byte path, and the two token streams (kinds and spans as the syntax tree takes them, and the tokens with their text) must be equal |
| `RLEDGER_FAST_VALUE_TOKENS=0` | Plain dates and numbers read from their bytes | The general readers | Both readers, the same value (a number's scale included) |
| `RLEDGER_FAST_RECORDER_DATE=0` | The direct parse reuses the date the line-check recorder read | The date read again | Debug builds read it again and compare; verify mode compares the whole parse with the whole-tree parse, which reads every date itself |
| `RLEDGER_FAST_REINTERN_SKIP=0` | A one-file load leaves the account and currency names the parse already shares | Every name re-interned | — (unobservable: either way every string keeps its value; only which allocation it points at differs, which `parse_shares_names_drift_guard` pins) |
| `RLEDGER_BOOKING_THREADS=1` | Transactions pre-booked on other threads ahead of the engine | One thread | — (the pre-booking's own guard below runs on those threads) |
| `RLEDGER_FAST_BOOKING_SIMPLE=0` | A transaction with every number written and no cost spec skips interpolation and the general `apply` | General pre-booking and `apply` | The general pre-booking runs on a copy and must leave the transaction unchanged with the same residual verdict; `apply` runs on a copy of each account and must leave the same positions, totals and magnitude bound |
| `RLEDGER_FAST_SIMPLE_EARLY_EXIT=0` | A simple transaction whose every account booking keeps no inventory for returns at once | The per-posting adds, each of which skips | `apply` on a copy, compared as above |
| `RLEDGER_FAST_UNREAD_INVENTORIES=0` | Booking keeps no inventory for the accounts it never reads | Every account's inventory kept | Every read of an inventory is of an account it keeps, and every skipped add succeeds on a shadow inventory |
| `RLEDGER_FAST_STRICT_SCRATCH=0` | A transaction reducing one account more than once books against the live inventory in a scratch session | A copy of the inventory | The inventory the session restores is compared field by field (derived caches included) with a copy taken before it; no compaction inside a session |
| `RLEDGER_FAST_AVERAGE=0` | AVERAGE: the sale planned from `&self`, the cost index kept in step, the numerator built in `i128`, a provably escalating `Decimal` tier skipped, the quotient read from 29 digits | A reduced copy, a rebuilt index, `BigDecimal` and its 100-digit division | Each one against its canonical form: the plan against the reduced copy, the kept index against a rebuilt one, the `i128` numerator against the `BigDecimal` sum (digits and scale), the skipped tier against the tier run, `quotient_to_decimal` against the division |
| `RLEDGER_FAST_VALIDATE_BOOKING_REUSE=0` | Late validation reads the residuals booking found zero and skips the inventory updates of accounts nothing reads | Both recomputed | The residual is recomputed, and the skipped updates replayed on a shadow must report nothing |
| `RLEDGER_FAST_VALIDATE_SORTED_SKIP=0` | Validation does not sort a stream already in booking order | Always sorted | The sort runs on the indices and must leave them as they are |
| `RLEDGER_FAST_VALIDATE_ANCHOR_SKIP=0` | Validation skips its error anchoring for a directive that reported nothing | Always anchored | — (a no-op by construction) |
| `RLEDGER_FAST_REGISTER_SPLICE=0` | The register's running total re-renders only the currency a posting moved and splices it in | Every currency rendered on every row | Every spliced total is compared with a full render |
| `RLEDGER_FAST_BALANCES_REUSE=0` | The whole-ledger `balances`, `balsheet` and `income` reports read booking's inventories | The booked stream replayed | The replay runs and must give the same inventories, scale included |

`RAYON_NUM_THREADS` sizes the thread pool, as before.

Not switched, because they compute nothing a canonical path would compute
another way, or are older and held by their own tests: the lexer's inline
token step (#3105, #3121; held to the slow step by the lexer's
`SLOW_PATH_ONLY` tests), the parse's shared names (#3187, #3193), `memchr`
line breaks (#3204), the skipped display context (#3186), leaving the ledger
to the process exit (#3192), the formatter's certifier work (#3243), the
parse's side tables (#3249) and the load cache (`--no-cache`; switched runs
bypass it, below).

A run with any switch set, or under verify mode, neither reads nor writes the
load cache: a cache hit would hand it the default run's parse.

## How the setting travels

`rustledger_core::fast_paths` holds the setting (`FastPaths`, one bit per
`FastPath`, and verify mode) in one process-wide atomic word. The binary reads
the environment once at startup (`rustledger_loader::install_fast_paths_from_env`)
and installs it; the loader does the same on first use for an embedder that
never does. No library crate reads the environment. The options a stage
already takes as parameters stay parameters (the loader derives
`StreamedBuild`, the parse thread count and the booking engine's settings from
the installed setting); the fast paths in leaf functions with many callers
(the lexer, `parse_decimal_token`, `Inventory`'s reductions) read the word.

Cost when verify mode is off: a guarded fast path tests one bit of that word
(or a copy of it the lexer or booking engine took when it was made) and takes
the fast path. `scripts/instr-bench.py compare` against `main` shows every
workload within noise.

## Running it

```bash
# Every guard, on a release build
RLEDGER_VERIFY=1 rledger check ledger.beancount
RLEDGER_VERIFY=1 rledger report balances ledger.beancount

# Every fast path off: the output must be byte for byte the default run's
diff <(rledger check ledger.beancount 2>&1) \
     <(RLEDGER_FAST_PATHS=0 rledger check ledger.beancount 2>&1)

# One fast path off, to bisect
RLEDGER_FAST_AVERAGE=0 rledger check ledger.beancount
```

The nightly `verify-mode` job (`.github/workflows/verify-mode.yml`) builds the
shipped binary (release, `mimalloc`) and runs both over every tracked ledger,
the compat corpus and the fuzz corpus.

## Adding a fast path

1. Add a `FastPath` variant with its name and off switch, and list it in
   `FastPath::ALL`.
1. Read the switch where the fast path is chosen: `fast_paths::on(path)` for
   the switch alone, `fast_paths::plain(path)` to take the fast path with no
   guard, and an out-of-line branch for off and verify.
1. Write the drift guard with `rustledger_core::verify_assert!` /
   `verify_assert_eq!`, run it under `fast_paths::checking()` (debug builds and
   verify mode) or `fast_paths::verifying()` (verify mode only, for a guard too
   costly for every debug test), and add a row to the table above.
