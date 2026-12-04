---
title: rledger check
description: Validate beancount ledger files
---

# rledger check

Validate a beancount ledger file for syntax errors and semantic issues.

## Usage

```bash
rledger check [OPTIONS] [FILE]
```

## Arguments

| Argument | Description |
|----------|-------------|
| `FILE` | The beancount file to check (uses `$RLEDGER_FILE` or config if not specified) |

## Options

| Option | Description |
|--------|-------------|
| `-P, --profile <PROFILE>` | Use a profile from config (global flag) |
| `--plugin-max-time-secs <SECS>` | Time budget for each WASM or Python plugin call, overriding `[plugins] max_time_secs` (default: 30; global flag). See [Plugin Time Budget](../getting-started/configuration.md#plugin-time-budget) |
| `--plugin-max-memory-mb <MB>` | Memory cap for each WASM or Python plugin call, overriding `[plugins] max_memory_mb` (default: 256, at most 4096; global flag). See [Plugin Memory Cap](../getting-started/configuration.md#plugin-memory-cap) |
| `-v, --verbose` | Show verbose output including timing |
| `-q, --quiet` | Suppress all output (just use exit code) |
| `-C, --no-cache` | Disable the binary cache for parsed directives (also: `BEANCOUNT_DISABLE_LOAD_CACHE=1`) |
| `-a, --auto` | Run beancount's auto plugins (`auto_accounts`, then `implicit_prices`), as `bean-check --auto` does |
| `--plugin <WASM_FILE>` | Load a WASM plugin (can be repeated). Needs the plugin runtimes, which release binaries do not include |
| `--native-plugin <NAME>` | Run a built-in native plugin, e.g. `implicit_prices` (can be repeated) |
| `-f, --format <FORMAT>` | Output format: `text`, `json` |
| `--lint <NAME>` | Run non-fatal advisory lints alongside validation (can be repeated). Available: `transfers` |
| `--lint-min-confidence <VALUE>` | Minimum confidence (0.0 - 1.0) for `--lint transfers` matches to be reported (default: 0.8) |
| `--show-summary` | Print a count of diagnostics per rule code, most frequent first |
| `--include-rules <CODES>` | Report only these rule codes (comma-separated, e.g. `E2001,E1001`) |
| `--exclude-rules <CODES>` | Report everything except these rule codes (comma-separated) |

## Linked transit lint

The opt-in check of linked transit transfers is `rledger lint linked-transit`;
see [lint](lint.md#linked-transit). It does not change what `check` reports.

## Examples

### Basic Validation

```bash
rledger check ledger.beancount
```

Output on success:

```
✓ No errors found
```

Output with errors:

```
E3001

  x Transaction does not balance: residual 0.01 USD
    ,-[/home/user/finances/ledger.beancount:42:1]
 41 |
 42 | ,-> 2024-01-15 * "Coffee shop"
 43 | |     Expenses:Food   5.00 USD
 44 | |->   Assets:Bank    -4.99 USD
    : `---- here
    `----
✗ 1 error
```

### Triaging a Long List

A ledger part-way through an import can produce a lot of findings at once.
`--show-summary` says what they are before you start scrolling:

```bash
rledger check main.beancount --show-summary
```

```
Summary (37 total):
  31  E2001
   4  E1001
   2  E3001
```

Then work one rule at a time:

```bash
# just the balance assertions
rledger check main.beancount --include-rules E2001

# everything except them, when the history is not imported yet
rledger check main.beancount --exclude-rules E2001
```

Codes are case-insensitive, and `--exclude-rules` wins over `--include-rules`
for a code named in both. If `--include-rules` matches none of the diagnostics
found — usually a mistyped code — `check` says so and lists the codes that were
present, rather than leaving an error count with nothing under it:

```
✗ 3 errors

note: --include-rules matched none of the diagnostics found. Present: E1001, E2001
```

**Filtering changes only what is displayed.** The exit code still reflects
every error found, so a `--exclude-rules` run that prints nothing still fails
if the ledger has errors — hiding a diagnostic must not turn a failing check
into a passing one in CI. That holds for parse errors too: excluding a `P`
code does not make a file that cannot be parsed report success. For the same
reason, `--show-summary` counts what was *found*, not what survived the filter,
and says so when a filter is active.

With `--format json`, `--show-summary` adds a `rule_summary` object instead of
printing a table:

```json
{ "diagnostics": [ ... ], "error_count": 3, "rule_summary": { "E2001": 2, "E1001": 1 } }
```

The field is absent unless the flag is given.

### With Plugins

```bash
# Enable specific plugins
rledger check --native-plugin auto_accounts --native-plugin implicit_prices ledger.beancount

# Plugins declared in the file are auto-detected
# plugin "beancount.plugins.auto_accounts"  <- uses native implementation
```

### JSON Output

```bash
rledger check -f json ledger.beancount
```

```json
{
  "diagnostics": [
    {
      "file": "/home/user/finances/ledger.beancount",
      "line": 42,
      "column": 1,
      "end_line": 45,
      "end_column": 1,
      "severity": "error",
      "phase": "validate",
      "code": "E3001",
      "message": "Transaction does not balance: residual 0.01 USD"
    }
  ],
  "error_count": 1,
  "warning_count": 0,
  "parse_error_count": 0,
  "validate_error_count": 1
}
```

### Using Environment Variable

```bash
export RLEDGER_FILE="$HOME/finances/main.beancount"
rledger check  # uses $RLEDGER_FILE
```

## Parallel Parsing

A ledger file of 128 KiB or more (a few hundred transactions) is parsed on up to 4 threads: it is cut into regions (an eighth of the file, from 64 KiB to 512 KiB), parsed at most 4 at once, and put back together in order, so the result is exactly what a single-threaded parse gives. On a 10,000-transaction file (1 to 2 MB) this takes about a third off a first `rledger check`, as on a 100,000-transaction one (about 14 MB). It costs more CPU time and a little more memory. Smaller files are parsed on one thread, as before. See [ADR-0011](../reference/adr/0011-streamed-loader-parse.md#parallel-regions-3191).

| Variable | Effect |
|----------|--------|
| `RLEDGER_PARALLEL_PARSE=0` | Parse every file on one thread |
| `RLEDGER_PARSE_THREADS=N` | Parse at most `N` regions of a file at once (default 4; 1 is the same as `RLEDGER_PARALLEL_PARSE=0`) |
| `RAYON_NUM_THREADS=N` | Size of the thread pool the regions (and included files) are parsed and the ledger booked and sorted on; by default `rledger` starts as many threads as a load uses (the larger of the parse and booking caps, 4 by default, and no more than the cores), where rayon would start one per core |

## Tree-less Parsing

`rledger check` (and every command that loads a ledger) converts each clean transaction, price and balance straight from the tokens of its lines, without building the lossless syntax tree the formatter and the language server use; any other entry, and any line with something to report, is parsed through the tree as before. The result is the same either way, for about a quarter fewer instructions on a clean ledger. See [ADR-0012](../reference/adr/0012-treeless-loader-parse.md).

| Variable | Effect |
|----------|--------|
| `RLEDGER_TREELESS_PARSE=0` | Build the syntax tree for every entry (for bisecting a suspected difference; the output is the same) |
| `RLEDGER_DIRECT_PARSE=0` | Build every entry at least into the tree-less parse's flat buffer, never straight from its tokens (for bisecting; the output is the same) |
| `RLEDGER_STREAMING_PARSE=0` | Build each file's whole syntax tree before converting it, instead of parsing it a chunk of entries at a time and dropping each chunk's tree ([ADR-0011](../reference/adr/0011-streamed-loader-parse.md); for bisecting; the output is the same) |

## Parallel Booking

A ledger of 16,384 directives or more is booked on up to 4 threads. A transaction that reads no running balance (no cost spec, no units number written without its currency) has its tolerances computed and its missing amounts filled in on three threads, a few thousand directives ahead, while one thread updates the running balances in the original order. Every transaction with a cost, every lot match, and applying each transaction stay on that one thread, in order, so the result and the order of errors are exactly what a single-threaded booking gives. Smaller ledgers are booked on one thread, as before.

| Variable | Effect |
|----------|--------|
| `RLEDGER_BOOKING_THREADS=N` | Book on at most `N` threads (default 4; 1 books on one thread) |

## Verify Mode

`RLEDGER_VERIFY=1 rledger check ledger.beancount` computes every performance fast path both ways, fast and canonical, and exits non-zero naming the fast path and the input location if they ever differ; each fast path also has its own off switch (`RLEDGER_FAST_PATHS=0` turns them all off). See [Fast-path switches and verify mode](../development/verify-mode.md).

## Cache File

To make subsequent runs near-instant, `rledger check` writes a binary snapshot of the parsed ledger next to the source file as a hidden dotfile:

```
ledger.beancount         → .ledger.beancount.cache
finances/main.beancount  → finances/.main.beancount.cache
```

The cache is invalidated automatically when any source file (the main ledger or anything it `include`s) changes. Invalidation is based on each file's path, modification time, and size — if any of those differ from when the cache was written, the cache is rejected and the ledger is re-parsed.

The cache is written under a temporary name in the same directory (`<cache>.<pid>.<n>.tmp`) and renamed over the cache file only once complete, so a concurrent run never reads a half-written cache. A run killed mid-write leaves only its temporary file behind; a cache file that is short or damaged is rejected and rebuilt. A failed write is never fatal.

### Controlling the cache

| Mechanism | Effect |
|-----------|--------|
| `--no-cache` / `-C` flag | Disable for one invocation |
| `BEANCOUNT_DISABLE_LOAD_CACHE=1` | Disable persistently (env) |
| `BEANCOUNT_LOAD_CACHE_FILENAME=<pattern>` | Redirect to a custom path |

The `BEANCOUNT_LOAD_CACHE_FILENAME` pattern may contain `{filename}` (replaced with the source basename). Relative paths resolve against the source file's directory; absolute paths are used as-is.

```bash
# All caches in ~/.cache/rledger/, named after the source file
export BEANCOUNT_LOAD_CACHE_FILENAME="$HOME/.cache/rledger/{filename}.cache"
```

These environment variable names match Python beancount, so existing `bean-check` muscle memory works unchanged.

### Migration from earlier rustledger versions

Versions before this fix (issue #939) wrote the cache as a visible file (`ledger.beancount.cache`). Upgrading will silently delete the old visible file the first time `rledger check` writes a new cache for that ledger. No action required; if you've added `*.beancount.cache` to `.gitignore` you can safely remove the entry.

## Error Codes

Common validation errors:

| Code | Description |
|------|-------------|
| E1001 | Account not opened |
| E1002 | Account already opened |
| E2001 | Balance assertion failed |
| E2002 | Balance exceeds explicit tolerance |
| E3001 | Transaction does not balance |
| E3002 | Multiple postings missing amounts for same currency |

See [Error Reference](../reference/errors.md) for all error codes.

## See Also

- [doctor](doctor.md) - Debugging tools
- [Error Reference](../reference/errors.md) - All error codes
