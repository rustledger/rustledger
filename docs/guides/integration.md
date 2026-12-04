---
title: Integration Guide
description: Embedding rustledger in applications and other languages
---

# Integration Guide

This guide covers all the ways to integrate rustledger into your applications, from direct Rust usage to embedding in Python, Node.js, or any other language.

## Overview

rustledger provides multiple integration paths:

| Approach | Best For | Languages |
|----------|----------|-----------|
| [CLI](#command-line-interface) | Shell scripts, CI/CD pipelines | Any (subprocess) |
| [Rust Crates](#rust-crates) | Rust applications | Rust |
| [WASM Library](#webassembly-library) | Browsers, Node.js | JavaScript, TypeScript |
| [Component Model (WIT)](#component-model-wit) | **Recommended** typed embedding on wasip2 hosts (primary embedding path) | Any wasip2 host |
| [WASI FFI](#wasi-ffi-json-rpc--removed) | JSON-RPC embedding — **removed** in Phase 5 (use Component Model) | — |
| [LSP](#language-server-protocol) | Editor integrations | Any LSP client |

## Command-Line Interface

The simplest integration is calling `rledger` as a subprocess.

### JSON Output

Most commands support `--format json` for machine-readable output:

```bash
# Get balances as JSON
# Note: --format must precede the FILE/QUERY arguments, otherwise the
# variadic QUERY argument swallows the flag.
rledger query --format json ledger.beancount "BALANCES"

# Check for errors
rledger check ledger.beancount --format json

# Format and compare
rledger format ledger.beancount --check
```

### Example: Python Subprocess

```python
import subprocess
import json

def get_balances(ledger_path):
    result = subprocess.run(
        ["rledger", "query", "--format", "json", ledger_path, "BALANCES"],
        capture_output=True, text=True
    )
    if result.returncode != 0:
        raise RuntimeError(result.stderr)
    return json.loads(result.stdout)

balances = get_balances("ledger.beancount")

# `rows` are ARRAYS of values, positional against `columns`. Pair them up:
columns = balances["columns"]
for row in balances["rows"]:
    for name, value in zip(columns, row):
        print(f"{name}: {value}")
```

Building a dict per row (`dict(zip(columns, row))`) reads more naturally and is
fine **when the column names are unique** — but it collapses duplicates exactly
as the old object shape did, so reach for it only when you control the query.
Positional access, or `zip`, is always safe.

The JSON shape is:

```json
{
  "columns": ["account", "balance"],
  "row_count": 2,
  "rows": [
    ["Assets:Cash", {"positions": [
      {"cost": null, "units": {"currency": "USD", "number": "100.00"}}
    ]}],
    ["Assets:Broker", {"positions": [
      {"cost": {"currency": "USD", "number": "120.00"}, "units": {"currency": "HOOL", "number": "5"}},
      {"cost": {"currency": "USD", "number": "100.00"}, "units": {"currency": "HOOL", "number": "3"}}
    ]}]
  ]
}
```

Values keep their type, with every number as a string (so no precision is
lost):

- an amount is `{"currency", "number"}`;
- a position is `{"cost", "units"}`: `units` is an amount, and `cost` is the
  per-unit cost as an amount, or `null` for a position held without one;
- an inventory (a `balance` or `sum(position)` column) is `{"positions": [...]}`,
  each entry shaped as a position. They are the positions `-f text` and
  `-f csv` print for the same cell: lots sharing a currency and a cost are
  netted into one, a lot sold down to zero is left out, and they are ordered
  by currency, then by quantity, largest first. Like text and CSV, a cost
  shows its number and currency, not its acquisition date or label.
- Dates are `YYYY-MM-DD` strings.

Numbers are the exact values, not rounded to the display precision that text
and CSV apply.

Rows are positional rather than objects keyed by column name because a query
may return **duplicate column names** — `SELECT date AS a, account AS a`, the
same expression twice, or a column colliding with an alias — and a JSON object
cannot hold duplicate keys. Keyed rows silently dropped all but the last of
each collision.

This matches the other query surfaces: the WASM API and the WIT component both
return `rows` as lists of value lists.

## Rust Crates

For Rust applications, use the crates directly:

```toml
[dependencies]
rustledger-core = "0.x"
rustledger-parser = "0.x"
rustledger-loader = "0.x"
rustledger-query = "0.x"
```

### Parsing

```rust
use rustledger_parser::parse;

let source = r#"
2024-01-01 open Assets:Bank USD
2024-01-15 * "Coffee"
  Expenses:Food  5 USD
  Assets:Bank   -5 USD
"#;

let result = parse(source);
for directive in result.directives {
    println!("{:?}", directive);
}
```

### Loading with Includes

`rustledger_loader::load` runs the whole pipeline `rledger check` runs
(includes, plugins, booking, validation) and returns the booked `Ledger`.
`Loader::load` (or `load_raw`) only parses the files and follows their
includes; its directives are not booked, so their elided amounts and costs
are not filled in.

```rust
use std::path::Path;
use rustledger_loader::{load, LoadOptions};

let ledger = load(Path::new("ledger.beancount"), &LoadOptions::default())?;

for error in &ledger.errors {
    eprintln!("{error:?}");
}
for directive in &ledger.directives {
    println!("{:?}", directive.value);
}
```

### Running Queries

```rust
use std::path::Path;
use rustledger_booking::merge_with_padding_spanned;
use rustledger_loader::{load, LoadOptions};
use rustledger_query::executor::LedgerContext;
use rustledger_query::{parse as parse_query, Executor};

let ledger = load(Path::new("ledger.beancount"), &LoadOptions::default())?;

// Pads become the transactions they stand for, as `rledger query` sees them.
let directives = merge_with_padding_spanned(
    &ledger.directives,
    ledger.options.inferred_tolerance_multiplier,
);

let query = parse_query("SELECT account, sum(position) GROUP BY account")?;
// `for_ledger` applies the ledger's options (account roots, booking method,
// `CLOSE` / `CLEAR` accounts) and resolves the source-location columns, as
// the CLI, WASM and the FFI component do.
let mut executor = Executor::for_ledger(
    &directives,
    &ledger.source_map,
    LedgerContext::from_ledger(&ledger),
);
let query_result = executor.execute(&query)?;

for row in &query_result.rows {
    println!("{:?}", row);
}
```

## WebAssembly Library

For browser or Node.js applications, use the WASM package:

```bash
npm install @rustledger/wasm
```

### Browser Usage

```javascript
import init, { parse, validateSource, query } from '@rustledger/wasm';

await init();

const source = `
2024-01-01 open Assets:Bank USD
2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD
`;

const result = parse(source);
if (result.errors.length === 0) {
    const validation = validateSource(source);
    console.log('Valid:', validation.valid);

    const balances = query(source, 'BALANCES');
    console.log('Balances:', balances.rows);
}
```

### Single-file Stateful API

For multiple operations on the same source, use `ParsedLedger` to avoid re-parsing:

```javascript
import { ParsedLedger } from '@rustledger/wasm';

const ledger = new ParsedLedger(source);

if (ledger.isValid()) {
    const balances = ledger.balances();
    const formatted = ledger.format();

    // Editor features
    const completions = ledger.getCompletions(5, 10);
    const hover = ledger.getHoverInfo(3, 5);
    const definition = ledger.getDefinition(4, 3);
}

ledger.free(); // Release WASM memory
```

### Multi-file Stateful API

For ledgers spanning multiple files with `include` directives, use `Ledger`:

```javascript
import { Ledger } from '@rustledger/wasm';

const ledger = Ledger.fromFiles({
    "main.beancount": 'include "accounts.beancount"\n...',
    "accounts.beancount": "2024-01-01 open Assets:Bank USD\n..."
}, "main.beancount");

if (ledger.isValid()) {
    const balances = ledger.query("BALANCES");

    // Cross-file completions (pass the file being edited)
    const completions = ledger.getCompletions(currentFileSource, line, char);
}

ledger.free();
```

### Available Functions

| Function / Class | Description |
|------------------|-------------|
| `parse()` | Parse Beancount source to JSON |
| `validateSource()` | Validate ledger with error reporting |
| `query()` | Run BQL queries |
| `format()` | Format source with consistent alignment |
| `expandPads()` | Expand pad directives |
| `runPlugin()` | Run native plugins (requires `plugins` feature) |
| `bqlCompletions()` | BQL query completions (requires `completions` feature) |
| `ParsedLedger` | Single-file stateful class with editor features |
| `Ledger` | Multi-file stateful class for queries and cross-file completions |
| `parseMultiFile()` | Parse multiple files with include resolution |
| `validateMultiFile()` | Validate across multiple files |
| `queryMultiFile()` | Query across multiple files |

## WASI FFI (JSON-RPC) — removed

> **Removed in Phase 5 ([#1419](https://github.com/rustledger/rustledger/issues/1419)).**
> The wasip1 JSON-RPC 2.0 embedding surface (the `rustledger-ffi-wasi` server
> binary + `rustledger-ffi-wasi-*.wasm` release artifact) no longer exists. Use
> the typed [Component Model (WIT)](#component-model-wit) embedding below — the
> primary, default embedding path (and the default backend in rustfava). It
> runs on any wasip2 host, including Windows.

## Component Model (WIT)

> **Recommended embedding surface.** The typed WASI Preview 2 component
> (`rustledger-ffi-component`, [#1384](https://github.com/rustledger/rustledger/issues/1384))
> is the primary, default embedding path. It is the default backend in rustfava
> as of #1384 Phase 4 (rustfava [#183](https://github.com/rustledger/rustfava/pull/183))
> and ships as a prebuilt wasip2 component artifact. (The legacy JSON-RPC WASI
> FFI was removed in Phase 5
> ([#1419](https://github.com/rustledger/rustledger/issues/1419)).)

Instead of a hand-rolled JSON-RPC wire shape, this surface exposes a generated
**WIT contract** (`crates/rustledger-ffi-component/wit/world.wit`, versioned
package `rustledger:ledger@5.x`; the `package` line of `world.wit` gives the exact
version). The same operations — `load` / `validate` /
`query` / `batch` (+ `-file` variants), entry `create` / `filter` / `clamp`,
`util`, and `format` — are strongly-typed component functions with no JSON
envelope. The contract itself is the versioned wire shape; a `version()` func
remains for runtime negotiation in place of the old per-response `api_version`.

### Surface

The world exports four interfaces — `ledger`, `builder`, `util`, and `format`:

- **`ledger`** — `version`, `load(source, filename)` (the `filename` is recorded
  as the directives' source location; pass `<stdin>` if unknown), `validate`,
  `query`, `batch`, plus their `-file` variants.
- **`ledger.session`** — a stateful `resource` holding a loaded, booked ledger
  inside the component (rustfava [#173](https://github.com/rustledger/rustfava/issues/173)).
  The host constructs one handle (`constructor(source)` or
  `from-file(path, …)`), then runs `info`, `query`, `filter`, and `clamp`
  against the *held* ledger with no re-parse and no re-render — the typed,
  stateful successor to the free `load`/`query`/`clamp` functions.
- **`builder`** — `create` / `create-batch` (validate and round-trip typed input
  through core; both fallible, batch all-or-nothing), `filter` / `clamp` over a
  date window, and `query-entries`, which runs a BQL query directly against an
  already-loaded directive set (the embedder passes the directives it holds, so
  there is no re-parse and no re-render to beancount text).
- **`util`** — `types` / `is-encrypted` / `get-account-type`.
- **`format`** — `format-source` / `-file` / `-entry` / `-entries` /
  `-loaded`.

The functions that take directives back from the host (`builder.create`,
`create-batch`, `clamp`, `query-entries`, `format-entry`, `-entries`, `-loaded`)
take a `use-total-cost-lot-matching` flag (5.0): pass the
`ledger-options.use-total-cost-lot-matching` the load reported, so a sale a ledger
with that [option](../reference/options.md#use_total_cost_lot_matching) booked at
its stated total converts. `session.from-entries-with-options` reads it from the
options it is given.

`clamp` is provenance-preserving: in-window directives keep their original
`filename`/`lineno`, and only the *synthesized* opening-balance / summary
boundary directives get synthetic source locations.

A host consumes it via `wasmtime`'s component bindings; a guest/other language
binds with `wit-bindgen`:

```rust
// Host side (Rust), via wasmtime's component model:
wasmtime::component::bindgen!({ world: "rustledger", path: "world.wit" });
// ... instantiate the component, then call typed methods:
let version = inst.rustledger_ledger_ledger().call_version(&mut store)?;
let result  = inst.rustledger_ledger_ledger().call_query(&mut store, source, "SELECT account, position")?;
```

Build the component with `cargo build -p rustledger-ffi-component --target wasm32-wasip2`. See `crates/rustledger-ffi-component/README.md` for the full
surface and modeling decisions.

## Language Server Protocol

For editor integrations, rustledger provides an LSP server:

```bash
rledger-lsp
```

The LSP supports:

- Diagnostics (validation errors)
- Go to definition (accounts, commodities)
- Hover information (account details, balances)
- Completions (accounts, currencies, payees)
- Document formatting
- Code actions

See [Editor Integration](editor-integration.md) for setup instructions.

## Comparison

The **Component** column is the recommended Component Model (WIT) embedding path.
(The legacy JSON-RPC WASI FFI surface was removed in Phase 5.)

| Feature | CLI | Rust | WASM | Component | LSP |
|---------|-----|------|------|-----------|-----|
| Parse ledger | Y | Y | Y | Y | - |
| Validate | Y | Y | Y | Y | Y |
| BQL queries | Y | Y | Y | Y | - |
| Format | Y | Y | Y | Y | Y |
| File access | Y | Y | - | Y | Y |
| Plugins | Y | Y | Y | Y | Y |
| Editor features | - | - | Y | - | Y |
| Streaming | - | Y | - | - | - |

## Which Should I Use?

- **Building a web app?** Use WASM
- **Building a desktop app in Rust?** Use the crates directly
- **Embedding in another language / host?** Use the **Component Model (WIT)**
  surface — it is the recommended, default embedding path.
- **Writing shell scripts?** Use CLI with `--format json`
- **Building an editor plugin?** Use LSP
- **Need maximum performance?** Use Rust crates or the Component Model surface
