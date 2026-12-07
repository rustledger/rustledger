# Architecture Overview

This document describes rustledger's crate structure and data flow.

## Crate Dependency Graph

```
                                    ┌─────────────────┐
                                    │   rustledger    │
                                    │   (CLI binary)  │
                                    └────────┬────────┘
                                             │
              ┌──────────────────────────────┼──────────────────────────────┐
              │                              │                              │
              ▼                              ▼                              ▼
    ┌─────────────────┐           ┌─────────────────┐           ┌─────────────────┐
    │ rustledger-lsp  │           │ rustledger-query│           │rustledger-plugin│
    │  (LSP server)   │           │  (BQL engine)   │           │ (plugin system) │
    └────────┬────────┘           └────────┬────────┘           └────────┬────────┘
              │                              │                              │
              └──────────────────────────────┼──────────────────────────────┘
                                             │
                                             ▼
                                  ┌─────────────────┐
                                  │rustledger-loader│
                                  │ (file loading)  │
                                  └────────┬────────┘
                                             │
              ┌──────────────────────────────┼──────────────────────────────┐
              │                              │                              │
              ▼                              ▼                              ▼
    ┌─────────────────┐         ┌─────────────────────┐         ┌─────────────────┐
    │rustledger-parser│         │rustledger-validate  │         │rustledger-booking│
    │ (lexer/parser)  │         │ (validation engine) │         │ (7 booking modes)│
    └────────┬────────┘         └────────┬────────────┘         └────────┬────────┘
              │                              │                              │
              └──────────────────────────────┼──────────────────────────────┘
                                             │
                                             ▼
                                  ┌─────────────────┐
                                  │ rustledger-core │
                                  │  (core types)   │
                                  └─────────────────┘


    ┌─────────────────┐   ┌───────────────────┐   ┌───────────────────┐
    │ rustledger-wasm │   │rustledger-ffi-wasi│   │rustledger-importer│
    │ (JS/TS bindings)│   │ (JSON-RPC/WASI)   │   │    (CSV/OFX)      │
    └────────┬────────┘   └────────┬──────────┘   └────────┬──────────┘
              │                     │                       │
              │                     └──► core, parser, loader, booking, validate, plugin, query
              └────────────────────────► core, parser, booking, validate, loader, query, completion
                                                            └──► core, ops, plugin, plugin-types

    ┌─────────────────────┐   ┌──────────────────────────┐
    │   rustledger-ops    │   │ rustledger-ffi-component │
    │ (dedup, categorize, │   │ (WASI p2 / Component     │
    │  reconcile, etc.)   │   │  Model, typed WIT)       │
    └────────┬────────────┘   └────────┬─────────────────┘
              │                         │
              │                         └──► ffi-wasi (slimmed FFI-support helpers), core, ops, query, ...
              └──► plugin-types only
```

> The embedding surface is `rustledger-ffi-component` (wasip2 Component Model,
> typed WIT) — the **primary/default embedding path**, the default backend in the
> rustfava embedder as of Phase 4 (rustfava
> [#183](https://github.com/rustledger/rustfava/pull/183)). The older **wasip1
> JSON-RPC** surface was removed in Phase 5
> ([#1419](https://github.com/rustledger/rustledger/issues/1419)): the router,
> the server binary, the wire-format tests, and the `rustledger-ffi-wasi-*.wasm`
> release artifact are gone. Phase 5 is now **complete**: the Directive→JSON DTO
> layer was also removed (the component converts core→WIT directly), and
> `rustledger-ffi-wasi` is **retained slimmed** as the shared FFI-support helpers
> the component reuses (loader orchestration + WIT-input construction +
> `compute_directive_hash`). The decision (per #1419) is deliberate: these
> survivors are FFI glue that stays OUT of the core `rustledger-loader` crate.

## Crate Descriptions

### Core Layer

| Crate | Purpose | Key Types |
|-------|---------|-----------|
| `rustledger-core` | Fundamental types | `Amount`, `Position`, `Inventory`, `Decimal`, `Account`, `Currency` |
| `rustledger-parser` | Logos lexer + lossless (rowan) CST parser, with a tree-less fast path for clean entries | `Directive`, `Transaction`, `Posting`, `ParseError` |

### Processing Layer

| Crate | Purpose | Key Types |
|-------|---------|-----------|
| `rustledger-loader` | File loading, includes, caching, the processing pipeline | `Loader`, `LoadOptions`, `Ledger`, `Options` |
| `rustledger-booking` | Cost basis and lot matching | `BookingMethod` (FIFO, LIFO, HIFO, etc.) |
| `rustledger-validate` | Validation rules | `ValidationError`, 30 error codes (E1001-E11001) |

### Feature Layer

| Crate | Purpose | Key Types |
|-------|---------|-----------|
| `rustledger-query` | BQL query engine | `Query`, `Executor`, `Table`, `Row` |
| `rustledger-plugin` | Native + WASM + Python plugins | `NativePlugin`, `NativePluginRegistry`, `PluginManager`, `WasmPluginDirScanReport` (skip-and-collect dir scan via `PluginManager::register_wasm_dir`) |
| `rustledger-plugin-types` | WASM plugin interface types (directive plugins **and** WASM importers) | `PluginInput`, `PluginOutput`, `DirectiveWrapper`, `ImporterInput`, `ImporterOutput`, `EnrichedImporterOutput`, `wasm_plugin_main!`, `wasm_importer_main!` |
| `rustledger-ops` | Pure operations on directives | `RulesEngine`, `find_structural_duplicates`, `structural_hash`, `Enrichment` |
| `rustledger-edit` | Internal, unpublished: format-preserving edits of one entry ([ADR-0014](adr/0014-format-preserving-edits.md)) | `apply`, `Edit`, `Grammar`, `Address`, `Beancount` |
| `rustledger-lsp` | Language Server Protocol | LSP handlers for all standard features |
| `rustledger-importer` | Bank statement import | `Importer` trait, `ImporterRegistry`, `CsvImporter`, `OfxImporter`, `WasmImporter`, `WasmRuntimeConfig`, `WasmDirScanReport`, `auto_extract`, `EnrichedImportResult` |

### Distribution Layer

| Crate | Purpose |
|-------|---------|
| `rustledger` | CLI binary (`rledger`, `bean-*` commands) |
| `rustledger-wasm` | WebAssembly bindings for JS/TS |
| `rustledger-ffi-wasi` | Slimmed FFI-support helpers reused by `rustledger-ffi-component` (loader orchestration + WIT-input construction + `compute_directive_hash`). Phase 5 ([#1419](https://github.com/rustledger/rustledger/issues/1419)) is complete: the wasip1 JSON-RPC surface and the Directive→JSON DTO are removed; the crate is deliberately retained (FFI glue kept out of core `rustledger-loader`). |
| `rustledger-ffi-component` | FFI via WASI Preview 2 / Component Model (typed WIT contract, `rustledger:ledger@5.x`; the exact version is the `package` line of `wit/world.wit`): primary embedding surface, default in the rustfava embedder ([#1384](https://github.com/rustledger/rustledger/issues/1384) Phase 4) |

## Data Flow

### Validation Pipeline

```
Input File
    │
    ▼
┌─────────────────────────────────────┐
│ PARSE (rustledger-parser)           │
│    - Lexer tokenizes input          │
│    - Clean entries convert straight │
│      from tokens; others through    │
│      the lossless tree (ADR 12, 13) │
│    - Streamed by chunks, large      │
│      files in parallel (ADR 11)     │
│    - Recovers from syntax errors    │
│      as beancount's grammar does    │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ LOAD (rustledger-loader)            │
│    - Process includes               │
│    - Parse options                  │
│    - Cache compiled directives      │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 1. SORT (rustledger-loader)         │
│    - Sort by date/type/lineno       │
│      (matches Python's              │
│      entry_sortkey())               │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 2. SYNTH PLUGINS                    │
│    (rustledger-plugin)              │
│    - document_discovery runs        │
│      BEFORE Early validation        │
│      (beancount runs it before      │
│      every other plugin)            │
│    - Plugins declare their pass via │
│      the SynthPlugin marker trait;  │
│      the registry's typed Vec       │
│      → PluginPass::PreBookingSynth  │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 3. EARLY VALIDATION                 │
│    (rustledger-validate)            │
│    - Transaction structure checks   │
│    - Posting account errors judged  │
│      and HELD (not yet reported):   │
│      only reported for postings     │
│      booking drops or refuses —     │
│      issues booking interpolation   │
│      would otherwise hide           │
│      (see Python beancount #877)    │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 4. BOOK (rustledger-booking)        │
│    - Interpolate elided amounts     │
│    - Match lots (FIFO/LIFO/HIFO/…)  │
│    - Compute cost basis             │
│    - Fill in cost.number_per from   │
│      total cost specs               │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 5. PARTITION + REGULAR PLUGINS      │
│    (rustledger-plugin)              │
│    - Every declared plugin, auto_   │
│      accounts included, runs AFTER  │
│      booking, in declared order, so │
│      cost-spec-reading plugins see  │
│      filled-in number_per           │
│    - Native + WASM + Python         │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 6. LATE VALIDATION                  │
│    (rustledger-validate)            │
│    - On what the plugins produced,  │
│      as beancount validates:        │
│    - Open/close/pad/note/document,  │
│      posting presence and dates     │
│    - Balance assertions             │
│    - Commodity / currency checks    │
│    - Post-booking invariants        │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 7. FINALIZE + RE-MERGE              │
│    (rustledger-loader)              │
│    - Re-merge plugin-emitted        │
│      directives back into the       │
│      sorted stream                  │
│    - Build the final LoadedLedger   │
└─────────────────────────────────────┘
    │
    ▼
Output (errors or success)
```

### Query Pipeline

```
BQL Query String
    │
    ▼
┌─────────────────────────────────────┐
│ 1. PARSE QUERY                      │
│    - Tokenize SQL-like syntax       │
│    - Build query AST                │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 2. LOAD LEDGER                      │
│    - Full validation pipeline       │
│    - Build posting database         │
└─────────────────────────────────────┘
    │
    ▼
┌─────────────────────────────────────┐
│ 3. EXECUTE                          │
│    - Filter (WHERE)                 │
│    - Group (GROUP BY)               │
│    - Aggregate (SUM, COUNT, etc)    │
│    - Sort (ORDER BY)                │
└─────────────────────────────────────┘
    │
    ▼
Result Table
```

## Key Design Decisions

### 1. Error Recovery Parser

The parser continues after syntax errors, collecting as many errors as possible in one pass. This provides a better user experience than stopping at the first error.

See: [ADR-0003: Parser Design](adr/0003-parser-design.md)

### 2. Crate Separation

Each crate has a single responsibility and can be used independently:

- Want just parsing? Use `rustledger-parser`
- Want validation? Use `rustledger-validate` (depends on parser)
- Want queries? Use `rustledger-query`

See: [ADR-0001: Crate Organization](adr/0001-crate-organization.md)

### 3. Error Types

Each crate defines its own error type. The CLI crate uses `anyhow` to unify them. Library crates use `thiserror` for precise error types.

See: [ADR-0002: Error Handling](adr/0002-error-handling.md)

### 4. Plugin System

Plugins are executed by `run_plugins()` in `rustledger-loader`, the single source of truth for all file-declared plugin execution (native, WASM, and Python). The CLI additionally supports `--plugin` flags for CLI-specified WASM plugins that run as post-processing. Three plugin backends:

- **Native plugins** (30+): Rust implementations, zero serialization overhead
- **WASM plugins**: Any language compiled to WASM, sandboxed via wasmtime
- **Python plugins**: CPython compiled to WASI, runs existing beancount plugins

Plugin execution is **split across two passes** of the pipeline (see the seven-step diagram above). Native plugins declare which pass they belong to via marker subtraits — `SynthPlugin` or `RegularPlugin` — each of which extends the base `NativePlugin` capability. The registry stores them in two separately-typed `Vec`s, and the loader looks up the pass-appropriate kind directly through `find_synth` / `find_regular`. This selects between the two `PluginPass` variants:

- **Synth plugins** (`PluginPass::PreBookingSynth`) run **before Early validation**. The one synth plugin is `document_discovery`, which beancount runs before every other plugin and whose `document` entries carry no amounts.

- **Regular plugins** (`PluginPass::PostBooking`) — every plugin implementing `RegularPlugin`, `auto_accounts` included — run **after booking**, in the order the file declares them, as beancount runs them. The Early validator judges posting accounts against the stream plus the Opens `auto_accounts` will insert (`early_validation_view`), so it sees those accounts without the plugin running out of order. This is the right phase for plugins that consume booked output, particularly cost-spec readers that need `cost.number_per` filled in from a total cost spec (the booking engine computes this). Validators that need post-interpolation amounts also belong here.

After the regular pass, **Late validation** runs on what the plugins produced, matching beancount's order (plugins, then validation): every account-name check (`open`, `close`, `pad`, `balance`, `note`, `document`, posting presence and dates), balance assertions, commodity checks and post-booking invariants. A renaming plugin is therefore validated under its new names, and a directive a plugin inserts gets the same checks as a written one. Then the loader finalizes the ledger by re-merging plugin-emitted directives into the sorted stream.

### 5. Binary Cache

Parsed ledgers are cached to disk in a binary format (rkyv) so subsequent runs can skip parsing entirely. The cache is stored as a hidden dotfile alongside the source — `ledger.beancount` → `.ledger.beancount.cache` — matching Python beancount's `.{filename}.picklecache` convention.

The cache header stores a BLAKE3 hash over every source file's path, modification time, and size (the main ledger and all transitively-`include`d files). On load, the hash is recomputed from the cached file list; any mismatch rejects the cache and the ledger is re-parsed. File contents themselves are not hashed — content-based invalidation is a possible future improvement but isn't currently implemented.

Two environment variables, both compatible with Python beancount, control the cache: `BEANCOUNT_DISABLE_LOAD_CACHE` to opt out entirely, and `BEANCOUNT_LOAD_CACHE_FILENAME` to redirect to a custom path (with `{filename}` substitution). See [`rledger check`](../commands/check.md#cache-file) for usage details.

The cache is written atomically: the archive is streamed to a temporary file beside the cache (`<cache>.<pid>.<n>.tmp`) and renamed over the cache only once complete, so a concurrent reader never sees a half-written cache, and a failed write leaves the previous cache in place.

## Performance Characteristics

| Operation | Complexity | Notes |
|-----------|------------|-------|
| Parsing | O(n) | Single pass, no backtracking |
| Validation | O(n) | Linear scan of directives |
| Balance query | O(n) | Aggregates all postings |
| Account lookup | O(1) | Hash map |
| Lot matching | O(m) | m = lots in inventory |

Memory usage is proportional to ledger size. Peak memory is below Beancount 3's at every size [measured](performance.md#results): on the flat balance report, about half of it at 10K transactions and two thirds at 100K and 1M on a first run, and under a third on a load-cache hit, due to:

- No Python object overhead
- Efficient string interning
- SmallVec for small collections
