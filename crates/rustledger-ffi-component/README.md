# rustledger-ffi-component

Rustledger embedding as a **WASI Preview 2 / Component Model** component,
replacing the hand-rolled JSON-RPC wire shape of `rustledger-ffi-wasi`. Part of
the WASI-p1 → p2 migration ([#1384](https://github.com/rustledger/rustledger/issues/1384)).

`wit/world.wit` is the single source of truth for the wire shape; `src/lib.rs`
and `src/convert.rs` implement the `rustledger` world's exports. The contract
is `rustledger:ledger@6.x`; the `package` line of `world.wit` gives the exact
version, and its doc comments say what changed in each version. 5.0.0 added
the ledger's experimental `use_total_cost_lot_matching` option: it is reported
in `ledger-options`, and every free `builder` / `format` function that takes
directives back gains a `use-total-cost-lot-matching` parameter (pass the value
`info()` reported), so a sale booked at its stated total converts back. 5.1.0
added `importer.extract-outcomes` (every input row accounted for: each entry's
source row and the coded diagnostics) and fills `code`, `line` and
`entry-index` on `importer.extract`'s warnings. 6.0.0 changed the `interval`
record, a query cell, to `relativedelta`'s `years`, `months` and `days`
(replacing `count` and `interval-unit`), so months and days add into one
interval.

## Status

- **Workspace member**, not on crates.io (`publish = false`) — but it *is*
  released: the built wasip2 component is shipped as a prebuilt `.wasm` artifact
  on GitHub releases (v0.16.3+).
- **The full export surface is implemented and builds as a real wasip2
  component**, across five interfaces: `ledger` (load / validate / query / batch
  + their `-file` variants, plus a stateful `session` resource), `builder`
  (create / create-batch / filter / clamp / query-entries), `util` (types /
  is-encrypted / get-account-type), `format` (source / file / entry / entries /
  loaded), `importer` (identify / infer / extract / extract-outcomes). It imports one host
  interface, `host` (`decrypt`, for encrypted ledgers).
- Exports reuse `rustledger-ffi-wasi`'s loader/query/ops logic via shared
  helpers; the core→WIT conversion lives in `src/convert.rs` (core directives
  map straight to WIT — there is no JSON DTO middle layer).
- **Parity-tested** by `rustledger-ffi-component-tests`: it instantiates the
  built component in a wasmtime host (typed `bindgen!`, no JSON-RPC) and asserts
  agreement with the reused `rustledger-ffi-wasi` path.
- **The default rustfava backend** — rustfava loads this prebuilt wasip2
  component as its primary embedding path
  ([#172](https://github.com/rustledger/rustledger/issues/172) /
  rustfava [#183](https://github.com/rustledger/rustfava/pull/183), Phase 4).
  The JSON-RPC (wasip1) surface of `rustledger-ffi-wasi` was removed in Phase 5
  ([#1419](https://github.com/rustledger/rustledger/issues/1419)), which is now
  complete; `rustledger-ffi-wasi` is retained slimmed as shared FFI-support
  helpers (loader orchestration + WIT-input construction + `compute_directive_hash`).

```bash
# the wasip2 target lives in the default dev shell (flake.nix)
cargo build -p rustledger-ffi-component --target wasm32-wasip2
wasm-tools print target/wasm32-wasip2/debug/rustledger_ffi_component.wasm | head -1   # => (component …

# validate / regenerate the contract directly
wasm-tools component wit crates/rustledger-ffi-component/wit/world.wit
wit-bindgen rust crates/rustledger-ffi-component/wit/world.wit --out-dir /tmp/g
```

## Scope covered

**Read surface** (`interface ledger`) — `version`, `load`, `validate`, `query`,
and their `-file` variants. `load` takes `load(source, filename, expand-pads)`:
the `filename` is recorded as the directives' source location (pass `<stdin>` if
unknown), and `expand-pads` (bool, #1628) opts into materializing `pad`
directives into synthesized `Padding` transactions. Translated 1:1 from
`types/output.rs`: `amount`,
`cost-number`, `cost`, `meta`/`meta-value`, `posting`, all 12 `directive` cases,
`error`, `plugin`, `source-include`, `ledger-options`, `position`,
`column-info`, `query-value`, and the load/validate/query result records.

**Construction & transformation** (`interface builder`) — `create` /
`create-batch` (from `types/input.rs`: `input-cost` = `cost` + the `merge`
average-cost marker, `input-posting`, 12 `input-directive` cases; both fallible,
batch all-or-nothing per the handler) plus `filter` / `clamp` over a date window
(`entry.filter` / `entry.clamp`). Reuses `amount`, `cost-number`, `meta-value`;
input metadata is user key/values only (source location is assigned on load).

`clamp` preserves the source provenance (`filename`/`lineno`) of in-window
directives — it routes through the shared, meta-preserving `commands::clamp` and
matches its outputs back to the original WIT directives. Only the *synthesized*
opening-balance/summary boundary transactions get synthetic source locations.

`query-entries` runs a typed BQL query directly against an already-loaded
directive set — the counterpart to `filter`/`clamp`. The embedder passes the
directives it holds (e.g. a filtered view) instead of source text, so there is
no re-parse and no re-render to beancount text. It runs with DEFAULT ledger
options (#1766); prefer `session.from-entries-with-options` + `session.query`,
which carries the ledger's own account roots.

**Batch** (`interface ledger`) — `batch` / `batch-file` (`query.batch`): load
once, run several queries.

**Session** (`interface ledger`, `resource session`) — a stateful, typed handle
to a loaded, booked ledger held inside the component. The host constructs one
(`constructor(source)`, the static `from-file(path, …)`, or — for a directive
set the host already holds — `from-entries` / `from-entries-with-options(entries,
options)`, the latter carrying the ledger's options so `query` classifies with
its `name-*` roots, 3.7.0/#1766), then runs
`info` (materialize the load result once), `account-type`, `query`, `filter`,
`clamp`, `dedup` (flag import candidates that duplicate a held entry) and
`format` (render the held entries with the ledger's display precision)
against the *held* ledger. Because the booked core directives stay inside the
component, these calls re-use the parse/booking with no re-parse and no
re-render — where the free `load`/`query`/`clamp` functions re-parse `source`
(or force the host to re-serialize entries to text) on every call, and operating
on the held core directives also avoids round-tripping through the host's
directive representation.

**Util** (`interface util`) — `types` / `is-encrypted` / `get-account-type`
(`util.types` / `util.isEncrypted` / `util.getAccountType`).

**Format** (`interface format`) — `format-source` / `-file` / `-entry` /
`-entries` / `-loaded`; the entry variants reuse the builder input conversion +
`canonicalize_directives`.

**Importer** (`interface importer`) — `identify` / `infer` / `extract`: the
`rledger extract` engine over statement bytes the host passes in.

## Modeling decisions (and what the translation surfaced)

1. **`cost` is defined once and reused for posting cost *and* position cost.**
   The consistency that #1399 had to enforce by hand + review is now structural
   — `cost.number` is one `cost-number` variant everywhere, by construction.

1. **`meta-value` is a closed, non-recursive variant.** The JSON DTO types user
   metadata as arbitrary `serde_json::Value`, but it is only ever produced from
   `MetaValue` — a finite set (text / number / bool / amount / null) with no
   nesting. So the "recursive meta-value" risk flagged in the plan does **not**
   exist on this side; it maps cleanly.

1. **The Component Model forbids recursive types.** Verified: `wasm-tools`
   rejects a `query-value` that contains itself, even through a `list`. The only
   self-referential query cells — BQL `object` (map of cells) and `set` (list of
   cells) — are therefore carried in a single, clearly-named `json(string)`
   escape-hatch case rather than awkwardly flattened. Every other cell is fully
   typed; `object`/`set` are rare in real query output. `metadata` stays typed
   because its values are already flat strings. **This is the one place WIT
   can't fully express the JSON shape** — the key finding of Phase 1.

1. **Per-result `api_version` dropped in favor of a `version()` func.** Under a
   versioned WIT contract the wire shape *is* the version; stamping an
   `api_version` string onto every response is a JSON-RPC-ism. `version()`
   remains for runtime negotiation.

1. **Maps → ordered `list<tuple<...>>`.** WIT has no map type; `Meta.user`,
   `display_precision`, `inferred_tolerance_default` become key/value lists
   (which also preserves source order).

## Known gaps / remaining work

- ~~**Metadata fidelity:** numeric metadata surfaces as `meta-value::text`.~~
  **Resolved** in Phase 5 (#1419): the component now converts core directives
  straight to WIT (`directive_from_core`), reading the typed `MetaValue` directly
  instead of the stringified JSON DTO — so numeric metadata is now a typed
  `meta-value::number`.
- **Broaden parity coverage** (all exports; field-level diff) and wire the
  component-build step + an end-to-end `load-file` parity test into CI ([#1402](https://github.com/rustledger/rustledger/issues/1402)).
- ~~**Phase 5** — deprecate then remove the JSON-RPC (wasip1) surface and the
  shared `Directive → JSON` DTO.~~ **Done**
  ([#1419](https://github.com/rustledger/rustledger/issues/1419)): the JSON-RPC
  surface and the DTO are gone, the component converts core directives straight
  to WIT (`directive_from_core`), and `rustledger-ffi-wasi` is retained slimmed
  as shared FFI-support helpers (FFI glue kept out of core `rustledger-loader`).
  Phase 3 (release artifact) and Phase 4 (rustfava migration — now the default
  backend) were already done; with Phase 5 complete the
  [#1384](https://github.com/rustledger/rustledger/issues/1384) plan has no open
  phases.
