---
title: Migrating from Python Beancount
description: Switch from Python beancount to rustledger
---

# Migrating from Python Beancount

rustledger is designed as a drop-in replacement for Python beancount, and checks a ledger more than 50x faster (see [Performance](../reference/performance.md)).

## Quick Start

Your existing beancount files work as-is:

```bash
# Validate with rustledger
rledger check ledger.beancount

# Run queries
rledger query ledger.beancount "SELECT account, sum(position) GROUP BY account"
```

## Compatibility

### Fully Compatible

- All beancount syntax
- All directive types (transaction, balance, open, close, etc.)
- All booking methods (FIFO, LIFO, STRICT, etc.)
- BQL query language
- Include directives
- Options
- Metadata

### Plugin Compatibility

| Plugin | Status | Notes |
|--------|--------|-------|
| `auto_accounts` | ✅ Native | Faster implementation |
| `implicit_prices` | ✅ Native | Faster implementation |
| `check_commodity` | ✅ Native | |
| `coherent_cost` | ✅ Native | |
| `leafonly` | ✅ Native | |
| `noduplicates` | ✅ Native | |
| `onecommodity` | ✅ Native | |
| `sellgains` | ✅ Native | |
| `unique_prices` | ✅ Native | |
| Custom Python plugins | ⚠️ Sandboxed | Run in a CPython-WASI sandbox if self-contained, referenced by file path; needs a build with the plugin runtimes |

See [Plugins Reference](../reference/plugins.md) for full list.

### Known Differences

1. **Decimal precision**: both keep 28 significant digits. Python beancount's `decimal` context has `prec = 28`, and rustledger's `Decimal` holds 28–29. So an amount, a running balance or a merged lot is exact to 28 significant digits in both, and the last digit rounds the same way. For example, a lot of `1e20` units merged with `1e-15` units on the same date keeps `1e20`, a relative difference below 1e-28.
   The difference is **magnitude**: Python's context reaches about 1e999999, while `Decimal` tops out near 7.9e28. Where a result can't be represented, rustledger escalates to exact arithmetic or reports an overflow error. It never stores a clamped number.
   A per-unit cost or price derived from a total (a total cost, a compound cost, a total price `@@`) is divided as Python divides it, so it has the same digits and scale: 10 USD over 4 units is `2.5`, over 3 units `3.333333333333333333333333333`. Two shapes can't be held by `Decimal`, which has at most 28 decimal places and no exponent. A quotient Python writes below `1e-28` (any inexact one under 0.1, like 1/11) is rounded to 28 places, so it has fewer digits than Python's (one fewer for 1/11). And Python's exponent form (`2E+1` for 10 over 0.5 units) is written plainly (`20`), the same value.
   A per-unit rounded to 28 places still books: the lot keeps its exact total beside it, and the total is what weighs the posting and its sales. So a total cost of 1 USD over 30000000000 units balances against `-1 USD` exactly, where bean-check reports `(-1E-28 USD)` from its own per-unit times the units. A per-unit below `1e-28`, which `Decimal` can't hold at all, is refused with a `BOOK` error that says so.

1. **Error messages**: Format differs but contains same information.

1. **Plugin loading**: a custom Python plugin is referenced by file path and runs in a sandbox that sees only the standard library and a beancount compatibility shim (see [Custom Python Plugins](#custom-python-plugins-reference-by-file-path)). Release binaries leave the plugin runtimes out; `cargo install rustledger` includes them.

1. **Repeated same-day lots** (no longer a difference since v0.23.0):
   buying the same holding more than once on one day at the same cost and
   label creates **one** lot in both engines, as Python beancount always
   has. Earlier rustledger releases kept one lot per purchase. When a lot at
   another cost was bought between two such purchases, FIFO and LIFO then
   consumed the lots in a different order from Python, so cost basis and
   realized gains could differ, or a later reduction naming an explicit cost
   could fail on one engine only. If you compared figures with an older
   release and saw that kind of difference on a holding bought several times
   in one day, upgrade. Use distinct labels (`{10.00 USD, "morning"}`) to
   keep same-day purchases apart. Fixed in
   [#2118](https://github.com/rustledger/rustledger/issues/2118).

1. **Adding to one side of a long-and-short holding**: if an account holds a
   commodity both long and short, a posting whose cost names a lot of its
   own sign adds to that side as a new lot, dated the transaction date.
   Holding `-2 X {101 USD}` and `5 X {102 USD}`, buying `3 X {102 USD}` gives
   a separate `3 X {102 USD}` lot. Python beancount's lot matching ignores
   sign, so it merges those units into the existing 102 lot, which gives them
   that lot's older acquisition date, and it rejects the same posting (`Not
   enough lots to reduce`) when the quantity is larger than that lot. Units
   and cost basis agree; the lot date, and whether the ledger is accepted,
   can differ. A cost that matches no lot on either side is rejected by
   both, as is a posting that names only a lot date or label. Decided in
   [#2384](https://github.com/rustledger/rustledger/issues/2384).

The [Compatibility Report](../reference/compatibility.md#known-differences)
lists every known difference, with examples.

## Migration Steps

### 1. Install rustledger

```bash
cargo install rustledger
```

### 2. Validate Your Ledger

```bash
rledger check ledger.beancount
```

Compare output with Python beancount:

```bash
bean-check ledger.beancount
```

### 3. Test Reports

```bash
# Balance report
rledger report ledger.beancount balances

# Compare with
bean-report ledger.beancount balances
```

### 4. Test Queries

```bash
rledger query ledger.beancount "SELECT account, sum(position) GROUP BY account"
```

### 5. Update Your Workflow

Replace beancount commands:

| Python Beancount | rustledger |
|------------------|------------|
| `bean-check` | `rledger check` |
| `bean-query` | `rledger query` |
| `bean-report` | `rledger report` |
| `bean-format` | `rledger format` |
| `bean-price` | `rledger price` |
| `bean-extract` | `rledger extract` |

Or install wrapper scripts so existing scripts work without changes:

```bash
rledger compat install
```

### 6. Update Editor

If using VS Code or other editors with Python beancount LSP, switch to rustledger LSP for better performance.

## Plugin Migration

### Custom Python Plugins

For custom Python plugins, you have options:

1. **Run it as it is**: reference the `.py` file by path (see [below](#custom-python-plugins-reference-by-file-path)); it runs in the CPython-WASI sandbox if it is self-contained
1. **Write a WASM plugin**: in Rust, compiled to WebAssembly (see [Custom Plugins](../guides/custom-plugins.md))
1. **Rewrite it as a native plugin**: add it to `rustledger-plugin/src/native/plugins/`

### Check Plugin Equivalents

Many Python plugins have native Rust equivalents. When a plugin name matches a built-in, the declaration is **unchanged** — it resolves to the native Rust implementation:

```beancount
; Before (Python) and after (rustledger) — identical.
; Resolves to the native `auto_accounts`, not Python.
plugin "beancount.plugins.auto_accounts"
```

The name must be exact: the bare name (`auto_accounts`), `beancount.plugins.<name>`, or the exact module path of the third-party plugin a native one stands in for (`beancount_reds_plugins.zerosum.zerosum`; the list is in [Supported Python Plugins](../reference/plugins.md#supported-python-plugins)). A misspelled path such as `beancount.plugin.auto_accounts` does not run the native plugin: it is an error (E8004, or E8005 in a build without the plugin runtimes), as beancount fails to import it.

### Custom Python Plugins: Reference by File Path

beancount's **module-name** plugin syntax does **not** carry over for custom plugins (those without a native equivalent). rustledger does not search the system Python path, so a bare module name is rejected — reference the file directly instead:

```beancount
; ❌ Not supported for a custom plugin
plugin "mypackage.mymodule"

; ✅ Reference the .py file (absolute, or relative to the ledger)
plugin "/abs/path/to/mymodule.py"
```

The plugin also runs in a sandbox that cannot see your virtualenv, so it must be **self-contained** (standard library plus the bundled beancount compat shim). See [Referencing a Python Plugin](../reference/plugins.md#referencing-a-python-plugin) for the full model.

## Performance Comparison

`rledger check` against `bean-check` (Beancount 3), first run with no load cache, from the
nightly benchmarks of 2026-12-01 on a 4-vCPU CI runner:

| Ledger | bean-check | rledger check | Speedup |
|--------|-----------:|--------------:|--------:|
| 10,000 txns, hledger's journal | 1.0s | 0.09s | 11x |
| 100,000 txns, hledger's journal | 12s | 1.00s | 12x |
| 1,000,000 txns, hledger's journal | 121s | 11s | 11x |
| 10,000 txns, lots, metadata, balances, prices | 1.4s | 0.11s | 13x |
| 100,000 txns, lots, metadata, balances, prices | 29s | 1.3s | 22x |

The [Performance](../reference/performance.md) page has the method, the cached runs, the
other reports and peak memory.

## Troubleshooting

### Plugin Error E8004 or E8005

`plugin "some.module"` names a module rustledger has no native implementation of, under that exact path. Check the spelling against [Plugins Reference](../reference/plugins.md), reference a self-contained Python plugin by its file path, or open an issue. A release binary, built without the plugin runtimes, reports E8005 instead, saying the runtimes are missing and naming `cargo install rustledger`.

### Different Balance

Check for precision differences:

```bash
# Python
bean-query ledger.beancount "SELECT sum(position) WHERE account ~ 'Assets'"

# rustledger
rledger query ledger.beancount "SELECT sum(position) WHERE account ~ 'Assets'"
```

If amounts differ by tiny fractions (e.g., 1e-20), it's a precision difference and can be ignored.

### Query Syntax Differences

BQL is compatible, but check:

- Date literals: Use `2024-01-15` not `"2024-01-15"`
- Regex: Use `account ~ "pattern"` for regex matching

## See Also

- [Installation](../getting-started/installation.md) - Install rustledger
- [Commands](../commands/index.md) - Command reference
- [Plugins](../reference/plugins.md) - Plugin compatibility
