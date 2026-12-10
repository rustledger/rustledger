---
title: Commands Reference
description: Complete CLI reference for rustledger
---

# Commands Reference

rustledger provides several commands for working with beancount ledgers.

## Commands

| Command | Description |
|---------|-------------|
| [check](check.md) | Validate ledger files |
| [query](query.md) | Run BQL queries |
| [report](report.md) | Generate financial reports |
| [format](format.md) | Auto-format beancount files |
| [extract](extract.md) | Import from bank statements |
| [price](price.md) | Fetch commodity prices |
| [doctor](doctor.md) | Debugging and diagnostic tools |
| [config](config.md) | Manage configuration |
| [add](add.md) | Add transactions to beancount files |
| [split](split.md) | Split a file into one file per year or month |
| [merge](merge.md) | Inline a ledger's includes back into one file |
| compat | Install or uninstall bean-* compatibility wrapper scripts |
| explain | Explain a validation error code (e.g. `E2001`), or list all codes |
| [verify](verify.md) | **Experimental.** Check ledger periods against bank statements (read-only) |
| [settle](settle.md) | **Experimental.** Link the entries a bank statement settles (dry run unless `--write`) |
| [lint](lint.md) | Non-fatal advisory passes (transfer pairs, linked transit transfers, transactions across account groups, closed accounts with a balance, control characters) |
| completions | Generate shell completions |

## Global Options

These options work with all commands:

```
-P, --profile <PROFILE>            Use a specific profile from config
    --plugin-max-time-secs <SECS>  Time budget for each WASM or Python plugin call and WASM importer call (default: 30, or `[plugins] max_time_secs`)
    --plugin-max-memory-mb <MB>    Memory cap, in MiB, for each WASM or Python plugin or WASM importer call (default: 256, or `[plugins] max_memory_mb`; at most 4096)
-h, --help                         Print help
-V, --version                      Print version
```

See [Plugin Time Budget](../getting-started/configuration.md#plugin-time-budget) and [Plugin Memory Cap](../getting-started/configuration.md#plugin-memory-cap).

## Specifying the Ledger File

Most commands require a beancount file:

```bash
# Explicit file path
rledger check ledger.beancount

# Use RLEDGER_FILE environment variable
export RLEDGER_FILE="~/finances/main.beancount"
rledger check

# Use profile from config
rledger check -P personal
```

## Exit Codes

| Code | Meaning |
|------|---------|
| 0 | Success |
| 1 | Error (validation errors, a query or report that failed, etc.) |
| 2 | Invalid usage (bad arguments, no `FILE` and no configured default), or a command that could not run on its input: a ledger file that does not exist (in every command), `check` on a file it cannot read, `format` on a file with parse errors, a `lint` that cannot answer, a `split` or `merge` that failed |

## Bean-\* Aliases

For compatibility with Python beancount, rustledger can install wrapper scripts:

```bash
rledger compat install          # installs to same directory as rledger
rledger compat install --prefix ~/bin  # or a custom directory
rledger compat uninstall        # removes them
```

| Wrapper | Equivalent |
|---------|------------|
| `bean-check` | `rledger check` |
| `bean-query` | `rledger query` |
| `bean-format` | `rledger format` |
| `bean-report` | `rledger report` |
| `bean-doctor` | `rledger doctor` |
| `bean-extract` | `rledger extract` |
| `bean-price` | `rledger price` |
