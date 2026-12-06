---
title: rledger edit
description: "Change one entry of a ledger file and keep every other byte"
---

# rledger edit

Change one entry of a beancount file in place. Only the text of the edited part
of the entry is written; every other byte of the file (comments, blank lines,
indentation, tabs, CRLF line endings, a byte-order mark, a missing final
newline) stays exactly as it was. The edited file is parsed again before it is
written, and the edit is refused unless it reads back as the original entries
with exactly the requested change. See
[ADR-0014](../reference/adr/0014-format-preserving-edits.md) for the design.

## Usage

```bash
rledger edit set-meta    FILE --line N KEY VALUE [--string]
rledger edit remove-meta FILE --line N KEY
rledger edit set-amount  FILE --line N AMOUNT [--posting N]
rledger edit delete      FILE --line N
```

`--line N` names the entry: any line of it (its header, a posting, a metadata
line). Lines count from 1.

## Operations

| Operation | What it does |
|-----------|--------------|
| `set-meta` | Sets an entry-level metadata key. An existing value is rewritten in place (its comment stays); a new key gets its own line after the entry's metadata, with the entry's indentation. `VALUE` is written as in a ledger (`"text"` with its quotes, `12.5`, `2024-01-31`, `TRUE`, `Assets:Cash`, `10 USD`); with `--string` it is taken as text as it is. |
| `remove-meta` | Removes an entry-level metadata line. |
| `set-amount` | Sets a transaction posting's amount (`-12.50 USD`). Only the amount is rewritten: the account, cost, price and comment stay. The posting is the one on `--line`, or `--posting N` (1-based) of the entry. |
| `delete` | Deletes the entry's own lines. Comments above it stay. |

## Options

| Option | Description |
|--------|-------------|
| `--line <N>` | Any line of the entry to edit |
| `-n, --dry-run` | Print the edited file instead of writing it |

## Example

```bash
rledger edit set-meta ledger.beancount --line 120 receipt '"2024/jan.pdf"'
rledger edit set-amount ledger.beancount --line 122 '-13.99 USD'
```

A file with parse errors is refused: which text belongs to which entry is only
known for text the parser understood. The file is replaced atomically (written
beside it, then renamed over it), and an encrypted file is refused.
