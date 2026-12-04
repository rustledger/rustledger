---
title: rledger format
description: Auto-format beancount files
---

# rledger format

Automatically format beancount files for consistent style.

## Usage

```bash
rledger format [OPTIONS] [FILE]...
```

## Arguments

| Argument | Description |
|----------|-------------|
| `FILE...` | One or more beancount files to format (uses config default if not specified) |

## Options

| Option | Description |
|--------|-------------|
| `-P, --profile <PROFILE>` | Use a profile from config |
| `-o, --output <OUTPUT>` | Output file (only valid with single input file) |
| `-i, --in-place` | Format file(s) in place |
| `--check` | Check if file is formatted (exit 1 if not) |
| `--diff` | Show diff when using --check |
| `--ledger <ROOT>` | Ledger root to read display declarations from (see [Ledger root](#ledger-root)) |
| `--no-ledger` | Do not look for a ledger root; format as a standalone text transform |
| `-v, --verbose` | Show verbose output |

A file with parse errors is not formatted: `format` prints the errors and exits 2, and leaves the file as it is.

## Ledger Root

`format` formats each file as text, but a display declaration such as `option "render_commas"` or a commodity's `render_commas:` metadata usually lives in the ledger's root file while the postings live in an `include`d one. To honor it, `format` looks for the nearest root journal at or above each file (`main.bean`, `main.beancount`, `ledger.bean`, `ledger.beancount`, `journal.bean`, `journal.beancount`, `index.bean`, `index.beancount`, in that order), and applies its declarations to the files that root includes.

The search stays inside the file's project: it looks no higher than the nearest `.git`, `.hg` or `.jj` directory below `$HOME`, or, outside a repository, only in the file's own directory. A ledger in `~` or `/` is never read by accident; that is the rule the language server applies to a file outside every workspace folder, so a file formats the same on save as in a pre-commit hook.

- `--ledger <ROOT>` names the root instead, wherever it is, and applies its declarations to every file formatted, included or not.
- `--no-ledger` turns the search off, so the output depends only on the file's own bytes.

A ledger that declares nothing formats exactly as with `--no-ledger`.

## Examples

### Preview Formatting

```bash
# Print formatted output (doesn't modify file)
rledger format ledger.beancount
```

### Format In Place

```bash
rledger format --in-place ledger.beancount
```

### Format Multiple Files

```bash
rledger format --in-place *.beancount
```

### Check Formatting (CI/Pre-commit)

```bash
# Exit with error if not formatted
rledger format --check ledger.beancount

# Show diff of what would change
rledger format --check --diff ledger.beancount
```

### Pre-commit Hook

Add to `.git/hooks/pre-commit`:

```bash
#!/bin/bash
for file in $(git diff --cached --name-only | grep '\.beancount$'); do
  rledger format --in-place "$file"
  git add "$file"
done
```

## Formatting Rules

The formatter writes one canonical form, with no settings, as `bean-format` does:

- **Alignment**: Posting numbers are right-aligned in one column for the whole file, so the currencies line up. The column is measured in display width, so accounts with wide characters line up on screen
- **Indentation**: 2 spaces inside a directive; tabs are converted
- **Numbers**: Written with the decimal places they have; thousands separators are dropped unless the ledger declares `render_commas` (see [Ledger root](#ledger-root))
- **Blank lines**: Kept where the file has them, between directives and around comments, as `bean-format` keeps them; a blank line inside a directive is removed
- **Comments**: Kept as written
- **Line endings**: LF on every line the formatter writes

Formatting never changes what the file means, and formatting the output again gives the same output.

### Before

```beancount
2024-01-15 * "Coffee shop"
  Expenses:Food:Groceries     5.5 USD
      Assets:Cash    -125.00 USD
```

### After

```beancount
2024-01-15 * "Coffee shop"
  Expenses:Food:Groceries      5.5 USD
  Assets:Cash               -125.00 USD
```

## See Also

- [check](check.md) - Validate your ledger
