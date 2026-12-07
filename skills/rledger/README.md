# rledger plugin

An agent skill that teaches Claude to work with [Beancount](https://beancount.github.io/) plain-text accounting ledgers through `rledger`, the command-line tool of [rustledger](https://github.com/rustledger/rustledger), a fast Rust implementation of Beancount.

With it, Claude can validate a ledger and fix its errors, answer questions with BQL queries, format files, run reports (balance sheet, income statement, holdings, capital gains, returns, budgets) and import bank statements.

## Install

In Claude Code:

```
/plugin marketplace add rustledger/rustledger
/plugin install rledger@rustledger
```

## What it runs

The plugin is instructions only: a `SKILL.md` and reference pages. It has no hooks, MCP servers, scripts or binaries, and sends no data anywhere.

Claude runs the `rledger` binary already installed on your machine, on the ledger files you point it at. `rledger` works locally, with two exceptions that use the network:

- `rledger price` fetches commodity prices from the online sources named in your commodities' `price:` metadata. The skill names only its `--dry-run` form, which shows what would be fetched.
- The first time a ledger loads a Python plugin, `rledger` downloads a sandboxed CPython-WASI runtime from GitHub (checksum-verified) and caches it.

Neither sends your ledger anywhere. If `rledger` is not installed, the skill lists the install commands (Homebrew, Scoop, Cargo, release binaries) for you to choose from.

## Privacy

The plugin and the rustledger project collect nothing: no analytics, no accounts, no data sent to the project.

- What Claude reads from your ledger (balances, payees, transactions) becomes part of your conversation with Claude and is handled under your Claude account's data settings and [Anthropic's privacy policy](https://www.anthropic.com/legal/privacy).
- `rledger` itself runs on your machine and reads only the files it is given. Its two network uses are listed above: `rledger price` sends commodity symbols (such as `AAPL`), never ledger contents, to the price sources you configured, and the one-time CPython-WASI download is a plain file download from GitHub.

## Requirements

`rledger` from rustledger, ideally the release matching this plugin's version. See the [installation guide](https://github.com/rustledger/rustledger/blob/main/docs/getting-started/installation.md).

## License

GPL-3.0-only, like rustledger.
