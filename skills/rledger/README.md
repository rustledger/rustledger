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

- `rledger price` fetches commodity prices from the online sources named in your commodities' `price:` metadata. The skill names only its `--dry-run` form, which lists what would be fetched without using the network, and tells Claude to run a real fetch only when you explicitly ask for one.
- The first time a ledger loads a Python plugin, `rledger` downloads a sandboxed CPython-WASI runtime from GitHub (checksum-verified) and caches it. The skill tells Claude to warn you before the first check of such a ledger.

Neither sends your ledger anywhere. The only other command the skill names that changes anything outside your ledger files, `rledger compat install` (which writes `bean-*` wrapper scripts), is likewise run only when you ask.

The skill never installs or downloads anything itself, and never fetches documentation from the web: its references are bundled. If `rledger` is not installed, Claude stops and asks you to install it; see [Installing rledger](#installing-rledger).

## Privacy

The plugin and the rustledger project collect nothing: no analytics, no accounts, no data sent to the project.

- What Claude reads from your ledger (balances, payees, transactions) becomes part of your conversation with Claude and is handled under your Claude account's data settings and [Anthropic's privacy policy](https://www.anthropic.com/legal/privacy).
- `rledger` itself runs on your machine and reads only the files it is given. Its two network uses are listed above: `rledger price` sends commodity symbols (such as `AAPL`), never ledger contents, to the price sources you configured, and the one-time CPython-WASI download is a plain file download from GitHub.

## Requirements

`rledger` from rustledger, ideally the release matching this plugin's version.

## Installing rledger

Install `rledger` yourself before using the skill; Claude will not install it for you.

| Platform | Command |
|----------|---------|
| macOS, Linux | `brew install rustledger` |
| Arch Linux | `yay -S rustledger-bin` |
| Windows | `scoop bucket add rustledger https://github.com/rustledger/scoop-rustledger && scoop install rustledger` |
| Cargo | `cargo binstall rustledger` or `cargo install rustledger` |
| Nix | `nix run github:rustledger/rustledger` |
| Binaries | [GitHub Releases](https://github.com/rustledger/rustledger/releases) |

More (Fedora, Docker): the [installation guide](https://github.com/rustledger/rustledger/blob/main/docs/getting-started/installation.md). Release binaries (Homebrew, Scoop, GitHub Releases, `cargo binstall`) leave out the Python and WASM plugin runtimes; `cargo install rustledger` includes them.

## License

GPL-3.0-only, like rustledger.
