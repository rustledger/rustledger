# rustledger for VS Code

[![Open VSX](https://img.shields.io/open-vsx/v/rustledger/rustledger-vscode)](https://open-vsx.org/extension/rustledger/rustledger-vscode)

Thin VS Code client for `rledger-lsp` — all language features are provided by the LSP server.

## Requirements

**`rledger-lsp` is required.** This extension is a thin wrapper that connects VS Code to the LSP server. Without it, no features will work.

```bash
# macOS
brew install rustledger

# Arch Linux
yay -S rustledger-bin

# Cargo
cargo install rustledger-lsp
```

## Installation

### VSCodium, Cursor, Windsurf, Gitpod, Theia, Eclipse Che (Open VSX)

The extension is published on [Open VSX](https://open-vsx.org/extension/rustledger/rustledger-vscode), the extension marketplace these editors use. Search for "rustledger" in the Extensions view, or from a terminal:

```bash
codium --install-extension rustledger.rustledger-vscode
```

### Microsoft VS Code (`.vsix`)

Microsoft VS Code installs only from Microsoft's Marketplace, where the extension is not published. Download `rustledger-vscode.vsix` from the [latest release](https://github.com/rustledger/rustledger/releases/latest), then install:

```bash
code --install-extension rustledger-vscode.vsix
```

Or in VS Code: `Ctrl+Shift+P` → "Extensions: Install from VSIX..." → select the downloaded file.

## Features

All features are provided by `rledger-lsp`:

- **Semantic Highlighting** — rich syntax coloring
- **Diagnostics** — real-time syntax and validation errors
- **Completion** — accounts, currencies, payees, tags, links
- **Hover** — account balances, metadata, directive info
- **Go to Definition** — jump to account and commodity declarations
- **Find References** — find all uses of an account or commodity
- **Rename** — rename accounts across files
- **Formatting** — format documents and selections
- **Document Symbols** — outline view
- **Code Actions** — quick fixes for common issues
- **Inlay Hints** — inline balance and cost annotations

## Extension Settings

| Setting | Default | Description |
|---------|---------|-------------|
| `rustledger.server.path` | `rledger-lsp` | Path to the rledger-lsp binary |
| `rustledger.server.extraArgs` | `[]` | Extra arguments passed to rledger-lsp |
| `rustledger.journalFile` | `""` | Root journal file, absolute or relative to the workspace folder (auto-discovered inside the workspace folder if empty; the only way to use a root above it) |
| `rustledger.rootSearchMaxFiles` | `512` | Most files read while auto-discovering the root journal (1 to 100,000) |
| `rustledger.rootSearchMaxBytes` | `67108864` | Most bytes read while auto-discovering the root journal, 64 MiB by default (1 to 1 GiB) |
| `rustledger.amountColors` | `true` | Show a color swatch beside each amount for its sign (the swatch can disturb `rledger format` alignment) |
| `rustledger.checkForUpdates` | `true` | For a `.vsix` install, check GitHub Releases for a newer version on startup (an Open VSX install is updated by the editor) |

## Commands

| Command | Description |
|---------|-------------|
| `rustledger: Restart Language Server` | Restart the LSP server (useful after updating `rledger-lsp`) |
| `rustledger: Check for Updates` | Check GitHub Releases for a newer version (`.vsix` installs); for an Open VSX install, hands over to the editor's own update check |

## Auto-Update

How the extension is updated depends on how it was installed:

- **From Open VSX** (or any extension marketplace your editor uses): the editor updates it, like any other extension. The extension's own update check stays quiet, and `rustledger: Check for Updates` points you to the editor's update check instead.
- **From a `.vsix` file**: nothing else updates it, so on startup the extension checks [GitHub Releases](https://github.com/rustledger/rustledger/releases/latest) for a newer version and offers to download and install it. Run `rustledger: Check for Updates` to check on demand, or set `rustledger.checkForUpdates` to `false` to turn the startup check off.

The extension tells the two apart from the install record the editor keeps for it (`extensions.json`). If it cannot read that record, it behaves as for a `.vsix` install and checks GitHub.

## Troubleshooting

Check the Output panel (`View > Output`, select "rustledger" from the dropdown) for LSP logs and error messages.

**"Windows blocked rledger-lsp.exe from starting"**: Windows 11's Smart App Control, or another application control policy (App Control for Business, AppLocker), refuses to run `rledger-lsp.exe` because rustledger's Windows binaries are not code-signed yet. The binary is installed; Windows will not start it. Running it from PowerShell shows `An Application Control policy has blocked this file`, and the CodeIntegrity event log records event 3077. Until the binaries are signed, you can run VS Code with [WSL](https://code.visualstudio.com/docs/remote/wsl) and install the Linux `rledger-lsp` there; whether to change the policy itself is your choice. See [#3355](https://github.com/rustledger/rustledger/issues/3355).

## Multi-File Support

The LSP automatically discovers your root journal file (`main.beancount`, `ledger.beancount`, etc.) and follows `include` directives for cross-file completions and diagnostics. It searches only inside the workspace folder that holds the opened file (with no workspace folder, the nearest `.git`, `.hg` or `.jj` directory below your home directory, else the file's own directory), and never reads ledgers outside it. Set `rustledger.journalFile` if auto-discovery doesn't find yours, or if your root journal is above the workspace folder.
