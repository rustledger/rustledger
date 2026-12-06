# rustledger-lsp

Language Server Protocol (LSP) implementation for Beancount files.

## Features

- **Diagnostics**: Syntax and validation errors, recomputed once edits pause for 200 ms, as `rledger check` reports them. Native plugins run; WASM and Python plugins are skipped, with an `E8006` note on their `plugin` line
- **Completion**: Accounts, currencies, payees, tags, links
- **Hover**: Account balances, metadata, directive info
- **Go to Definition**: Jump to account/commodity declarations
- **Find References**: Find all uses of an account or commodity
- **Document Symbols**: Outline view of accounts and directives
- **Workspace Symbols**: Search across all files
- **Rename**: Rename accounts across files
- **Code Actions**: Quick fixes for common issues
- **Formatting**: Format documents and selections
- **Folding**: Collapse transactions and sections
- **Semantic Highlighting**: Rich syntax coloring
- **Inlay Hints**: Inline balance and cost annotations
- **Code Lens**: Inline account statistics

## Installation

The LSP server is included with rustledger:

```bash
# Via package manager (includes rledger-lsp)
brew install rustledger
yay -S rustledger-bin

# Via Cargo (LSP is a separate crate)
cargo install rustledger-lsp

# Or build from source
cargo build --release -p rustledger-lsp
```

## Usage

```bash
# Start the LSP server (communicates via stdio)
rledger-lsp

# Check version
rledger-lsp --version
```

## Editor Setup

### VS Code and VS Code-based editors

**VSCodium, Cursor, Windsurf, Gitpod, Theia, Eclipse Che:** install `rustledger.rustledger-vscode` from [Open VSX](https://open-vsx.org/extension/rustledger/rustledger-vscode) (search for "rustledger" in the Extensions view, or `codium --install-extension rustledger.rustledger-vscode`). The editor keeps it up to date.

**Microsoft VS Code:** it installs only from Microsoft's Marketplace, where the extension is not published. Download `rustledger-vscode.vsix` from the [latest release](https://github.com/rustledger/rustledger/releases/latest) and install:

```bash
code --install-extension rustledger-vscode.vsix
```

A `.vsix` install checks GitHub Releases for newer versions itself (`rustledger.checkForUpdates`); see the [extension README](https://github.com/rustledger/rustledger/tree/main/packages/vscode#auto-update).

The extension provides syntax highlighting and automatically connects to `rledger-lsp` for completions, diagnostics, hover, and more. If `rledger-lsp` is not installed, it will prompt you to install it.

#### Nix / home-manager

The extension is a flake output, so it can be pinned with the same input as
everything else (issue #1998):

In your flake, add the input and hand it to home-manager:

```nix
# flake.nix
{
  inputs.rustledger.url = "github:rustledger/rustledger";

  outputs = { nixpkgs, home-manager, rustledger, ... }: {
    homeConfigurations."you" = home-manager.lib.homeManagerConfiguration {
      pkgs = nixpkgs.legacyPackages.x86_64-linux;
      extraSpecialArgs = { inherit rustledger; };
      modules = [ ./home.nix ];
    };
  };
}
```

Then, in the home-manager module:

```nix
# home.nix
{ pkgs, rustledger, ... }:
{
  programs.vscode.profiles.default.extensions = [
    rustledger.packages.${pkgs.system}.vscode-extension
  ];

  # The extension looks for `rledger-lsp` on PATH. This flake's `rustledger`
  # package ships it alongside `rledger`, so installing it here gives an
  # extension and a server that are guaranteed to be the same version.
  home.packages = [ rustledger.packages.${pkgs.system}.default ];
}
```

If you would rather not put the server on PATH, set `rustledger.server.path`
to an absolute path instead.

The extension's built-in update check is **disabled by default in the Nix
build**. On a `.vsix` install it offers to download a newer `.vsix` from
GitHub and install it; here that would place a second copy outside Nix and
quietly detach the extension from your configuration. Re-enable `rustledger.checkForUpdates` if
you want that behavior anyway.

### Neovim (nvim-lspconfig)

```lua
-- Add to your Neovim config
local lspconfig = require('lspconfig')
local configs = require('lspconfig.configs')

-- Register rledger-lsp if not already defined
if not configs.rledger then
  configs.rledger = {
    default_config = {
      cmd = { 'rledger-lsp' },
      filetypes = { 'beancount' },
      root_dir = lspconfig.util.root_pattern('.git', '*.beancount'),
      settings = {},
    },
  }
end

lspconfig.rledger.setup {}
```

### Helix

Add to `~/.config/helix/languages.toml`:

```toml
[[language]]
name = "beancount"
language-servers = ["rledger-lsp"]

[language-server.rledger-lsp]
command = "rledger-lsp"
```

### Zed

Add to `~/.config/zed/settings.json`:

```json
{
  "lsp": {
    "rledger-lsp": {
      "binary": {
        "path": "rledger-lsp"
      }
    }
  },
  "languages": {
    "Beancount": {
      "language_servers": ["rledger-lsp"]
    }
  }
}
```

### Emacs (lsp-mode)

```elisp
(use-package lsp-mode
  :hook (beancount-mode . lsp)
  :config
  (lsp-register-client
   (make-lsp-client
    :new-connection (lsp-stdio-connection '("rledger-lsp"))
    :major-modes '(beancount-mode)
    :server-id 'rledger-lsp)))
```

### Emacs (eglot)

```elisp
(add-to-list 'eglot-server-programs
             '(beancount-mode . ("rledger-lsp")))
```

### Sublime Text (LSP)

Install the LSP package, then add to LSP settings:

```json
{
  "clients": {
    "rledger": {
      "enabled": true,
      "command": ["rledger-lsp"],
      "selector": "source.beancount"
    }
  }
}
```

## Root journal

Cross-file features (an account opened in an `include`d file, balances, the
ledger's options) need the ledger's root journal, the file that `include`s the
others. The server finds it in this order:

1. **`journalFile`**, if configured (`rustledger.journalFile` in VS Code, or
   `journalFile` in `initializationOptions`). An absolute path, or one
   relative to the workspace folder. It is loaded wherever it is, and nothing
   is searched.
1. Otherwise, at startup, a conventionally named root (`main.beancount`,
   `ledger.beancount`, `journal.beancount`, `index.beancount`, or their
   `.bean` spellings) directly in the workspace folder. With no workspace
   folder nothing is looked for at startup; the directory the editor was
   launched in plays no part.
1. Otherwise, when a file is opened: the file itself if it `include`s
   anything; then the nearest conventionally named root at or above it; then
   any nearby file that declares an `include`. A candidate is adopted only if
   it actually includes the opened file.

The search in step 3 never looks above:

- the **workspace folder** that contains the file (`workspaceFolders`, or
  `rootUri` for clients that send only that), and never above `$HOME` even if
  the workspace folder is;
- with no workspace folder (or for a file outside all of them), the nearest
  **`.git`, `.hg` or `.jj`** directory strictly below `$HOME`;
- failing both, the **file's own directory**.

This is the same bound `rledger format` uses for a file (it has no
workspace, so the last two rules), so a file formats the same on save as in a
pre-commit hook.

Within that bound the include scan looks at most 8 directories up and reads at
most `rootSearchMaxFiles` files and `rootSearchMaxBytes` bytes (below); the
server logs a warning when a cap is hit.

So opening `~/notes/x.beancount` does not read the ledgers that happen to sit
in `~`. If your root journal is **above** your workspace folder (or above the
file's repository, or its directory, with no workspace folder), it will not be
found automatically. **`journalFile` is the only way to use such a root**:
there is deliberately no setting that widens the search.

### Settings

Sent in `initializationOptions` (VS Code: `rustledger.<name>`). The two
`rootSearch*` caps are also read from `workspace/didChangeConfiguration`, so
changing them needs no restart; either the flat keys or a `rustledger`
section are accepted. camelCase and snake_case are both accepted.

| Setting | Default | Meaning |
|---------|---------|---------|
| `journalFile` | unset | Root journal to load. Absolute, or relative to the workspace folder. Turns the search off. |
| `amountColors` | `true` | Advertise color swatches for amount signs. |
| `rootSearchMaxFiles` | `512` | Most files the include scan opens per search. 1 to 100,000. |
| `rootSearchMaxBytes` | `67108864` (64 MiB) | Most bytes it reads per search, across all files. 1 to 1,073,741,824 (1 GiB). |

A cap outside its range, or not a whole number, is ignored with a warning in
the server log and the previous value stays. The caps change how much the
search reads, never how far up it looks.

## Troubleshooting

**LSP not starting?**

- Ensure `rledger-lsp` is in your PATH: `which rledger-lsp`
- Check logs: most editors have an LSP log panel
- Try running manually: `echo '{"jsonrpc":"2.0","method":"initialize","id":1,"params":{}}' | rledger-lsp`

**No completions?**

- Ensure the file has `.beancount` extension
- Check that your editor's LSP client is configured for the beancount filetype

## Architecture

Based on rust-analyzer patterns:

- Main loop handles LSP messages via stdio
- Notifications processed synchronously
- Requests dispatched to threadpool
- Revision-based cancellation for stale requests
- Virtual file system for unsaved buffers

## License

GPL-3.0-only
