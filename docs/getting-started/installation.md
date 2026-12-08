---
title: Installation
description: Install rustledger on macOS, Linux, or Windows
---

# Installation

## Package Managers

### macOS / Linux (Homebrew)

```bash
brew install rustledger
```

This is the homebrew-core formula, which follows every release. The old
`rustledger/rustledger` tap stopped at 0.8.8 and is deprecated; if you
installed from it, `brew update && brew upgrade rustledger` moves you to
homebrew-core, then `brew untap rustledger/rustledger`.

### Arch Linux

```bash
yay -S rustledger-bin
```

### Fedora / RHEL

```bash
sudo dnf copr enable robcohen/rustledger
sudo dnf install rustledger
```

### Windows (Scoop)

```powershell
scoop bucket add rustledger https://github.com/rustledger/scoop-rustledger
scoop install rustledger
```

The Windows executables are Authenticode-signed through SignPath Foundation
(starting with the first release after
[#3355](https://github.com/rustledger/rustledger/issues/3355)); see the [code signing policy](../reference/code-signing.md).

### Cargo (Rust)

```bash
# Using cargo-binstall (recommended, downloads pre-built binary)
cargo binstall rustledger

# Or build from source
cargo install rustledger
```

### Nix

```bash
# Run without installing
nix run github:rustledger/rustledger

# Or add to your flake
{
  inputs.rustledger.url = "github:rustledger/rustledger";
}
```

### Docker

```bash
docker run --rm -v "$PWD:/data" ghcr.io/rustledger/rustledger check /data/ledger.beancount
```

### Pre-built Binaries

Download from [GitHub Releases](https://github.com/rustledger/rustledger/releases):

| Platform | Download |
|----------|----------|
| Linux x86_64 | `rustledger-v<VERSION>-x86_64-unknown-linux-gnu.tar.gz` |
| Linux ARM64 | `rustledger-v<VERSION>-aarch64-unknown-linux-gnu.tar.gz` |
| macOS x86_64 | `rustledger-v<VERSION>-x86_64-apple-darwin.tar.gz` |
| macOS ARM64 | `rustledger-v<VERSION>-aarch64-apple-darwin.tar.gz` |
| Windows x86_64 | `rustledger-v<VERSION>-x86_64-pc-windows-msvc.zip` |

Replace `<VERSION>` with the release version (e.g., `0.15.0`).

#### Verify a download

Every release carries `SHA256SUMS`, covering all of its assets:

```bash
sha256sum -c SHA256SUMS --ignore-missing
```

Every asset, and every binary inside the archives, also has a signed
[build provenance attestation](https://docs.github.com/en/actions/security-guides/using-artifact-attestations-to-establish-provenance-for-builds):
proof that it was built by this repository's release workflow from the tagged
source. Check one with the [GitHub CLI](https://cli.github.com/):

```bash
gh attestation verify rustledger-v<VERSION>-x86_64-unknown-linux-gnu.tar.gz --repo rustledger/rustledger
gh attestation verify rledger --repo rustledger/rustledger   # an extracted binary works too
```

To verify offline, download the release's `rustledger-v<VERSION>.sigstore.json`
bundle and add `--bundle rustledger-v<VERSION>.sigstore.json`. The release also
carries a CycloneDX SBOM, `rustledger-v<VERSION>.cdx.json`, listing every crate
`rledger` links.

The Windows executables inside the zips are also Authenticode-signed, once
signing is live (Windows shows the publisher in their properties); see the
[code signing policy](../reference/code-signing.md).

### Nightly builds

::: warning Unstable
Nightly builds are unstable snapshots of `main`, built automatically and untested beyond CI. They may contain bugs or unfinished features, and anything new in them may change before a release. Use a release for your real books.
:::

A build of `main` is published most nights to
[rustledger/rustledger-nightly](https://github.com/rustledger/rustledger-nightly/releases),
with the same platforms and assets as a release, named `rustledger-nightly-<target>`:

```bash
curl -LO https://github.com/rustledger/rustledger-nightly/releases/latest/download/rustledger-nightly-x86_64-unknown-linux-gnu.tar.gz
gh attestation verify rustledger-nightly-x86_64-unknown-linux-gnu.tar.gz --repo rustledger/rustledger
```

With Nix, the nightly repository is a flake that always points at the newest build:

```bash
nix run github:rustledger/rustledger-nightly
```

A nightly reports itself as `rledger <version>-nightly.<YYYYMMDD>+<commit>`.
Nightlies are unsupported snapshots of `main`, and only the newest 14 are kept: use a release
for anything that matters.

## Plugin Runtimes

The install routes above do not all give the same `rledger`. Release binaries are built without the WASM and Python plugin runtimes, on purpose (smaller, and no plugin sandbox to trust). They run every [built-in native plugin](../reference/plugins.md#built-in-plugins), but not:

- Python plugins (`plugin "my_plugin.py"`, `plugin "python:..."`),
- WASM plugins (`plugin "my_plugin.wasm"`, `rledger check --plugin`),
- WASM importers (`rledger extract --wasm-importer`, `--wasm-importer-dir`).

Asked for one of these, a release binary stops with an error saying the runtimes are missing and naming `cargo install rustledger`. A `wasm_importer_dir` in `importers.toml` is accepted (the same file may serve a full build), and its `.wasm` importers are not tried: when no importer matches a file, or nothing is extracted, the error names them, a file another importer reads instead gets a warning naming them, and `rledger extract --list-importers` lists them as not loaded.

| Route | Plugin runtimes |
|-------|-----------------|
| GitHub Releases binaries, `cargo binstall`, Homebrew, Scoop, `rustledger-bin` (AUR) | No (release binaries) |
| `cargo install rustledger` | Yes (the default `python-plugin-wasm` feature) |
| Building from source (`cargo build`), `rustledger` (AUR), Fedora COPR, Docker, Nix | Yes (default features) |

To run Python or WASM plugins or WASM importers, install with:

```bash
cargo install rustledger
```

A source build with `--no-default-features` (for a platform the WASM runtime does not build on, such as Termux) leaves them out, as the release binaries do.

## Verify Installation

```bash
rledger --version
```

You should see output like:

```
rledger 0.15.0
```

## Shell Completions

Generate shell completions for your shell:

```bash
# Bash
rledger completions bash > ~/.local/share/bash-completion/completions/rledger

# Zsh
rledger completions zsh > ~/.zfunc/_rledger

# Fish
rledger completions fish > ~/.config/fish/completions/rledger.fish

# PowerShell
rledger completions powershell > $HOME\Documents\PowerShell\Modules\rledger.ps1
```

## Next Steps

- [Quick Start](quick-start.md) - Run your first commands
- [Configuration](configuration.md) - Customize rustledger
