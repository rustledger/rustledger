# rustledger

Drop-in replacement for Beancount CLI tools. Pure Rust, more than 10x faster than Python beancount.

## Commands

| Command | Description |
|---------|-------------|
| `rledger check` | Validate ledger files |
| `rledger query` | Run BQL queries |
| `rledger format` | Auto-format beancount files |
| `rledger split` | Split a file into one file per year or month, plus a root of includes |
| `rledger merge` | Merge a file and everything it includes back into one file |
| `rledger report` | Generate reports (balances, stats) |
| `rledger doctor` | Debug ledger issues |
| `rledger extract` | Import from CSV/OFX |
| `rledger price` | Fetch commodity prices |
| `rledger add` | Add transactions to beancount files |
| `rledger lint` | Non-fatal advisory passes (e.g. detect transfer pairs) |
| `rledger explain` | Explain an error code (e.g. `E2001`), or list all codes |
| `rledger config` | Manage configuration |
| `rledger compat` | Install/uninstall bean-* wrapper scripts |
| `rledger completions` | Generate shell completions |

## Compatibility

For Python beancount compatibility (`bean-check`, `bean-query`, etc.), install wrapper scripts:

```bash
rledger compat install
```

## Install

```bash
cargo install rustledger
```

## Example

```bash
rledger check ledger.beancount
rledger query ledger.beancount "SELECT account, SUM(position) GROUP BY account"
rledger format --in-place ledger.beancount
```

## Cargo Features

- `python-plugin-wasm` (default) - Enable Python plugin support via WASM sandbox

## License

GPL-3.0
