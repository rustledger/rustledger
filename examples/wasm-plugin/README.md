# Example WASM Plugin for Rustledger

This is an example WASM plugin that demonstrates the plugin interface.

## What This Plugin Does

1. Adds a "processed" tag to all transactions
1. Warns about large transactions (configurable threshold)
1. Warns about expense transactions without category tags

## Building

```bash
# Install WASM target
rustup target add wasm32-unknown-unknown

# Build the plugin
cd examples/wasm-plugin
cargo build --target wasm32-unknown-unknown --release

# The plugin will be at:
# target/wasm32-unknown-unknown/release/example_plugin.wasm
```

## Using the Plugin

`example.beancount` loads the plugin you just built:

```bash
rledger check example.beancount
```

In your own Beancount file:

```beancount
plugin "path/to/example_plugin.wasm" "threshold=5000"

2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-01-15 * "Coffee Shop" "Morning coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD
```

## Plugin Interface

The plugin is one function, `fn(PluginInput) -> PluginOutput`, handed to
the `wasm_plugin_main!` macro from `rustledger-plugin-types` (the `guest`
feature). The macro generates the three exports the host requires:

- `alloc(size: u32) -> *mut u8` - Allocate memory for the input
- `process(input_ptr: u32, input_len: u32) -> u64` - Decode the
  MessagePack `PluginInput`, call the function, return the packed
  pointer/length of the MessagePack `PluginOutput`
- `__rustledger_abi_version() -> u32` - The plugin-types ABI version the
  plugin was built against; the host refuses a plugin whose version it does
  not speak, so rebuild against the `rustledger-plugin-types` release that
  matches your `rledger`

## Data Types

The types (`PluginInput`, `PluginOutput`, `PluginOp`, `DirectiveWrapper`,
...) come from `rustledger-plugin-types`, the same crate the host uses.

## Testing

```bash
cargo test
```
