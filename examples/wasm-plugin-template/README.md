# Beancount WASM Plugin Template

This is a template for creating WASM plugins for rustledger.

The plugin is one function, `fn(PluginInput) -> PluginOutput`
(`process_directives` in `src/lib.rs`), handed to the `wasm_plugin_main!`
macro from `rustledger-plugin-types` (the `guest` feature). Change that
function; the macro does the rest. See
[`docs/guides/custom-plugins.md`](../../docs/guides/custom-plugins.md) for
the full guide, including what the macro expands to.

## Using This Template

Copy the directory, then point `Cargo.toml` at the published crate instead
of the in-repository path, using the release that matches the `rledger` you
will run the plugin under:

```toml
rustledger-plugin-types = { version = "0.26", features = ["guest"] }
```

Rename the package as you like; the `.wasm` file is named after it.

## Building

```bash
# Install the WASM target if you haven't
rustup target add wasm32-unknown-unknown

# Build the plugin
cargo build --target wasm32-unknown-unknown --release
```

The output will be at `target/wasm32-unknown-unknown/release/example_plugin.wasm`.

## Plugin Interface

`wasm_plugin_main!` generates the three exports the host requires:

### `alloc(size: u32) -> *mut u8`

Allocates memory for the host to write input data.

### `process(input_ptr: u32, input_len: u32) -> u64`

Main entry point. Receives MessagePack-encoded `PluginInput`, returns a packed
pointer and length to MessagePack-encoded `PluginOutput`.

Return value format: `(output_ptr << 32) | output_len`

### `__rustledger_abi_version() -> u32`

The `rustledger-plugin-types` ABI version the plugin was built against. The
host checks it when it loads the plugin and refuses a version it does not
speak, with an error asking for a rebuild.

## Data Types

The types come from `rustledger-plugin-types`, the same crate the host
uses, so they always serialize the way the host expects.

## Example Plugins

- **Add tag**: Add a tag to all transactions (this template)
- **Validate payee**: Ensure all transactions have a payee
- **Currency check**: Warn about undeclared currencies
- **Auto-categorize**: Add metadata based on payee patterns

## Testing

`example.beancount` loads the plugin you just built:

```bash
rledger check example.beancount
```

Or load it into any ledger from the command line:

```bash
rledger check --plugin ./target/wasm32-unknown-unknown/release/example_plugin.wasm ledger.beancount
```
