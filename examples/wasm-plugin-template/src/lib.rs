//! Template WASM Plugin for rustledger
//!
//! This is a minimal template for creating rustledger WASM plugins.
//! The `wasm_plugin_main!` macro generates every export the host needs;
//! the plugin itself is one `fn(PluginInput) -> PluginOutput`.
//!
//! The plugin protocol emits an ordered list of [`PluginOp`] describing
//! the resulting directive list. Each input index must appear in
//! EXACTLY ONE of `Keep` / `Modify` / `Delete`; `Insert` adds fresh
//! directives. Pure passthrough plugins can use
//! [`PluginOutput::passthrough`].
//!
//! # Building
//!
//! ```sh
//! rustup target add wasm32-unknown-unknown
//! cargo build --target wasm32-unknown-unknown --release
//! ```
//!
//! The plugin will be at: `target/wasm32-unknown-unknown/release/example_plugin.wasm`
//!
//! # Using in a Beancount File
//!
//! ```beancount
//! plugin "path/to/example_plugin.wasm"
//!
//! 2024-01-01 open Assets:Bank USD
//! ```

use rustledger_plugin_types::*;

// ============================================================================
// Entry Point
// ============================================================================

// Generates the exports the host calls (`alloc`, `process`, and
// `__rustledger_abi_version`, which the host checks before running the
// plugin) and the MessagePack decoding/encoding around `process_directives`.
wasm_plugin_main! {
    process: process_directives,
}

// ============================================================================
// Plugin Logic - Customize This!
// ============================================================================

/// Main processing function.
///
/// This example adds a "processed" tag to all transactions.
///
/// Transactions are emitted as `Modify` ops (new content, inherits the
/// input's source identity), and all other directives pass through as
/// `Keep` ops.
fn process_directives(input: PluginInput) -> PluginOutput {
    let mut ops = Vec::with_capacity(input.directives.len());

    for (i, wrapper) in input.directives.into_iter().enumerate() {
        match wrapper.data {
            DirectiveData::Transaction(mut txn) => {
                // Example: add a tag to all transactions
                if txn.tags.iter().any(|t| t == "processed") {
                    // Already tagged — no change, keep as-is.
                    ops.push(PluginOp::Keep(i));
                } else {
                    txn.tags.push("processed".to_string());
                    let new_wrapper = DirectiveWrapper {
                        directive_type: wrapper.directive_type,
                        date: wrapper.date,
                        filename: wrapper.filename,
                        lineno: wrapper.lineno,
                        data: DirectiveData::Transaction(txn),
                    };
                    ops.push(PluginOp::Modify(i, new_wrapper));
                }
            }
            _ => {
                ops.push(PluginOp::Keep(i));
            }
        }
    }

    PluginOutput {
        ops,
        errors: vec![],
    }
}
