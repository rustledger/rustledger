//! Beancount WASM Plugin Runtime.
//!
//! This crate provides a plugin system for extending Beancount's functionality.
//! Plugins can be written in any language that compiles to WebAssembly, or as
//! native Rust code for maximum performance.
//!
//! # Architecture
//!
//! The plugin system uses wasmtime as the WASM runtime with `MessagePack`
//! serialization for passing data across the WASM boundary.
//!
//! # Plugin Types
//!
//! - **WASM Plugins**: Sandboxed plugins loaded from `.wasm` files
//! - **Native Plugins**: Built-in plugins implemented in Rust
//! - **Python Plugins** (`python-plugins` feature): beancount plugins written in
//!   Python, run in a sandboxed `CPython` compiled to WASI
//!
//! # Built-in Plugins (33)
//!
//! See the [plugin reference](https://rustledger.github.io/docs/reference/plugins) for the full list.
//!
//! # Example
//!
//! ```ignore
//! use rustledger_plugin::{PluginManager, PluginInput, PluginOptions};
//!
//! let mut manager = PluginManager::new();
//! manager.load(Path::new("my_plugin.wasm"))?;
//!
//! let input = PluginInput {
//!     directives: vec![],
//!     options: PluginOptions::default(),
//!     config: None,
//! };
//!
//! let output = manager.execute_all(input)?;
//! ```

// Note: unsafe is needed for wasmtime Module::deserialize (caching compiled modules)
#![deny(unsafe_code)]
#![warn(missing_docs)]

pub mod convert;
pub mod dispatch;
pub mod native;
pub mod notice;
#[cfg(feature = "python-plugins")]
pub mod python;
#[cfg(feature = "wasm-runtime")]
pub mod runtime;
#[cfg(feature = "wasm-runtime")]
pub mod sandbox;
pub mod test_helpers;
pub mod types;
pub mod untrusted;
pub mod wasm_dir_scan;

pub use convert::{
    ConversionError, directive_to_wrapper, directive_to_wrapper_with_location,
    directives_to_wrappers, wrapper_to_directive, wrapper_to_directive_with,
    wrappers_to_directives,
};
pub use dispatch::{
    ExternalPluginKind, ModuleHints, PluginLimits, PluginPass, PluginResolveError, PluginRunError,
    ResolvedPlugin, classify_external_plugin, find_native_plugin, plugin_parts, resolve_plugin,
};
pub use native::{
    AUTO_ACCOUNTS_NAME, BEANCOUNT_MODULES, DOCUMENT_DISCOVERY_NAME, NativePlugin,
    NativePluginRegistry, RegularPlugin, SynthPlugin, THIRD_PARTY_MODULES,
    document_discovery_config, document_discovery_config_with_main_file, native_plugin_name,
    unshipped_beancount_module,
};
#[cfg(feature = "wasm-runtime")]
pub use runtime::{
    Plugin, PluginManager, RuntimeConfig, WasmPluginDirScanReport, WatchingPluginManager,
    validate_plugin_module,
};
pub use types::{
    DirectiveWrapper, PluginAccountTypes, PluginError, PluginErrorSeverity, PluginInput, PluginOp,
    PluginOptions, PluginOutput, validate_op_coverage,
};
pub use untrusted::{
    EscapedSource, escape_untrusted_line, escape_untrusted_source, escape_untrusted_text,
};
