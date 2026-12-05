//! `rledger-lsp --version` reports the crate version, or the nightly
//! build's `RLEDGER_BUILD_VERSION` override when one was set at build time
//! (see `rustledger_lsp::VERSION`).

use std::process::Command;

/// This test binary is compiled with the same environment as `rledger-lsp`.
const fn expected_version() -> &'static str {
    match option_env!("RLEDGER_BUILD_VERSION") {
        Some(v) if !v.is_empty() => v,
        _ => env!("CARGO_PKG_VERSION"),
    }
}

#[test]
fn test_lsp_version_flag_prints_build_version() {
    let output = Command::new(env!("CARGO_BIN_EXE_rledger-lsp"))
        .arg("--version")
        .output()
        .expect("run rledger-lsp --version");
    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(
        stdout.trim_end(),
        format!("rledger-lsp {}", expected_version())
    );
    assert_eq!(rustledger_lsp::VERSION, expected_version());
    if option_env!("RLEDGER_BUILD_VERSION").is_none_or(str::is_empty) {
        assert_eq!(rustledger_lsp::VERSION, env!("CARGO_PKG_VERSION"));
    }
}
