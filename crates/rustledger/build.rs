//! Windows version information for `rledger.exe` and `ag-rledger.exe` (#3355).
//!
//! On a Windows target, compiles a `VERSIONINFO` resource per binary and links
//! it into that binary only (`cargo:rustc-link-arg-bin`), so each carries its
//! own `FileDescription`, `InternalName` and `OriginalFilename`. The `SignPath`
//! Foundation signs only files with a product name and version, and
//! `.github/signpath/artifact-configuration.xml` requires
//! `ProductName = rustledger`. Every other target returns at once.
//!
//! `crates/rustledger-lsp/build.rs` does the same for `rledger-lsp.exe`; keep
//! the two in step. `release-build.yml` and `ci.yml` (`lsp-platform`) assert
//! the result on the built `.exe` files: `ProductName` and a `ProductVersion`
//! equal to what the binary reports.
//!
//! The resource compiler runs on the build host: `winresource` is a
//! build-dependency only on Windows hosts (rc.exe from the Windows SDK for
//! MSVC, windres for GNU), so Linux and macOS builds compile nothing extra.
//! Cross-compiling to Windows from another host builds without the resource,
//! with a warning. A failure to compile the resource is a warning locally and
//! an error under `CI`, so a release cannot lose it quietly.

use std::env;

/// The binaries of this crate, with the `FileDescription` each carries.
const BINARIES: &[(&str, &str)] = &[
    ("rledger", "rustledger command-line tool"),
    ("ag-rledger", "rustledger agent-native CLI"),
];

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=RLEDGER_BUILD_VERSION");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows") {
        return;
    }
    let version = build_version();
    for &(bin, description) in BINARIES {
        if let Err(e) = embed(bin, description, &version) {
            let msg = format!("no Windows version information for {bin}.exe: {e}");
            assert!(env::var_os("CI").is_none(), "{msg}");
            println!("cargo:warning={msg}");
        }
    }
}

/// The version the binaries report: `RLEDGER_BUILD_VERSION` when set and
/// non-empty (the nightlies), else the crate version. The rule of
/// `rustledger::VERSION`, which a build script cannot call.
fn build_version() -> String {
    match env::var("RLEDGER_BUILD_VERSION") {
        Ok(v) if !v.is_empty() => v,
        _ => env::var("CARGO_PKG_VERSION").expect("cargo sets CARGO_PKG_VERSION"),
    }
}

/// Compile `bin`'s resource and link it into that binary.
///
/// The string `FileVersion` and `ProductVersion` are the full reported
/// version (a nightly's `-nightly.<date>+<sha>` included). The numeric
/// `FILEVERSION`/`PRODUCTVERSION` fields hold four integers, so they keep
/// winresource's default: the crate's `major.minor.patch.0`.
#[cfg(windows)]
fn embed(bin: &str, description: &str, version: &str) -> std::io::Result<()> {
    let exe = format!("{bin}.exe");
    let mut res = winresource::WindowsResource::new();
    res.set_language(0x0409) // en-US
        .set("ProductName", "rustledger")
        .set("CompanyName", "rustledger")
        .set("FileDescription", description)
        .set("ProductVersion", version)
        .set("FileVersion", version)
        .set("InternalName", bin)
        .set("OriginalFilename", &exe)
        .set("LegalCopyright", env!("CARGO_PKG_LICENSE"));
    res.compile_for(bin)
}

#[cfg(not(windows))]
fn embed(_bin: &str, _description: &str, _version: &str) -> std::io::Result<()> {
    Err(std::io::Error::other(
        "the resource compiler is only wired up for Windows build hosts",
    ))
}
