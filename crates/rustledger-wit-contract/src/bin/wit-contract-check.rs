//! `wit-contract-check`: compares the component's WIT contract with a
//! baseline and fails when a breaking change lacks a breaking version bump.
//!
//! ```text
//! wit-contract-check --base <git-rev> [--current <dir>] [--markdown <file>]
//! wit-contract-check --base-dir <dir> [--current <dir>] [--markdown <file>]
//! ```
//!
//! `--current` defaults to `crates/rustledger-ffi-component/wit` under the
//! working directory, which must be the repository root. `--markdown` writes
//! the release-notes section (empty when nothing changed).
//!
//! Exit status: 0 when the version matches the changes, 1 when it does not,
//! 2 on a usage or parse error.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use rustledger_wit_contract::{WIT_DIR, compare, read_dir, read_git_ref};

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("wit-contract-check: error: {e:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<bool> {
    let mut base_rev = None;
    let mut base_dir = None;
    let mut current = PathBuf::from(WIT_DIR);
    let mut markdown = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut value = || args.next().with_context(|| format!("{arg} needs a value"));
        match arg.as_str() {
            "--base" => base_rev = Some(value()?),
            "--base-dir" => base_dir = Some(PathBuf::from(value()?)),
            "--current" => current = PathBuf::from(value()?),
            "--markdown" => markdown = Some(PathBuf::from(value()?)),
            "-h" | "--help" => {
                println!(
                    "usage: wit-contract-check (--base <git-rev> | --base-dir <dir>) \
                     [--current <dir>] [--markdown <file>]"
                );
                return Ok(true);
            }
            other => bail!("unknown argument {other}"),
        }
    }
    let base = match (base_rev, base_dir) {
        (Some(rev), None) => {
            let Some(files) = read_git_ref(Path::new("."), &rev)? else {
                println!("{WIT_DIR} does not exist at {rev}: no baseline, nothing to check");
                if let Some(path) = &markdown {
                    std::fs::write(path, "")?;
                }
                return Ok(true);
            };
            files
        }
        (None, Some(dir)) => read_dir(&dir)?,
        _ => bail!("give exactly one of --base <git-rev> and --base-dir <dir>"),
    };
    let report = compare(&base, &read_dir(&current)?)?;
    print!("{}", report.to_text());
    if let Some(path) = &markdown {
        std::fs::write(path, report.to_markdown())
            .with_context(|| format!("writing {}", path.display()))?;
    }
    Ok(report.version_violation().is_none())
}
