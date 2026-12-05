//! Drift guard: every property test in the workspace takes its configuration
//! from `rustledger_proptest::config!`, so every one of them commits its
//! failures and scales with `PROPTEST_CASES` / `RLEDGER_PROPTEST_MULTIPLIER`.
//! A property configured any other way persists nothing (or persists beside
//! its source) and ignores the nightly deep run.

use std::path::{Path, PathBuf};

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if path.is_dir() {
            // `fuzz/` is cargo-fuzz's own workspace; `target/` is build output.
            if name != "fuzz" && name != "target" {
                rust_files(&path, out);
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

fn is_block_start(line: &str) -> bool {
    let t = line.trim();
    (t.starts_with("proptest!") || t.starts_with("proptest::proptest!")) && t.ends_with('{')
}

#[test]
fn test_every_property_uses_config_macro() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let own = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    rust_files(crates, &mut files);

    let (mut blocks, mut offenders) = (0, Vec::new());
    for file in files.iter().filter(|f| !f.starts_with(own)) {
        let text = std::fs::read_to_string(file).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            let at = format!("{}:{}", file.display(), i + 1);
            if is_block_start(line) {
                blocks += 1;
                // The block's inner attributes: everything before its first test.
                let header: String = lines[i + 1..]
                    .iter()
                    .take_while(|l| {
                        let t = l.trim();
                        !t.starts_with("#[test]") && !t.starts_with("fn ")
                    })
                    .copied()
                    .collect();
                if !header.contains("rustledger_proptest::config!(") {
                    offenders.push(format!(
                        "{at}: proptest! block without rustledger_proptest::config!"
                    ));
                }
            }
            if line.contains("TestRunner::new(")
                && (line.contains("Config::") || line.contains("Config {"))
            {
                offenders.push(format!("{at}: TestRunner built from a literal config"));
            }
            if line.contains("TestRunner::default()") {
                offenders.push(format!("{at}: TestRunner::default() persists nothing"));
            }
            // A config built from these (for `run_property`, or as a struct
            // update base) bypasses the macro just as a bare block does.
            for literal in ["ProptestConfig::with_cases(", "ProptestConfig::default()"] {
                if line.contains(literal) && !line.trim_start().starts_with("//") {
                    offenders.push(format!(
                        "{at}: `{literal}` instead of rustledger_proptest::config!"
                    ));
                }
            }
        }
    }
    // Not vacuous: the workspace has dozens of `proptest!` blocks.
    assert!(
        blocks >= 60,
        "found only {blocks} proptest! blocks: is the walk broken?"
    );
    assert!(offenders.is_empty(), "{}", offenders.join("\n"));
}
