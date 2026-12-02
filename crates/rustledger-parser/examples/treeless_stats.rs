//! Tree-less loader parse (ADR-0012): which items the loader's streamed parse
//! converts without a tree, and why the others take the tree path, over
//! every file under the given paths.
//!
//! ```text
//! cargo run --release -p rustledger-parser --example treeless_stats -- DIR_OR_FILE...
//! ```

fn collect(path: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    if path.is_dir() {
        let Ok(entries) = std::fs::read_dir(path) else {
            return;
        };
        for entry in entries.flatten() {
            collect(&entry.path(), out);
        }
    } else {
        out.push(path.to_path_buf());
    }
}

fn main() {
    let mut files = Vec::new();
    for arg in std::env::args().skip(1) {
        collect(std::path::Path::new(&arg), &mut files);
    }
    files.sort();
    let mut with_direct = 0usize;
    for path in &files {
        let Ok(bytes) = std::fs::read(path) else {
            continue;
        };
        let source = String::from_utf8_lossy(&bytes);
        let (before, _) = rustledger_parser::treeless_parse_stats();
        let _ = rustledger_parser::parse_streamed_with(&source, 2_048, 16_384, true);
        let (after, _) = rustledger_parser::treeless_parse_stats();
        with_direct += usize::from(after > before);
    }
    let stats = rustledger_parser::treeless_fallback_stats();
    let total: usize = stats.iter().map(|(_, n)| n).sum();
    println!(
        "{} files ({with_direct} with an item converted without a tree), {total} top-level items",
        files.len()
    );
    for (reason, n) in stats {
        #[allow(clippy::cast_precision_loss)]
        let pct = if total == 0 {
            0.0
        } else {
            100.0 * n as f64 / total as f64
        };
        println!("{n:>10} {pct:>6.2}%  {reason}");
    }
}
