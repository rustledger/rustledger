use crate::cmd::ledger_stats::LedgerStats;
use anyhow::{Context, Result};
use rustledger_loader::{LoadOptions, Loader};
use std::io::Write;
use std::path::PathBuf;

pub(super) fn cmd_stats<W: Write>(file: &PathBuf, writer: &mut W) -> Result<()> {
    let mut loader = Loader::new();
    let load_result = loader
        .load(file)
        .with_context(|| format!("failed to load {}", file.display()))?;
    let parse_errors = load_result.errors.len();

    // The statistics are those of the processed ledger (plugins run, booked),
    // the stream `report stats` counts, so the two commands agree (#3443).
    // Unlike `report`, a file that did not parse is still counted: the parse
    // errors are one of the figures reported.
    let options = LoadOptions {
        validate: false,
        plugin_max_time_secs: crate::plugin_budget::max_time_secs(),
        plugin_max_memory_mb: crate::plugin_budget::max_memory_mb(),
        ..Default::default()
    };
    let ledger = rustledger_loader::process(load_result, &options)
        .with_context(|| format!("failed to load {}", file.display()))?;
    let stats = LedgerStats::compute(ledger.directives.iter().map(|s| &s.value));

    writeln!(writer, "Ledger Statistics for {}", file.display())?;
    writeln!(writer, "{}", "=".repeat(60))?;
    writeln!(writer)?;

    if let (Some(first), Some(last)) = (stats.first_date, stats.last_date) {
        writeln!(writer, "Date range: {first} to {last}")?;
        writeln!(writer)?;
    }

    writeln!(writer, "{:<24}{:>8}", "Directives:", stats.total_directives)?;
    let counts = [
        ("Transactions:", stats.transactions),
        ("Postings:", stats.postings),
        ("Accounts:", stats.accounts),
        ("Commodities declared:", stats.commodities_declared),
        ("Currencies used:", stats.currencies_used),
        ("Balances:", stats.balance_assertions),
        ("Prices:", stats.prices),
    ];
    for (label, count) in counts {
        writeln!(writer, "  {label:<21} {count:>8}")?;
    }
    writeln!(writer)?;
    writeln!(writer, "{:<24}{:>8}", "Parse errors:", parse_errors)?;

    Ok(())
}
