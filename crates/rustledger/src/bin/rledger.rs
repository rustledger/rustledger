//! rledger - Unified CLI for rustledger.
//!
//! A pure Rust implementation of Beancount that is more than 10x faster.
//!
//! # Usage
//!
//! ```bash
//! rledger check ledger.beancount
//! rledger query ledger.beancount "SELECT account, sum(position)"
//! rledger format ledger.beancount
//! rledger report balances ledger.beancount
//! rledger doctor lex ledger.beancount
//! rledger config show  # Show configuration
//! rledger completions bash  # Generate shell completions
//! ```
//!
//! # Configuration
//!
//! If no file is specified, rledger will use the default file from config:
//! ```bash
//! rledger check  # Uses file from the user config
//! ```
//!
//! # Aliases
//!
//! Define aliases in your config file:
//! ```toml
//! [aliases]
//! bal = "report balances"
//! expenses = "query 'SELECT account, sum(position) WHERE account ~ \"Expenses\"'"
//! ```
//!
//! Then use them:
//! ```bash
//! rledger bal  # Expands to: rledger report balances
//! ```

// `mimalloc` as the process-wide allocator. rledger's load → process pipeline
// makes thousands of small, short-lived allocations (green-tree build + AST
// conversion + booking); mimalloc's thread-local heaps + low per-alloc overhead
// cut ~7% of the load's instruction count vs glibc malloc (cachegrind, 10k-txn
// workload) and more in wall-clock. Binary-only — never set on the library (an
// embedder picks its own allocator) — and not on wasm (mimalloc is a C lib).
#[cfg(all(feature = "mimalloc", not(target_arch = "wasm32")))]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Size rayon's global pool to what a load uses
/// ([`rustledger_loader::load_threads`], 4 by default), unless
/// `RAYON_NUM_THREADS` says otherwise, instead of rayon's one thread per core.
///
/// The parse and the booking pass never run more than that many tasks at
/// once, but rayon starts every worker of its pool, each takes its own
/// allocator heap, and each time work is handed out the idle ones wake and
/// spin (`sched_yield`) before they sleep again. On a 16-core machine that
/// was over a third of the system time of `rledger check --no-cache` on
/// 10,000 transactions (23.7 ms of 49.6 ms CPU time, for 20.3 ms wall
/// time; 14.9, 38.0 and 18.7 ms on four threads), and the extra threads
/// bought no wall time at any size up to a million transactions, nor for
/// `rledger query`.
///
/// `build_global` starts the threads now, where rayon would start them on
/// first use: a command that never uses the pool (a small ledger,
/// `--version`) pays about 0.35 ms for them (16-core machine, median).
fn size_thread_pool() {
    if std::env::var_os("RAYON_NUM_THREADS").is_some() {
        return;
    }
    let cores = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
    let threads = rustledger_loader::load_threads().clamp(1, cores);
    // `Err` only if the pool were already started, and nothing before
    // `main` starts it; the pool then keeps rayon's own size.
    let _ = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build_global();
}

use clap::{CommandFactory, Parser, Subcommand};
use clap_complete::Shell;
use rustledger::config::Config;
use std::io;
use std::path::PathBuf;
use std::process::ExitCode;

/// rledger - A pure Rust implementation of Beancount
#[derive(Parser)]
#[command(name = "rledger")]
#[command(
    author,
    version = rustledger::VERSION,
    about = "Pure Rust implementation of Beancount, more than 10x faster"
)]
#[command(propagate_version = true)]
struct Cli {
    /// Use a specific profile from config
    #[arg(long, short = 'P', global = true)]
    profile: Option<String>,

    /// The global plugin-budget flags, shared with `ag-rledger` so the two
    /// cannot drift (#2522, #2552).
    #[command(flatten)]
    plugin_budget: rustledger::plugin_budget::PluginBudgetArgs,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Validate beancount files
    #[command(alias = "c")]
    Check {
        #[command(flatten)]
        args: rustledger::cmd::check::Args,
    },

    /// Query beancount files with BQL
    #[command(alias = "q")]
    Query {
        #[command(flatten)]
        args: rustledger::cmd::query::Args,
    },

    /// Format beancount files
    #[command(alias = "fmt")]
    Format {
        #[command(flatten)]
        args: rustledger::cmd::format::Args,
    },

    /// Split a file into one file per year or month, plus a root of includes
    Split {
        #[command(flatten)]
        args: rustledger::cmd::restructure::split::Args,
    },

    /// Merge a file and everything it includes back into one file
    Merge {
        #[command(flatten)]
        args: rustledger::cmd::restructure::merge::Args,
    },

    /// Generate financial reports
    #[command(alias = "r")]
    Report {
        #[command(flatten)]
        args: rustledger::cmd::report_cmd::Args,
    },

    /// Debugging and diagnostic tools
    #[command(alias = "d")]
    Doctor {
        #[command(flatten)]
        args: rustledger::cmd::doctor::Args,
    },

    /// Extract transactions from bank files
    #[command(alias = "x")]
    Extract {
        #[command(flatten)]
        args: Box<rustledger::cmd::extract_cmd::Args>,
    },

    /// Fetch commodity prices
    #[command(alias = "p")]
    Price {
        #[command(flatten)]
        args: rustledger::cmd::price_cmd::Args,
    },

    /// Manage configuration
    #[command(alias = "cfg")]
    Config {
        #[command(flatten)]
        args: rustledger::cmd::config_cmd::Args,
    },

    /// Add transactions to beancount files
    #[command(alias = "a")]
    Add {
        #[command(flatten)]
        args: rustledger::cmd::add_cmd::Args,
    },

    /// Install or uninstall bean-* compatibility wrapper scripts
    Compat {
        #[command(subcommand)]
        action: CompatAction,
    },

    /// Explain a validation error code (e.g. E2001), or list all codes
    Explain {
        #[command(flatten)]
        args: rustledger::cmd::explain::Args,
    },

    /// Non-fatal advisory passes — e.g., detect inter-account transfer pairs
    Lint {
        #[command(flatten)]
        args: rustledger::cmd::lint::Args,
    },

    /// EXPERIMENTAL: verify ledger periods against bank statements (read-only)
    ///
    /// A statement is a `document` with `rledger-statement-start:` (or a `custom "rledger-statement"`); its lines come
    /// from its file, a draft statement-record JSON file. Reports, per
    /// statement, matched, missing, extra and ambiguous entries, the balance
    /// check, and whether the statement would settle; per account, settled,
    /// provisional and unaccounted entries and breaks in the statement chain.
    /// Never writes. Exits 0 when everything verifies, 1 when anything does
    /// not, 2 when it cannot run.
    ///
    /// This command is a prototype (#3399): its flags, its output and the
    /// statement-record format may change in any release.
    Verify {
        #[command(flatten)]
        args: rustledger::cmd::verify::Args,
    },

    /// EXPERIMENTAL: link the entries a bank statement settles
    ///
    /// Runs verify's check, and for each statement in scope that would
    /// settle (every line matched, the closing balance holds) adds the
    /// statement's link to the header line of each entry it settles, keeping
    /// every other byte of every file. Without --write it prints the change
    /// as a unified diff and writes nothing. A statement that would not
    /// settle is reported as verify reports it and nothing of it is linked.
    /// Never writes a statement's document or closing balance; reports what
    /// to add. Exits 0 when everything in scope verifies, 1 when anything
    /// does not, 2 when it cannot run.
    ///
    /// This command is a prototype (#3399): its flags and its output may
    /// change in any release.
    Settle {
        #[command(flatten)]
        args: rustledger::cmd::settle::Args,
    },

    /// Generate shell completions
    Completions {
        /// Shell to generate completions for
        #[arg(value_enum)]
        shell: Shell,
    },
}

#[derive(Subcommand)]
enum CompatAction {
    /// Install bean-* wrapper scripts (bean-check, bean-query, etc.)
    Install {
        /// Directory to install wrappers into (default: same as rledger binary)
        #[arg(long)]
        prefix: Option<PathBuf>,
    },
    /// Remove bean-* wrapper scripts
    Uninstall {
        /// Directory to remove wrappers from (default: same as rledger binary)
        #[arg(long)]
        prefix: Option<PathBuf>,
    },
}

/// Get the effective file path from CLI arg or config.
fn get_file(file: Option<&PathBuf>, config: &Config, profile: Option<&str>) -> Option<PathBuf> {
    file.cloned()
        .or_else(|| config.effective_file_path(profile))
}

/// Helper to resolve file and return error if not found.
fn require_file(
    file: Option<&PathBuf>,
    config: &Config,
    profile: Option<&str>,
) -> Result<PathBuf, ExitCode> {
    get_file(file, config, profile).ok_or_else(|| {
        eprintln!("error: FILE is required (or set default.file in config)");
        eprintln!("  hint: run 'rledger config init' to create a config file");
        ExitCode::from(2)
    })
}

/// Expand aliases in command line arguments.
///
/// If the first non-flag argument matches an alias, expand it.
/// Returns the expanded arguments.
/// Global flags written before the command that take their value as a
/// separate argument (`-P work`). Alias expansion must skip that value, or
/// it reads it as the command.
///
/// Read from clap's own definition of `Cli`, not kept as a list: the list
/// this replaced was missing `--plugin-max-memory-mb`, so
/// `rledger --plugin-max-memory-mb 512 <alias>` took `512` for the command
/// and never expanded the alias.
fn global_value_flags() -> Vec<String> {
    let cli = Cli::command();
    cli.get_arguments()
        .filter(|arg| arg.is_global_set() && arg.get_action().takes_values())
        .flat_map(|arg| {
            let long = arg.get_long().map(|l| format!("--{l}"));
            let short = arg.get_short().map(|s| format!("-{s}"));
            long.into_iter().chain(short)
        })
        .collect()
}

fn expand_aliases(args: Vec<String>, config: &Config) -> Vec<String> {
    let value_flags = global_value_flags();
    // Find the first non-flag argument (the potential command/alias)
    let mut cmd_index = None;
    for (i, arg) in args.iter().enumerate().skip(1) {
        // Skip the value after a value-taking global flag
        if i > 1
            && args
                .get(i - 1)
                .is_some_and(|prev| value_flags.iter().any(|f| f == prev))
        {
            continue;
        }
        // Skip flags
        if arg.starts_with('-') {
            continue;
        }
        cmd_index = Some(i);
        break;
    }

    let Some(idx) = cmd_index else {
        return args;
    };

    let potential_alias = &args[idx];

    // Check if it's an alias
    if let Some(expansion) = config.resolve_alias(potential_alias) {
        // Parse the expansion (handling quoted strings)
        let expanded_parts = parse_alias_expansion(expansion);

        // Build new args: program name + flags before alias + expanded + rest
        let mut new_args = Vec::with_capacity(args.len() + expanded_parts.len());
        new_args.extend(args[..idx].iter().cloned());
        new_args.extend(expanded_parts);
        new_args.extend(args[idx + 1..].iter().cloned());

        new_args
    } else {
        args
    }
}

/// Parse an alias expansion string, respecting quotes.
fn parse_alias_expansion(expansion: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut current = String::new();
    let mut in_single_quote = false;
    let mut in_double_quote = false;

    for c in expansion.chars() {
        match c {
            '\'' if !in_double_quote => {
                in_single_quote = !in_single_quote;
            }
            '"' if !in_single_quote => {
                in_double_quote = !in_double_quote;
            }
            ' ' | '\t' if !in_single_quote && !in_double_quote => {
                if !current.is_empty() {
                    parts.push(std::mem::take(&mut current));
                }
            }
            _ => {
                current.push(c);
            }
        }
    }

    if !current.is_empty() {
        parts.push(current);
    }

    parts
}

/// An error's whole chain, for the terminal. A chain can quote a WASM
/// module's own text (a trap's backtrace names its functions; a decode
/// error quotes what it returned), and not every layer escapes it, so the
/// whole chain is escaped here (see `rustledger_plugin::untrusted`;
/// escaping twice changes nothing).
fn render_error(e: &anyhow::Error) -> String {
    rustledger_plugin::escape_untrusted_text(&format!("{e:#}")).into_owned()
}

/// The exit for a command that failed with `e`: print it and exit `code`.
///
/// The one place every command's error goes through, so they all treat a
/// broken pipe alike: a downstream reader closing the pipe early
/// (`rledger explain | head`) is not an error, so it exits 0 silently, as
/// git does. Checking it per command left `explain` and `doctor` printing
/// `error: Broken pipe (os error 32)` while `check` and `query` did not.
fn exit_with_error(e: &anyhow::Error, code: u8) -> ExitCode {
    if rustledger::pager::is_broken_pipe(e) {
        return ExitCode::SUCCESS;
    }
    eprintln!("error: {}", render_error(e));
    // A missing input file exits 2 whichever command was given it (#3240).
    if rustledger::cmd::InputNotFound::is_in(e) {
        return ExitCode::from(rustledger::cmd::InputNotFound::EXIT_CODE);
    }
    ExitCode::from(code)
}

fn main() -> ExitCode {
    // Which fast paths run, and whether verify mode checks them
    // (`RLEDGER_FAST_*`, `RLEDGER_VERIFY`): read once, before any work.
    rustledger_loader::install_fast_paths_from_env();
    size_thread_pool();

    // Load config early (before parsing) for alias expansion.
    //
    // A config file that exists but fails to parse must NOT be silently
    // discarded: that swallowed a malformed `[price.mapping.X]` and left
    // `rledger price hy` reporting "no price source configured" instead
    // of the real TOML parse error (issue #1306). But it must also NOT
    // block commands that don't read it — `--help`/`--version` and the
    // `config` subcommands a user runs to *fix* the broken file (else a
    // bootstrap deadlock: the command that repairs the config is blocked
    // by the config it would repair).
    //
    // So: keep the load result, expand aliases with whatever loaded
    // (defaults if it failed — a broken config just yields no aliases),
    // let clap handle `--help`/`--version`, then surface the error only
    // for a command that actually consumes config.
    let config_result = Config::load();
    let config = config_result
        .as_ref()
        .map(|loaded| loaded.config.clone())
        .unwrap_or_default();

    // Expand aliases in command line arguments
    let args: Vec<String> = std::env::args().collect();
    let expanded_args = expand_aliases(args, &config);

    // Parse the (possibly expanded) arguments. clap intercepts
    // `--help`/`--version` here via `e.exit()`, so those never reach the
    // config-error gate below.
    let cli = match Cli::try_parse_from(&expanded_args) {
        Ok(cli) => cli,
        Err(e) => {
            e.exit();
        }
    };

    // A config that failed to load is fatal for commands that consume
    // it, but the `config` subcommands operate on the file directly
    // (`init` creates one, `edit` opens it, `show` surfaces this very
    // error), so they must still run when the existing config is broken.
    if let Err(e) = &config_result
        && !matches!(cli.command, Commands::Config { .. })
    {
        eprintln!("error: {}", render_error(e));
        return ExitCode::from(2);
    }

    // The WASM plugin and importer time budget and memory cap: each flag,
    // else the config file. Set once, before any command runs a plugin.
    cli.plugin_budget.apply(&config.plugins);

    // Get effective profile: CLI flag takes precedence, then env var
    let profile = cli
        .profile
        .or_else(|| std::env::var("RLEDGER_PROFILE").ok());
    let profile_ref = profile.as_deref();

    match cli.command {
        Commands::Check { mut args } => {
            // If no file specified, try to get from config
            if args.file.is_none() && args.generate_completions.is_none() {
                args.file = config.effective_file_path(profile_ref);
            }
            match rustledger::cmd::check::run(&args) {
                Ok(code) => code,
                Err(e) => exit_with_error(&e, 2),
            }
        }
        Commands::Query { mut args } => {
            // If no file specified, take it from config; with neither, it is
            // a usage error, exit 2, as for `report` (#3240).
            if args.file.is_none() && args.generate_completions.is_none() {
                match require_file(None, &config, profile_ref) {
                    Ok(file) => args.file = Some(file),
                    Err(code) => return code,
                }
            }
            // Apply command-specific format default from config
            if args.format.is_none()
                && let Some(fmt) = config.commands.query.output.format.as_ref()
            {
                args.format = rustledger::cmd::query::OutputFormat::from_str_config(fmt);
            }
            match rustledger::cmd::query::run(&args) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => exit_with_error(&e, 1),
            }
        }
        Commands::Format { mut args } => {
            // If no files specified, try to get from config
            if args.files.is_empty()
                && args.generate_completions.is_none()
                && let Some(file) = config.effective_file_path(profile_ref)
            {
                args.files.push(file);
            }
            match rustledger::cmd::format::run(&args) {
                Ok(code) => code,
                Err(e) => exit_with_error(&e, 2),
            }
        }
        Commands::Split { mut args } => {
            if args.file.is_none() {
                args.file = config.effective_file_path(profile_ref);
            }
            match rustledger::cmd::restructure::split::run(&args) {
                Ok(code) => code,
                Err(e) => exit_with_error(&e, 2),
            }
        }
        Commands::Merge { mut args } => {
            if args.file.is_none() {
                args.file = config.effective_file_path(profile_ref);
            }
            match rustledger::cmd::restructure::merge::run(&args) {
                Ok(code) => code,
                Err(e) => exit_with_error(&e, 2),
            }
        }
        Commands::Report { mut args } => {
            // Report requires file and report subcommand
            let file = match require_file(args.file.as_ref(), &config, profile_ref) {
                Ok(f) => f,
                Err(code) => return code,
            };
            let Some(ref report) = args.report else {
                eprintln!("error: a report subcommand is required");
                return ExitCode::from(2);
            };
            // Apply command-specific format default from config
            if args.format.is_none()
                && let Some(fmt) = config.commands.report.output.format.as_ref()
            {
                args.format = rustledger::cmd::report_cmd::OutputFormat::from_str_config(fmt);
            }
            let format = args.format.unwrap_or_default();
            match rustledger::cmd::report_cmd::run(
                &file,
                report,
                args.verbose,
                &format,
                args.no_pager,
                args.no_cache,
            ) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => exit_with_error(&e, 1),
            }
        }
        Commands::Doctor { args } => {
            let Some(command) = args.command else {
                eprintln!("error: a doctor subcommand is required");
                return ExitCode::from(2);
            };
            match rustledger::cmd::doctor::run(command) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => exit_with_error(&e, 1),
            }
        }
        Commands::Extract { args } => {
            // --list-importers doesn't require a file
            if args.list_importers {
                match rustledger::cmd::extract_cmd::list_importers(&args) {
                    Ok(()) => return ExitCode::SUCCESS,
                    Err(e) => return exit_with_error(&e, 1),
                }
            }
            let file = match require_file(args.file.as_ref(), &config, profile_ref) {
                Ok(f) => f,
                Err(code) => return code,
            };
            match rustledger::cmd::extract_cmd::run(&args, &file) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => exit_with_error(&e, 1),
            }
        }
        Commands::Price { mut args } => {
            args.price_args.fail_on_fetch_error |=
                config.effective_price_fail_on_fetch_error(profile_ref);
            match rustledger::cmd::price_cmd::run(&args.price_args, &config.price) {
                Ok(code) => ExitCode::from(code),
                Err(e) => exit_with_error(&e, rustledger::cmd::price_cmd::ERROR_EXIT_CODE),
            }
        }
        Commands::Config { args } => match rustledger::cmd::config_cmd::run(&args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => exit_with_error(&e, 1),
        },
        Commands::Add { args } => {
            let file = match require_file(args.file.as_ref(), &config, profile_ref) {
                Ok(f) => f,
                Err(code) => return code,
            };
            match rustledger::cmd::add_cmd::run(&args, &file) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => exit_with_error(&e, 1),
            }
        }
        Commands::Explain { args } => match rustledger::cmd::explain::run(&args) {
            Ok(code) => code,
            Err(e) => exit_with_error(&e, 1),
        },
        Commands::Lint { args } => match rustledger::cmd::lint::run(&args) {
            Ok(code) => code,
            Err(e) => exit_with_error(&e, rustledger::cmd::lint::ERROR_EXIT_CODE),
        },
        Commands::Verify { mut args } => {
            if args.file.is_none() {
                match require_file(None, &config, profile_ref) {
                    Ok(file) => args.file = Some(file),
                    Err(code) => return code,
                }
            }
            match rustledger::cmd::verify::run(&args) {
                Ok(code) => code,
                Err(e) => exit_with_error(&e, 2),
            }
        }
        Commands::Settle { mut args } => {
            if args.file.is_none() {
                match require_file(None, &config, profile_ref) {
                    Ok(file) => args.file = Some(file),
                    Err(code) => return code,
                }
            }
            match rustledger::cmd::settle::run(&args) {
                Ok(code) => code,
                Err(e) => exit_with_error(&e, 2),
            }
        }
        Commands::Compat { action } => match action {
            CompatAction::Install { prefix } => {
                match rustledger::cmd::compat::install(prefix.as_deref()) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(e) => exit_with_error(&e, 1),
                }
            }
            CompatAction::Uninstall { prefix } => {
                match rustledger::cmd::compat::uninstall(prefix.as_deref()) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(e) => exit_with_error(&e, 1),
                }
            }
        },
        Commands::Completions { shell } => {
            // Generate into a buffer first: `clap_complete::generate` writes
            // straight to the sink and panics on a write error, so writing to a
            // pipe that a reader closed early (e.g. `| head`) would abort. We
            // write the buffer ourselves and treat a broken pipe as success.
            use std::io::Write as _;
            let mut buf = Vec::new();
            clap_complete::generate(shell, &mut Cli::command(), "rledger", &mut buf);
            match io::stdout().write_all(&buf) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) if e.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("error: {e}");
                    ExitCode::from(1)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_alias_expansion_simple() {
        let parts = parse_alias_expansion("report balances");
        assert_eq!(parts, vec!["report", "balances"]);
    }

    #[test]
    fn test_parse_alias_expansion_single_quotes() {
        let parts = parse_alias_expansion("query 'SELECT account'");
        assert_eq!(parts, vec!["query", "SELECT account"]);
    }

    #[test]
    fn test_parse_alias_expansion_double_quotes() {
        let parts = parse_alias_expansion("query \"SELECT account, sum(position)\"");
        assert_eq!(parts, vec!["query", "SELECT account, sum(position)"]);
    }

    #[test]
    fn test_parse_alias_expansion_nested_quotes() {
        let parts = parse_alias_expansion("query 'SELECT \"account\"'");
        assert_eq!(parts, vec!["query", "SELECT \"account\""]);
    }

    #[test]
    fn test_parse_alias_expansion_multiple_args() {
        let parts = parse_alias_expansion("report balances -f csv");
        assert_eq!(parts, vec!["report", "balances", "-f", "csv"]);
    }

    #[test]
    fn test_expand_aliases_with_alias() {
        let config = Config {
            aliases: {
                let mut aliases = std::collections::HashMap::new();
                aliases.insert("bal".to_string(), "report balances".to_string());
                aliases
            },
            ..Default::default()
        };

        let args = vec![
            "rledger".to_string(),
            "bal".to_string(),
            "main.beancount".to_string(),
        ];

        let expanded = expand_aliases(args, &config);
        assert_eq!(
            expanded,
            vec!["rledger", "report", "balances", "main.beancount"]
        );
    }

    #[test]
    fn test_expand_aliases_no_alias() {
        let config = Config::default();

        let args = vec![
            "rledger".to_string(),
            "check".to_string(),
            "main.beancount".to_string(),
        ];

        let expanded = expand_aliases(args.clone(), &config);
        assert_eq!(expanded, args);
    }

    #[test]
    fn test_expand_aliases_with_profile() {
        let config = Config {
            aliases: {
                let mut aliases = std::collections::HashMap::new();
                aliases.insert("bal".to_string(), "report balances".to_string());
                aliases
            },
            ..Default::default()
        };

        let args = vec![
            "rledger".to_string(),
            "-P".to_string(),
            "business".to_string(),
            "bal".to_string(),
        ];

        let expanded = expand_aliases(args, &config);
        assert_eq!(
            expanded,
            vec!["rledger", "-P", "business", "report", "balances"]
        );
    }

    #[test]
    fn test_parse_alias_expansion_empty() {
        let parts = parse_alias_expansion("");
        assert_eq!(parts, [] as [std::string::String; 0]);
    }

    #[test]
    fn test_parse_alias_expansion_whitespace_only() {
        let parts = parse_alias_expansion("   \t   ");
        assert_eq!(parts, [] as [std::string::String; 0]);
    }

    #[test]
    fn test_parse_alias_expansion_tabs() {
        let parts = parse_alias_expansion("report\tbalances\t-f\tcsv");
        assert_eq!(parts, vec!["report", "balances", "-f", "csv"]);
    }

    #[test]
    fn test_parse_alias_expansion_mixed_quotes() {
        let parts = parse_alias_expansion("query 'single' \"double\"");
        assert_eq!(parts, vec!["query", "single", "double"]);
    }

    #[test]
    fn test_parse_alias_expansion_complex_query() {
        let parts = parse_alias_expansion(
            "query 'SELECT account, sum(position) WHERE account ~ \"Expenses:Food\"'",
        );
        assert_eq!(parts.len(), 2);
        assert_eq!(parts[0], "query");
        assert!(parts[1].contains("Expenses:Food"));
    }

    #[test]
    fn test_expand_aliases_empty_args() {
        let config = Config::default();
        let args: Vec<String> = vec![];
        let expanded = expand_aliases(args.clone(), &config);
        assert_eq!(expanded, args);
    }

    #[test]
    fn test_expand_aliases_only_program_name() {
        let config = Config::default();
        let args = vec!["rledger".to_string()];
        let expanded = expand_aliases(args.clone(), &config);
        assert_eq!(expanded, args);
    }

    #[test]
    fn test_expand_aliases_flag_only() {
        let config = Config::default();
        let args = vec!["rledger".to_string(), "--help".to_string()];
        let expanded = expand_aliases(args.clone(), &config);
        assert_eq!(expanded, args);
    }

    #[test]
    fn test_expand_aliases_skips_plugin_budget_value() {
        // `--plugin-max-time-secs 120 bal`: `120` is the flag's value, not
        // the command, so `bal` must still expand. The same for
        // `--plugin-max-memory-mb`, which the hand-kept list this test once
        // guarded had left out.
        let config = Config {
            aliases: {
                let mut aliases = std::collections::HashMap::new();
                aliases.insert("bal".to_string(), "report balances".to_string());
                aliases
            },
            ..Default::default()
        };
        let args: Vec<String> = [
            "rledger",
            "--plugin-max-time-secs",
            "120",
            "--plugin-max-memory-mb",
            "512",
            "-P",
            "work",
            "bal",
        ]
        .iter()
        .map(ToString::to_string)
        .collect();
        assert_eq!(
            expand_aliases(args, &config),
            vec![
                "rledger",
                "--plugin-max-time-secs",
                "120",
                "--plugin-max-memory-mb",
                "512",
                "-P",
                "work",
                "report",
                "balances"
            ]
        );
    }

    #[test]
    fn test_expand_aliases_with_long_profile() {
        let config = Config {
            aliases: {
                let mut aliases = std::collections::HashMap::new();
                aliases.insert("bal".to_string(), "report balances".to_string());
                aliases
            },
            ..Default::default()
        };

        let args = vec![
            "rledger".to_string(),
            "--profile".to_string(),
            "work".to_string(),
            "bal".to_string(),
        ];

        let expanded = expand_aliases(args, &config);
        assert_eq!(
            expanded,
            vec!["rledger", "--profile", "work", "report", "balances"]
        );
    }

    #[test]
    fn test_expand_aliases_preserves_trailing_args() {
        let config = Config {
            aliases: {
                let mut aliases = std::collections::HashMap::new();
                aliases.insert("is".to_string(), "report income".to_string());
                aliases
            },
            ..Default::default()
        };

        let args = vec![
            "rledger".to_string(),
            "is".to_string(),
            "-f".to_string(),
            "csv".to_string(),
            "--verbose".to_string(),
        ];

        let expanded = expand_aliases(args, &config);
        assert_eq!(
            expanded,
            vec!["rledger", "report", "income", "-f", "csv", "--verbose"]
        );
    }

    #[test]
    fn test_expand_aliases_with_quoted_alias() {
        let config = Config {
            aliases: {
                let mut aliases = std::collections::HashMap::new();
                aliases.insert(
                    "expenses".to_string(),
                    "query 'SELECT account, sum(position)'".to_string(),
                );
                aliases
            },
            ..Default::default()
        };

        let args = vec!["rledger".to_string(), "expenses".to_string()];

        let expanded = expand_aliases(args, &config);
        assert_eq!(expanded.len(), 3);
        assert_eq!(expanded[0], "rledger");
        assert_eq!(expanded[1], "query");
        assert_eq!(expanded[2], "SELECT account, sum(position)");
    }

    #[test]
    fn test_expand_aliases_builtin_not_overridden() {
        // Even if user defines an alias named "check", it shouldn't conflict
        // since the actual command "check" isn't an alias
        let config = Config::default();

        let args = vec![
            "rledger".to_string(),
            "check".to_string(),
            "file.beancount".to_string(),
        ];

        let expanded = expand_aliases(args.clone(), &config);
        assert_eq!(expanded, args);
    }

    #[test]
    fn test_cli_parsing_profile_flag() {
        use clap::Parser;

        let cli =
            Cli::try_parse_from(["rledger", "-P", "work", "check", "file.beancount"]).unwrap();
        assert_eq!(cli.profile, Some("work".to_string()));

        let cli = Cli::try_parse_from([
            "rledger",
            "--profile",
            "business",
            "check",
            "file.beancount",
        ])
        .unwrap();
        assert_eq!(cli.profile, Some("business".to_string()));
    }

    #[test]
    fn test_cli_parsing_no_profile() {
        use clap::Parser;

        let cli = Cli::try_parse_from(["rledger", "check", "file.beancount"]).unwrap();
        assert_eq!(cli.profile, None);
    }

    #[test]
    fn test_require_file_with_config() {
        let config = Config {
            default: rustledger::config::DefaultConfig {
                file: Some("/test/file.beancount".to_string()),
                ..Default::default()
            },
            ..Default::default()
        };

        // When file is None, should get from config
        let result = require_file(None, &config, None);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), PathBuf::from("/test/file.beancount"));
    }

    #[test]
    fn test_require_file_with_profile() {
        let config = Config {
            default: rustledger::config::DefaultConfig {
                file: Some("/default.beancount".to_string()),
                ..Default::default()
            },
            profiles: {
                let mut m = std::collections::HashMap::new();
                m.insert(
                    "work".to_string(),
                    rustledger::config::ProfileConfig {
                        file: Some("/work.beancount".to_string()),
                        ..Default::default()
                    },
                );
                m
            },
            ..Default::default()
        };

        // With profile, should get profile's file
        let result = require_file(None, &config, Some("work"));
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), PathBuf::from("/work.beancount"));
    }

    #[test]
    fn test_require_file_cli_overrides_config() {
        let config = Config {
            default: rustledger::config::DefaultConfig {
                file: Some("/config.beancount".to_string()),
                ..Default::default()
            },
            ..Default::default()
        };

        let cli_file = PathBuf::from("/cli.beancount");
        let result = require_file(Some(&cli_file), &config, None);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), PathBuf::from("/cli.beancount"));
    }

    #[test]
    fn test_require_file_no_file_no_config() {
        let config = Config::default();
        let result = require_file(None, &config, None);
        assert!(result.is_err());
    }

    #[test]
    fn test_get_file_with_tilde_expansion() {
        let config = Config {
            default: rustledger::config::DefaultConfig {
                file: Some("~/ledger.beancount".to_string()),
                ..Default::default()
            },
            ..Default::default()
        };

        let result = get_file(None, &config, None);
        assert!(result.is_some());

        // Should be expanded (if home dir is available)
        let path = result.unwrap();
        if let Some(home) = dirs::home_dir() {
            assert_eq!(path, home.join("ledger.beancount"));
        }
    }
}
