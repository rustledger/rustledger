//! Non-fatal advisory passes — lints.
//!
//! `rledger lint <NAME> <ARGS...>` runs a named lint over the given inputs and
//! reports issues without failing the build. The first lint is `transfers`,
//! which finds likely inter-account transfer pairs and (optionally) links
//! them with `^link:` tags.
//!
//! Every lint gets its ledger from [`load`], the shared loader, which
//! decides which load and processing errors a lint may answer over. A new
//! lint picks one of its levels rather than calling the loader itself.

use crate::cmd::report_cmd::Diagnostics;
use anyhow::Result;
use clap::{Parser, Subcommand, ValueEnum};
use std::process::ExitCode;

pub mod closed_nonempty;
pub mod control_chars;
pub mod cross_group;
pub mod linked_transit;
pub mod load;
pub mod time_order;
pub mod transfers;

/// Output format of the lints' reports (`linked-transit`, `closed-nonempty`,
/// `control-chars`; `transfers` has its own).
#[derive(Debug, Clone, Copy, Default, ValueEnum)]
pub enum OutputFormat {
    /// Human-readable text (default).
    #[default]
    Text,
    /// JSON: a single object with a `findings` array.
    Json,
}

/// Run non-fatal advisory passes over one or more beancount files.
#[derive(Parser, Debug)]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// The specific lint to run.
    #[command(subcommand)]
    pub lint: LintKind,
}

/// Available lints.
#[derive(Subcommand, Debug)]
pub enum LintKind {
    /// Detect inter-account transfer pairs.
    Transfers(transfers::Args),
    /// Check explicitly linked transfer legs through configured transit accounts.
    LinkedTransit(linked_transit::Args),
    /// Report transactions spanning configured account groups.
    CrossGroup(cross_group::Args),
    /// Report accounts closed while still holding a non-zero balance.
    ///
    /// `check` stays silent on this to match `bean-check`; this lint is the
    /// place the advisory lives.
    ClosedNonempty(closed_nonempty::Args),
    /// Report control characters in the ledger's strings (narrations,
    /// payees, metadata, comments).
    ///
    /// `check` accepts them, as `bean-check` does; this lint finds them,
    /// usually left by imported or shared data.
    ControlChars(control_chars::Args),
    /// Report same-day transactions on one account whose booking order
    /// contradicts their RFC 3339 `time` metadata.
    ///
    /// Booking order is date, then file rank (the main file first, then each
    /// include as the loader reads it), then position in the file: an
    /// included file's transactions book after all of its includer's,
    /// wherever the include line sits. Opt-in: nothing is reordered, since
    /// booking order decides which lots a reduction takes; this only says
    /// where that order disagrees with the clock.
    TimeOrder(time_order::Args),
}

/// Dispatch to the requested lint, writing its report to stdout.
///
/// # Errors
/// Propagates errors from the underlying lint implementation.
pub fn run(args: &Args) -> Result<ExitCode> {
    match &args.lint {
        LintKind::Transfers(t_args) => transfers::run(t_args),
        LintKind::LinkedTransit(t_args) => linked_transit::run(t_args),
        LintKind::CrossGroup(t_args) => cross_group::run(t_args),
        LintKind::ClosedNonempty(c_args) => closed_nonempty::run(c_args),
        LintKind::ControlChars(c_args) => control_chars::run(c_args),
        LintKind::TimeOrder(t_args) => time_order::run(t_args),
    }
}

/// Dispatch to the requested lint, writing its report to `out`.
///
/// Writer-injectable variant used by `ag-rledger`; behavior otherwise
/// matches [`run`]. `warnings` and `err` are where a lint's warnings go (see
/// [`crate::cmd::messages::Messages`]): `linked-transit`'s, and the
/// [`load::LOAD_ERRORS`] warning `transfers` and `control-chars` give when
/// they answer over a file with load errors.
///
/// # Errors
/// Propagates errors from the underlying lint implementation.
pub fn run_with_writer<W: std::io::Write>(
    args: &Args,
    out: &mut W,
    warnings: Option<&mut dyn Diagnostics>,
    err: &mut dyn std::io::Write,
) -> Result<ExitCode> {
    match &args.lint {
        LintKind::Transfers(t_args) => transfers::run_with_writer(t_args, out, warnings, err),
        LintKind::LinkedTransit(t_args) => {
            linked_transit::run_with_writer(t_args, out, warnings, err)
        }
        LintKind::CrossGroup(t_args) => cross_group::run_with_writer(t_args, out, warnings, err),
        LintKind::ClosedNonempty(c_args) => closed_nonempty::run_with_writer(c_args, out),
        LintKind::ControlChars(c_args) => {
            control_chars::run_with_writer(c_args, out, warnings, err)
        }
        LintKind::TimeOrder(t_args) => time_order::run_with_writer(t_args, out, warnings, err),
    }
}

/// The exit status of every lint that could not answer.
///
/// That is a missing file, a file the shared loader ([`load`]) refuses (load
/// errors, or a booking or plugin failure for a lint over the booked
/// ledger), or a configuration the lint refuses.
///
/// One rule for every lint: 0 means it answered, 1 means a finding under an
/// opt-in fail flag (`linked-transit --fail-on`), and 2 means it could not
/// answer, as `rledger check` exits 2 on a file it cannot read.
pub const ERROR_EXIT_CODE: u8 = 2;
