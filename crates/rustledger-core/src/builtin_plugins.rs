//! Beancount's built-in plugins, `beancount.ops.pad`, `beancount.ops.balance`
//! and `beancount.ops.documents`, and how many times a load runs each.
//!
//! Beancount implements padding, balance assertions and document existence
//! as plugins. In its default `plugin_processing_mode` it runs `documents`
//! before the file's plugins and `pad` then `balance` after them; under
//! `option "plugin_processing_mode" "raw"` it runs only the plugins the file
//! declares (#3239), and a file can declare these three by module name to
//! run them anyway. rledger implements all three as checks of its own (the
//! pad computation, the balance check, document discovery and existence),
//! and [`BuiltinPlugins`] says how many times beancount would have run each,
//! which is what those checks follow.

/// One of beancount's built-in plugins, by the module a `plugin` directive
/// names it with.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinPlugin {
    /// `beancount.ops.pad`: inserts each `pad`'s padding, and reports an
    /// unused pad (E2003) and one padding a lot held at cost (E2005).
    Pad,
    /// `beancount.ops.balance`: compares each `balance` with its account
    /// (E2001, E2002).
    Balance,
    /// `beancount.ops.documents`: discovers the files under
    /// `option "documents"` and reports a `document` whose file does not
    /// exist (E8001).
    Documents,
}

impl BuiltinPlugin {
    /// The plugin a `plugin` directive names by `module`, if it is one of
    /// these. Only the module beancount ships counts: a `python:` prefix
    /// (forcing the Python runtime) or another spelling is not this plugin.
    #[must_use]
    pub fn from_module(module: &str) -> Option<Self> {
        match module {
            "beancount.ops.pad" => Some(Self::Pad),
            "beancount.ops.balance" => Some(Self::Balance),
            "beancount.ops.documents" => Some(Self::Documents),
            _ => None,
        }
    }

    /// The module beancount implements this plugin in.
    #[must_use]
    pub const fn module(self) -> &'static str {
        match self {
            Self::Pad => "beancount.ops.pad",
            Self::Balance => "beancount.ops.balance",
            Self::Documents => "beancount.ops.documents",
        }
    }
}

/// How many times a load runs each of beancount's built-in plugins, and,
/// for `balance`, whether each run comes before the first `pad` run.
///
/// Built by [`Self::for_mode`] from the ledger's mode and the built-ins it
/// declares, in the order beancount runs them. Each count is what
/// bean-check 3.2.3 does when a plugin runs that many times; a plugin
/// beancount runs twice reports its errors twice:
///
/// - `pad`: the first run inserts the padding and reports what it reports.
///   A later run finds every balance its pads served already met, so it
///   reports every `pad` as unused (E2003) once more.
/// - `balance`: a run before the first `pad` run compares each balance with
///   its account unpadded; a run after it, padded.
/// - `documents`: each run reports a missing `document` file (E8001).
///   Discovery adds no `document` for a file one already names, so it adds
///   each file once however many times it runs (beancount adds it again on
///   every run: a deliberate difference).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuiltinPlugins {
    /// Times `beancount.ops.pad` runs.
    pub pad_runs: u32,
    /// Times `beancount.ops.balance` runs before the first `pad` run, or
    /// with none: each compares a balance with the unpadded account.
    pub unpadded_balance_runs: u32,
    /// Times `beancount.ops.balance` runs after the first `pad` run: each
    /// compares a balance with the padded account.
    pub padded_balance_runs: u32,
    /// Times `beancount.ops.documents` runs.
    pub documents_runs: u32,
}

impl Default for BuiltinPlugins {
    fn default() -> Self {
        Self::DEFAULT
    }
}

impl BuiltinPlugins {
    /// The default mode with nothing declared: `documents`, then `pad`, then
    /// `balance`, once each.
    pub const DEFAULT: Self = Self {
        pad_runs: 1,
        unpadded_balance_runs: 0,
        padded_balance_runs: 1,
        documents_runs: 1,
    };

    /// Raw mode with nothing declared: none of them runs.
    pub const NONE: Self = Self {
        pad_runs: 0,
        unpadded_balance_runs: 0,
        padded_balance_runs: 0,
        documents_runs: 0,
    };

    /// The runs of a load in raw mode (`raw`) or the default mode, whose
    /// file declares `declared`, in the order it runs them.
    ///
    /// Beancount 3.2.3 runs, in the default mode, `documents`, then the
    /// file's plugins, then `pad` and `balance`; in raw mode the file's
    /// plugins only. A built-in the default mode runs anyway and the file
    /// declares again therefore runs twice, as in beancount: a declared
    /// `balance` runs before the default `pad`, so it compares unpadded.
    #[must_use]
    pub fn for_mode(raw: bool, declared: impl IntoIterator<Item = BuiltinPlugin>) -> Self {
        let mut runs = Self::NONE;
        if !raw {
            runs.run(BuiltinPlugin::Documents);
        }
        for plugin in declared {
            runs.run(plugin);
        }
        if !raw {
            runs.run(BuiltinPlugin::Pad);
            runs.run(BuiltinPlugin::Balance);
        }
        runs
    }

    /// Count one more run of `plugin`, after the runs counted so far.
    const fn run(&mut self, plugin: BuiltinPlugin) {
        let count = match plugin {
            BuiltinPlugin::Pad => &mut self.pad_runs,
            BuiltinPlugin::Balance if self.pad_runs == 0 => &mut self.unpadded_balance_runs,
            BuiltinPlugin::Balance => &mut self.padded_balance_runs,
            BuiltinPlugin::Documents => &mut self.documents_runs,
        };
        *count = count.saturating_add(1);
    }

    /// Whether `pad`s insert their padding.
    #[must_use]
    pub const fn pads(&self) -> bool {
        self.pad_runs > 0
    }

    /// Whether any `balance` is compared with its account.
    #[must_use]
    pub const fn checks_balances(&self) -> bool {
        self.unpadded_balance_runs > 0 || self.padded_balance_runs > 0
    }

    /// Whether documents are discovered and looked for.
    #[must_use]
    pub const fn handles_documents(&self) -> bool {
        self.documents_runs > 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use BuiltinPlugin::{Balance, Documents, Pad};

    #[test]
    fn test_builtin_plugin_from_module_round_trips() {
        for plugin in [Pad, Balance, Documents] {
            assert_eq!(BuiltinPlugin::from_module(plugin.module()), Some(plugin));
        }
        for other in [
            "beancount.ops.validation",
            "beancount.ops",
            "beancount.plugins.auto",
            "python:beancount.ops.pad",
            "beancount.ops.Pad",
        ] {
            assert_eq!(BuiltinPlugin::from_module(other), None, "{other}");
        }
    }

    #[test]
    fn test_builtin_plugins_for_mode_counts_runs_in_beancounts_order() {
        assert_eq!(BuiltinPlugins::for_mode(false, []), BuiltinPlugins::DEFAULT);
        assert_eq!(BuiltinPlugins::for_mode(true, []), BuiltinPlugins::NONE);
        // A declared `balance` runs before the default mode's `pad`.
        let runs = BuiltinPlugins::for_mode(false, [Balance]);
        assert_eq!(
            (runs.unpadded_balance_runs, runs.padded_balance_runs),
            (1, 1)
        );
        // Raw, `balance` declared before `pad`: compared unpadded only.
        let runs = BuiltinPlugins::for_mode(true, [Balance, Pad]);
        assert_eq!(
            (
                runs.pad_runs,
                runs.unpadded_balance_runs,
                runs.padded_balance_runs
            ),
            (1, 1, 0)
        );
        // Raw, `pad` then `balance`: as the default mode, less `documents`.
        let runs = BuiltinPlugins::for_mode(true, [Pad, Balance]);
        assert_eq!(
            runs,
            BuiltinPlugins {
                documents_runs: 0,
                ..BuiltinPlugins::DEFAULT
            }
        );
        let runs = BuiltinPlugins::for_mode(false, [Pad, Documents]);
        assert_eq!((runs.pad_runs, runs.documents_runs), (2, 2));
    }
}
