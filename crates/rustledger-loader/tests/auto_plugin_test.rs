//! `plugin "beancount.plugins.auto"` runs `auto_accounts` and then
//! `implicit_prices`, as beancount's does (`loader.combine_plugins`).
//!
//! Both parts run after booking, where the plugin is declared, as beancount
//! runs them; the reference is expanded into both by
//! `rustledger_plugin::plugin_parts`.
//! It used to be refused as an unsupported Python module (E8004), and then
//! every account it would have opened was reported as never opened.

#![cfg(all(feature = "validation", feature = "plugins"))]

use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, VirtualFileSystem, load_with_fs};
use std::path::Path;

fn load_source(text: &str) -> Ledger {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", text);
    load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(vfs),
    )
    .expect("loads")
}

/// No `open`s, and one priced posting: `auto_accounts` must open the
/// accounts the booked transaction names and `implicit_prices` must add the
/// price. `Income:Gains` is elided and books to zero, which booking drops,
/// so after booking (where beancount runs the plugin, and so does rledger)
/// nothing names it: bean-check 3.2.3 opens `Assets:Cash` and
/// `Assets:Stock` only.
const LEDGER: &str = "2024-01-02 * \"buy\"\n  Assets:Stock  2 HOOL {10 USD} @ 11 USD\n  \
    Assets:Cash  -20 USD\n  Income:Gains\n";

#[test]
fn test_invalid_auto_accounts_reports_the_included_declaration_once() {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", "include \"plugins.beancount\"\n");
    vfs.add_file("plugins.beancount", "\nplugin \"auto_accounts\" \"[]\"\n");
    let ledger = load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(vfs),
    )
    .expect("loads");

    assert_eq!(ledger.errors.len(), 1);
    let error = &ledger.errors[0];
    assert!(error.is_plugin_failure());
    assert!(
        error
            .message
            .contains("Invalid auto_accounts configuration")
    );
    let location = error.location.as_ref().expect("declaration location");
    assert!(location.file.ends_with("plugins.beancount"));
    assert_eq!((location.line, location.column), (2, 1));
}

#[test]
fn test_scoped_auto_accounts_limits_early_and_booked_opens() {
    // Booking drops Income:Gains, so only Early can report its missing open.
    let scoped = "plugin \"auto_accounts\" \"['Assets:Stock']\"\n";
    let ledger = load_source(&format!("{scoped}{LEDGER}"));
    let mut missing = Vec::new();
    for error in &ledger.errors {
        assert_eq!(error.code, "E1001", "{error:?}");
        missing.push(error.message.as_str());
    }
    assert_eq!(missing.len(), 2, "{missing:?}");
    for account in ["Assets:Cash", "Income:Gains"] {
        assert!(missing.iter().any(|message| message.contains(account)));
    }
    assert_eq!(opened(&ledger), ["Assets:Stock"]);

    let mixed = load_source(&format!("{scoped}plugin \"auto_accounts\"\n{LEDGER}"));
    assert!(mixed.errors.is_empty(), "{:?}", mixed.errors);
    let mut accounts = opened(&mixed);
    accounts.sort_unstable();
    assert_eq!(accounts, ["Assets:Cash", "Assets:Stock"]);
}

/// The one plugin error a load with a refused configuration reports, after
/// checking that nothing ran: no opens, no prices, and every account the
/// ledger names reported as never opened.
fn refused_configuration(declaration: &str) -> String {
    let ledger = load_source(&format!("{declaration}\n{LEDGER}"));
    assert!(opened(&ledger).is_empty(), "{declaration}");
    assert!(
        !ledger
            .directives
            .iter()
            .any(|d| matches!(d.value, Directive::Price(_))),
        "{declaration}"
    );
    let (plugin, others): (Vec<_>, Vec<_>) = ledger.errors.iter().partition(|e| e.code == "PLUGIN");
    assert!(
        others.iter().all(|e| e.code == "E1001"),
        "{declaration}: {others:?}"
    );
    let [error] = plugin.as_slice() else {
        panic!("{declaration}: {plugin:?}");
    };
    assert!(error.is_plugin_failure(), "{declaration}");
    let location = error.location.as_ref().expect("declaration location");
    assert_eq!((location.line, location.column), (1, 1), "{declaration}");
    error.message.clone()
}

/// beancount's `auto` passes its configuration to both its parts, neither of
/// which takes one (a `TypeError` in bean-check 3.2.3), so a configured
/// `auto` is an error at the declaration and runs neither part, under either
/// name, instead of scoping one part and being dropped by the other.
#[test]
fn test_configured_auto_is_refused_at_the_declaration() {
    for name in ["beancount.plugins.auto", "auto"] {
        let message = refused_configuration(&format!("plugin \"{name}\" \"['Assets']\""));
        assert_eq!(
            message,
            format!(
                "Invalid configuration for plugin \"{name}\": it takes no configuration; to \
                 scope account opening, declare `plugin \"auto_accounts\" \"[...]\"` and \
                 `plugin \"implicit_prices\"` separately"
            )
        );
    }
}

/// A scope is an rledger extension, accepted on the bare `auto_accounts`
/// name only: `beancount.plugins.auto_accounts` behaves as beancount's, which
/// takes no configuration, and the error names the bare name.
#[test]
fn test_configured_beancount_auto_accounts_path_is_refused() {
    let message =
        refused_configuration("plugin \"beancount.plugins.auto_accounts\" \"['Assets:Stock']\"");
    assert_eq!(
        message,
        "Invalid configuration for plugin \"beancount.plugins.auto_accounts\": it takes no \
         configuration, as in beancount; to scope account opening, declare \
         `plugin \"auto_accounts\" \"[...]\"`"
    );
}

/// The bare name takes the scope; unconfigured, both names open every
/// account the booked ledger names.
#[test]
fn test_auto_accounts_names_without_configuration_are_unchanged() {
    let bare = load_source(&format!(
        "plugin \"auto_accounts\" \"['Assets']\"\n{LEDGER}"
    ));
    let mut accounts = opened(&bare);
    accounts.sort_unstable();
    assert_eq!(accounts, ["Assets:Cash", "Assets:Stock"]);
    assert!(
        bare.errors.iter().all(|e| e.code == "E1001"),
        "{:?}",
        bare.errors
    );
    for name in ["auto_accounts", "beancount.plugins.auto_accounts"] {
        let ledger = load_source(&format!("plugin \"{name}\"\n{LEDGER}"));
        assert!(ledger.errors.is_empty(), "{name}: {:?}", ledger.errors);
        let mut accounts = opened(&ledger);
        accounts.sort_unstable();
        assert_eq!(accounts, ["Assets:Cash", "Assets:Stock"], "{name}");
    }
}

/// The declaration fallback is not specific to `auto_accounts`: any
/// plugin's configuration error that carries no location of its own is
/// reported at the declaration.
#[test]
fn test_other_plugin_config_error_points_at_its_declaration() {
    let ledger = load_source("\n\nplugin \"zerosum\" \"garbage\"\n");
    let failures: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_plugin_failure())
        .collect();
    let [error] = failures.as_slice() else {
        panic!("{:?}", ledger.errors);
    };
    let location = error.location.as_ref().expect("declaration location");
    assert!(location.file.ends_with("main.beancount"), "{location:?}");
    assert_eq!((location.line, location.column), (3, 1), "{error:?}");
}

#[test]
fn test_auto_plugin_runs_auto_accounts_and_implicit_prices() {
    for name in ["beancount.plugins.auto", "auto"] {
        let ledger = load_source(&format!("plugin \"{name}\"\n{LEDGER}"));
        let errors: Vec<_> = ledger
            .errors
            .iter()
            .map(|e| format!("{}: {}", e.code, e.message))
            .collect();
        assert!(errors.is_empty(), "{name}: {errors:?}");
        let opens = ledger
            .directives
            .iter()
            .filter(|d| matches!(d.value, Directive::Open(_)))
            .count();
        assert_eq!(opens, 2, "{name}: auto_accounts opens the booked accounts");
        let prices: Vec<_> = ledger
            .directives
            .iter()
            .filter_map(|d| match &d.value {
                Directive::Price(p) => Some(format!("{} {}", p.currency, p.amount)),
                _ => None,
            })
            .collect();
        assert_eq!(
            prices,
            ["HOOL 11 USD"],
            "{name}: implicit_prices adds the price"
        );
    }
}

/// Without the plugin, the same ledger fails: the test above is not passing
/// for some other reason.
#[test]
fn test_auto_plugin_ledger_needs_the_plugin() {
    let ledger = load_source(LEDGER);
    assert!(
        ledger.errors.iter().any(|e| e.code == "E1001"),
        "{:?}",
        ledger.errors
    );
}

/// `check --auto` (`LoadOptions::auto_accounts`) loads the same plugin as
/// `bean-check --auto` (`beancount.plugins.auto`): it opened the accounts but
/// added no implicit price.
#[test]
fn test_auto_flag_runs_auto_accounts_and_implicit_prices() {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", LEDGER);
    let options = LoadOptions {
        auto_accounts: true,
        ..LoadOptions::default()
    };
    let ledger = load_with_fs(Path::new("main.beancount"), &options, Box::new(vfs)).expect("loads");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let opens = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, Directive::Open(_)))
        .count();
    let prices = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, Directive::Price(_)))
        .count();
    assert_eq!((opens, prices), (2, 1));
}

fn opened(ledger: &Ledger) -> Vec<String> {
    ledger
        .directives
        .iter()
        .filter_map(|s| match &s.value {
            Directive::Open(o) => Some(o.account.to_string()),
            _ => None,
        })
        .collect()
}

/// `auto_accounts` runs after booking, as beancount runs it, so it opens
/// nothing for a transaction booking refused: beancount's plugin never sees
/// one. It ran before booking, and opened `Assets:Broker`, which only the
/// refused sale below names; bean-check 3.2.3 opens `Assets:Cash` and
/// `Assets:Stock` and reports the sale's booking error alone. No account of
/// the sale is reported as never opened either: Early judges against the
/// opens the plugin would insert (`early_validation_view`).
#[test]
fn test_auto_accounts_opens_nothing_for_a_transaction_booking_refuses() {
    let ledger = load_source(
        "plugin \"beancount.plugins.auto_accounts\"\n\
         2024-01-02 * \"buy\"\n  Assets:Stock  2 HOOL {10 USD}\n  Assets:Cash  -20 USD\n\
         2024-01-03 * \"oversell\"\n  Assets:Stock  -5 HOOL {}\n  Assets:Broker  50 USD\n",
    );
    let codes: Vec<&str> = ledger.errors.iter().map(|e| e.code.as_str()).collect();
    assert!(!codes.contains(&"E1001"), "{:?}", ledger.errors);
    assert_eq!(
        codes.len(),
        1,
        "the booking error alone: {:?}",
        ledger.errors
    );
    assert_eq!(opened(&ledger), ["Assets:Cash", "Assets:Stock"]);
}
