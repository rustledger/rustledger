//! Helper functions for validation.

use rustledger_core::{Account, NaiveDate};

use crate::LedgerState;
use crate::error::{ErrorCode, ValidationError};

/// The `E1005` (`InvalidAccountName`) error for `account`, with `reason` from
/// [`validate_account_name`]. The one definition of that message, shared by
/// the `open` check and the unknown-account checks below.
pub fn invalid_account_name_error(
    account: &Account,
    reason: &str,
    date: NaiveDate,
) -> ValidationError {
    ValidationError::new(
        ErrorCode::InvalidAccountName,
        format!("Invalid account name \"{account}\": {reason}"),
        date,
    )
    .with_context(account.to_string())
}

/// Report a reference to an account that is not open.
///
/// When the name itself is invalid under this ledger's roots (say
/// `Actifs:CCM:Courant` without `option "name_assets" "Actifs"`), that is the
/// error: `E1005` naming the configured roots and the option that renames
/// one. Reporting `E1001` "never opened" there pointed at the wrong fix, since
/// the `open` it suggests is rejected too (#2514). Beancount reports
/// `Invalid account name` for such an account as well. Otherwise this pushes
/// `E1001` with `unopened_message`.
///
/// Every unknown-account report goes through here, so the name check cannot
/// be skipped by one directive kind.
pub fn push_unknown_account(
    state: &LedgerState,
    account: &Account,
    date: NaiveDate,
    unopened_message: impl FnOnce() -> String,
    errors: &mut Vec<ValidationError>,
) {
    if let Some(reason) = validate_account_name(account, &state.options.account_types) {
        errors.push(invalid_account_name_error(account, &reason, date));
        return;
    }
    errors.push(ValidationError::new(
        ErrorCode::AccountNotOpen,
        unopened_message(),
        date,
    ));
}

/// Push an `E1001` (`AccountNotOpen`) error for `account` at `date` (or
/// `E1005` for an invalid name, see [`push_unknown_account`]). `subject`
/// names the account's role in the message — `"Account"`, `"Pad target
/// account"`, `"Pad source account"` — producing
/// `"<subject> <account> was never opened"`, or, for an account opened only
/// after `date`, [`not_yet_open_message`]. This is the single definition of
/// the E1001 message and code, shared by every directive validator that reports
/// an unopened account.
pub fn push_account_not_open(
    state: &LedgerState,
    account: &Account,
    date: NaiveDate,
    subject: &str,
    errors: &mut Vec<ValidationError>,
) {
    push_unknown_account(
        state,
        account,
        date,
        || match state.accounts.get(account) {
            Some(later) if later.opened > date => {
                not_yet_open_message(subject, account, date, later.opened)
            }
            _ => format!("{subject} {account} was never opened"),
        },
        errors,
    );
}

/// The `E1001` message for `account` referenced on `date`, before its
/// `open` on `opened`: `"<subject> <account> is inactive on <date> (not
/// opened until <opened>)"`. Beancount calls that an `inactive account`, as
/// it does a closed one, not an unknown one (#2896). The one wording for a
/// posting, a `pad`, a `balance` or any other directive.
pub fn not_yet_open_message(
    subject: &str,
    account: &Account,
    date: NaiveDate,
    opened: NaiveDate,
) -> String {
    format!("{subject} {account} is inactive on {date} (not opened until {opened})")
}

/// Whether `account` has been opened on or before `date`.
///
/// `state.accounts` holds every `open` in the ledger, registered before the
/// late phase's date-ordered walk, so presence alone does not mean "open
/// yet": the date has to be compared. (An `open` sorts first on its day, so
/// a directive on the open date counts as after it.)
pub fn is_opened_by(state: &LedgerState, account: &Account, date: NaiveDate) -> bool {
    state
        .accounts
        .get(account)
        .is_some_and(|a| a.opened <= date)
}

/// Account-presence check for E1001: whether `account` was opened on or
/// before `date` (see [`is_opened_by`]). Returns `true` when it was;
/// otherwise pushes the E1001 error (via [`push_account_not_open`]) and
/// returns `false`. Callers that need to bail out on an unopened account
/// branch on the returned `bool`.
pub fn require_account_open(
    state: &LedgerState,
    account: &Account,
    date: NaiveDate,
    subject: &str,
    errors: &mut Vec<ValidationError>,
) -> bool {
    if is_opened_by(state, account, date) {
        return true;
    }
    push_account_not_open(state, account, date, subject, errors);
    false
}

/// Report each of `accounts` whose name is invalid under this ledger's roots
/// (`E1005`), as beancount does: it checks every account token against the
/// configured roots when it reads it, wherever the token stands. The check
/// is [`validate_account_name`] with the ledger's `account_types`, so a root
/// renamed by `option "name_assets"` counts. The one place an account read
/// from a value (metadata, a `custom` directive's values) is checked.
pub fn push_invalid_accounts<'a>(
    state: &LedgerState,
    accounts: impl IntoIterator<Item = &'a Account>,
    date: NaiveDate,
    errors: &mut Vec<ValidationError>,
) {
    for account in accounts {
        if is_opened_valid(state, account) {
            continue;
        }
        if let Some(reason) = validate_account_name(account, &state.options.account_types) {
            errors.push(invalid_account_name_error(account, &reason, date));
        }
    }
}

/// Whether `account` is already known to pass [`validate_account_name`]
/// under this ledger's roots: [`super::account::validate_open`], the only
/// place an account enters `state.accounts`, ran that same check with the
/// same `account_types` and put every name it failed in
/// `state.invalid_opened`.
///
/// So an opened account not in `invalid_opened` is valid, and the check,
/// which runs the lexer, can be skipped: an account-valued metadata entry
/// almost always names an opened account, and re-lexing each one was ~0.8%
/// of `rledger check` on a metadata-heavy ledger. An account this cannot
/// vouch for is checked as before.
fn is_opened_valid(state: &LedgerState, account: &Account) -> bool {
    state.accounts.contains_key(account)
        && (state.invalid_opened.is_empty() || !state.invalid_opened.contains(account))
}

/// Report each reference `directive` makes to an account in
/// `state.invalid_opened` (one an `open` registered under a name invalid for
/// this ledger's roots) as `E1005`, as beancount reports every account token
/// it reads. A reference to an account no `open` registered is reported by
/// [`push_unknown_account`] instead, so the two never both fire.
///
/// A posting's error is placed on the posting's own line when it has one,
/// where beancount places it; anything else is anchored to the directive.
/// Booking can split one posting into several sharing its location (a
/// reduction across lots), which report once. `open` (checked by
/// `validate_open`) and `custom` (by [`push_invalid_custom_accounts`]) are
/// not handled here.
pub fn push_invalid_opened_references(
    state: &LedgerState,
    directive: &rustledger_core::Directive,
    errors: &mut Vec<ValidationError>,
) {
    use rustledger_core::Directive;
    let date = directive.date();
    // The source location of each error pushed for a posting, in order. A
    // transaction's errors are all its postings', so they are the last ones.
    let mut located_at: Vec<(u16, rustledger_core::Span)> = Vec::new();
    let mut push = |account: &Account| -> bool {
        if !state.invalid_opened.contains(account) {
            return false;
        }
        let Some(reason) = validate_account_name(account, &state.options.account_types) else {
            return false;
        };
        errors.push(invalid_account_name_error(account, &reason, date));
        true
    };
    match directive {
        Directive::Transaction(txn) => {
            let mut reported: Vec<(u16, rustledger_core::Span)> = Vec::new();
            for posting in &txn.postings {
                let location = (posting.file_id, posting.span);
                let located = rustledger_core::is_source_file_id(posting.file_id);
                if located && reported.contains(&location) {
                    continue;
                }
                if push(&posting.account) && located {
                    reported.push(location);
                    located_at.push(location);
                }
            }
        }
        Directive::Balance(bal) => {
            push(&bal.account);
        }
        Directive::Pad(pad) => {
            push(&pad.account);
            push(&pad.source_account);
        }
        Directive::Note(note) => {
            push(&note.account);
        }
        Directive::Document(doc) => {
            push(&doc.account);
        }
        Directive::Close(close) => {
            push(&close.account);
        }
        _ => {}
    }
    // Each posting's error on the posting's own line, in the order pushed.
    let first = errors.len() - located_at.len();
    for (error, (file_id, span)) in errors[first..].iter_mut().zip(located_at) {
        error.span = Some(span);
        error.file_id = Some(file_id);
    }
}

/// Report each account-valued metadata entry in `meta` whose name is invalid
/// under this ledger's roots, through [`push_invalid_accounts`] (#2813):
/// `kk: Foo:Bar` is `Invalid account name` in beancount. Entries are visited
/// in the order written, as bean-check reports them: `Metadata` keeps
/// insertion order since #2835, so no sort is needed for a stable order.
pub fn push_invalid_meta_accounts(
    state: &LedgerState,
    meta: &rustledger_core::Metadata,
    date: NaiveDate,
    errors: &mut Vec<ValidationError>,
) {
    let accounts = meta.values().filter_map(|value| match value {
        rustledger_core::MetaValue::Account(account) => Some(account),
        _ => None,
    });
    push_invalid_accounts(state, accounts, date, errors);
}

/// Report each account among a `custom` directive's values whose name is
/// invalid under this ledger's roots, through [`push_invalid_accounts`], in
/// the order written (#2809): `custom "budget" AAssets:A ...` is `Invalid
/// account name` in beancount, as an account anywhere else is.
pub fn push_invalid_custom_accounts(
    state: &LedgerState,
    custom: &rustledger_core::Custom,
    errors: &mut Vec<ValidationError>,
) {
    let accounts = custom.values.iter().filter_map(|value| match value {
        rustledger_core::MetaValue::Account(account) => Some(account),
        _ => None,
    });
    push_invalid_accounts(state, accounts, custom.date, errors);
}

/// Validate an account name according to beancount rules.
/// Returns None if valid, or Some(reason) if invalid.
///
/// The `account_types` parameter specifies valid account type prefixes (from options
/// like `name_assets`, `name_liabilities`, etc.). Defaults are: Assets, Liabilities,
/// Equity, Income, Expenses.
///
/// The character-level rule delegates to the canonical
/// [`rustledger_parser::is_valid_account_name`]: the lexer itself, plus the
/// name check beancount's grammar applies to every account it lexed, so the
/// validator accepts only names that round-trip through the parser and that
/// beancount accepts (save the documented `\p{Lo}`/`\p{Lt}` start, #816).
/// The root-type membership check on top is ledger semantics, not lexing,
/// and stays here.
pub fn validate_account_name(account: &str, account_types: &[String]) -> Option<String> {
    if account.is_empty() {
        return Some("account name is empty".to_string());
    }

    // Check root account type (first component) — ledger semantics.
    let root = account.split(':').next()?;
    if !account_types.iter().any(|t| t == root) {
        return Some(format!(
            "account must start with one of: {}. To use a different root name, \
             rename a type via an option, e.g. `option \"name_income\" \"Revenue\"`",
            account_types.join(", ")
        ));
    }

    // Character/structure rule — the canonical parser predicate.
    if !rustledger_parser::is_valid_account_name(account) {
        return Some(format!(
            "'{account}' is not a valid account name: expected two or more \
             colon-separated components, the first after the root starting \
             with an uppercase letter, a digit or a caseless letter, and \
             containing only letters, digits, hyphens and non-ASCII characters"
        ));
    }

    None // Valid
}

#[cfg(test)]
mod tests {
    use super::validate_account_name;

    fn types() -> Vec<String> {
        ["Assets", "Liabilities", "Equity", "Income", "Expenses"]
            .iter()
            .map(ToString::to_string)
            .collect()
    }

    #[test]
    fn accepts_parser_valid_names() {
        let t = types();
        assert_eq!(validate_account_name("Assets:Cash", &t), None);
        assert_eq!(validate_account_name("Assets:2024-Bonus", &t), None);
        assert_eq!(validate_account_name("Assets:US:BofA:Checking", &t), None);
    }

    #[test]
    fn respects_renamed_roots() {
        let t = vec!["Activa".to_string(), "Revenue".to_string()];
        assert_eq!(validate_account_name("Activa:Kas", &t), None);
        assert!(validate_account_name("Assets:Cash", &t).is_some());
    }

    #[test]
    fn rejects_what_the_lexer_rejects() {
        // Pre-L4 this validator hand-implemented the character rule and
        // accepted all of these; none can round-trip through the parser.
        // The rule now IS the lexer (rustledger_parser::is_valid_account_name).
        let t = types();
        // Single component: an account is Type:Component+.
        assert!(validate_account_name("Assets", &t).is_some());
        // Non-ASCII mid-component is VALID as of #1930 — beancount accepts it,
        // and this validator's rule IS the lexer, so it follows automatically.
        // These two assertions used to require rejection; they were pinning a
        // stricter-than-beancount rule, checked against beancount before being
        // flipped.
        assert!(validate_account_name("Assets:N\u{2116}1", &t).is_none()); // №
        assert!(validate_account_name("Assets:Cash\u{1F600}", &t).is_none()); // emoji
        // Lowercase sub-component start.
        assert!(validate_account_name("Assets:cash", &t).is_some());
        // Empty / structural.
        assert!(validate_account_name("", &t).is_some());
        assert!(validate_account_name("Assets:", &t).is_some());
        assert!(validate_account_name("Assets::Cash", &t).is_some());
    }

    #[test]
    fn digit_start_root_rejected_even_if_renamed() {
        // A digit-start root can never begin an Account token, so even a
        // matching renamed type is unusable (the loader warns E7008 at the
        // option site; this is the same rule seen from the validator).
        let t = vec!["1Assets".to_string()];
        assert!(validate_account_name("1Assets:Cash", &t).is_some());
    }
}
