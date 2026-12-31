//! Conversion from `rustledger-core` types into the generated WIT types.
//!
//! The loader orchestration (`load_source`) is reused from `rustledger-ffi-wasi`,
//! but each core [`rustledger_core::Directive`] is mapped **directly** to its WIT
//! shape here (no JSON DTO middle layer). Mirrors the field mapping the former
//! JSON DTO conversion performed, emitting WIT types instead.
//!
//! Doing the conversion against core gives metadata full fidelity: a numeric
//! metadata value surfaces as the typed `meta-value::number` (the DTO path
//! stringified it to JSON, collapsing it to `meta-value::text`). The string-like
//! `MetaValue` variants (string/account/currency/tag/link/date/int) still lower
//! to `text`, matching the JSON surface; `bool`/`amount`/`none` keep their typed
//! cases. (Custom-directive arguments additionally carry their `value-type` tag
//! via the WIT `typed-value` record.)

use rustledger_core::{Directive, MetaValue, Metadata, NaiveDate};
use rustledger_ffi_wasi as ffi;
use rustledger_query::{Executor, Value, parse as parse_query};
use serde_json::Value as Json;

use crate::exports::rustledger::ledger::ledger as out;
use crate::rustledger::ledger::types as wit;

/// Core `Amount` → WIT `amount` (decimal preserved as text).
fn amount_from_core(a: &rustledger_core::Amount) -> wit::Amount {
    wit::Amount {
        number: a.number.to_string(),
        currency: a.currency.to_string(),
    }
}

/// Core `CostNumber` → WIT `cost-number` (mirrors the DTO's tagged mapping).
fn cost_number_from_core(n: rustledger_core::CostNumber) -> wit::CostNumber {
    match n {
        rustledger_core::CostNumber::PerUnit { value } => {
            wit::CostNumber::PerUnit(value.to_string())
        }
        rustledger_core::CostNumber::Total { value } => wit::CostNumber::Total(value.to_string()),
        rustledger_core::CostNumber::PerUnitFromTotal(b) => {
            wit::CostNumber::PerUnitFromTotal((b.per_unit.to_string(), b.total.to_string()))
        }
        rustledger_core::CostNumber::Compound { per_unit, total } => {
            wit::CostNumber::Compound((per_unit.to_string(), total.to_string()))
        }
    }
}

/// Core posting `CostSpec` → WIT `cost`. Every field optional (a bare `{USD}`
/// lot match carries no `number`), matching the lean `PostingCost` shape.
fn cost_from_core(c: &rustledger_core::CostSpec) -> wit::Cost {
    wit::Cost {
        number: c.number.map(cost_number_from_core),
        currency: c.currency.as_ref().map(std::string::ToString::to_string),
        date: c.date.map(|d| d.to_string()),
        label: c.label.clone(),
    }
}

/// Core `MetaValue` → WIT `meta-value`, fully typed.
///
/// `Number` becomes the typed `meta-value::number` (the fidelity fix vs the old
/// JSON DTO path, which stringified it to `text`); `bool`/`amount`/`none` keep
/// their typed cases. The string-like variants (`String`/`Account`/`Currency`/
/// `Tag`/`Link`/`Date`/`Int`) lower to `text`, matching the JSON surface
/// (`Int` is stringified, like the DTO did).
fn meta_value_from_core(v: &MetaValue) -> wit::MetaValue {
    match v {
        MetaValue::String(s) => wit::MetaValue::Text(s.clone()),
        MetaValue::Account(a) => wit::MetaValue::Text(a.to_string()),
        MetaValue::Currency(c) => wit::MetaValue::Text(c.to_string()),
        MetaValue::Tag(t) => wit::MetaValue::Text(t.to_string()),
        MetaValue::Link(l) => wit::MetaValue::Text(l.to_string()),
        MetaValue::Date(d) => wit::MetaValue::Text(d.to_string()),
        // `number`, not `text`: the return path (`json_from_meta_value` →
        // `json_to_meta_value`) restores it as a number (`MetaValue::Number`,
        // which the parser also gives `kk: 4` since #3591), so it stays a
        // number across the session/builder boundary. As `text` it came back
        // as a STRING — a session round-trip turned `precision: 4` into
        // `precision: "4"`, quoting every integer metadata value in
        // re-rendered ledger text and breaking commodity-precision handling
        // in `session.format` (#1766).
        MetaValue::Int(i) => wit::MetaValue::Number(i.to_string()),
        MetaValue::Number(n) => wit::MetaValue::Number(n.to_string()),
        MetaValue::Bool(b) => wit::MetaValue::Boolean(*b),
        MetaValue::Amount(a) => wit::MetaValue::Amount(amount_from_core(a)),
        MetaValue::None => wit::MetaValue::Null,
    }
}

/// Core metadata map → WIT `meta-entry` list, key-sorted (the source map has no
/// stable order; WIT has no map type so it is modeled as an ordered pair list).
fn meta_entries_from_core(m: &Metadata) -> Vec<(String, wit::MetaValue)> {
    let mut entries: Vec<(String, wit::MetaValue)> = m
        .iter()
        .map(|(k, v)| (k.to_string(), meta_value_from_core(v)))
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries
}

/// Build the WIT `meta` record (source location + typed user key/values).
fn meta_from_core(m: &Metadata, line: u32, filename: &str, hash: String) -> wit::Meta {
    wit::Meta {
        filename: filename.to_string(),
        lineno: line,
        hash,
        user: meta_entries_from_core(m),
    }
}

/// Core `Posting` → WIT `posting` (mirrors `directive_to_json`'s posting arm:
/// units from the complete amount, optional cost/price, flag, posting meta).
fn posting_from_core(p: &rustledger_core::Posting) -> wit::Posting {
    wit::Posting {
        account: p.account.to_string(),
        units: p
            .units
            .as_ref()
            .and_then(|u| u.as_amount())
            .map(amount_from_core),
        cost: p.cost.as_deref().map(cost_from_core),
        price: p
            .price
            .as_ref()
            .and_then(|pr| pr.amount())
            .map(amount_from_core),
        flag: p.flag.map(|c| c.to_string()),
        meta: meta_entries_from_core(&p.meta),
    }
}

/// Map a core [`Directive`] directly to its WIT shape, deriving `meta.hash` the
/// same way the DTO path did (`compute_directive_hash`). Field-for-field mirror
/// of the former JSON DTO conversion, emitting WIT types and fully-typed
/// metadata.
fn directive_from_core(d: &Directive, line: u32, filename: &str) -> wit::Directive {
    let hash = ffi::compute_directive_hash(d);
    let meta = |m: &Metadata| meta_from_core(m, line, filename, hash.clone());
    match d {
        Directive::Transaction(t) => wit::Directive::Transaction(wit::Transaction {
            date: t.date.to_string(),
            flag: t.flag.to_string(),
            payee: t.payee.as_ref().map(std::string::ToString::to_string),
            // Empty narration is omitted (the DTO maps "" → None).
            narration: if t.narration.is_empty() {
                None
            } else {
                Some(t.narration.to_string())
            },
            tags: t
                .tags()
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            links: t
                .links()
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            postings: t.postings.iter().map(|p| posting_from_core(p)).collect(),
            meta: meta(&t.meta),
        }),
        Directive::Open(o) => wit::Directive::Open(wit::OpenDir {
            date: o.date.to_string(),
            account: o.account.to_string(),
            currencies: o
                .currencies
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            booking: o.booking.as_deref().map(String::from),
            meta: meta(&o.meta),
        }),
        Directive::Close(c) => wit::Directive::Close(wit::CloseDir {
            date: c.date.to_string(),
            account: c.account.to_string(),
            meta: meta(&c.meta),
        }),
        Directive::Balance(b) => wit::Directive::Balance(wit::BalanceDir {
            date: b.date.to_string(),
            account: b.account.to_string(),
            amount: amount_from_core(&b.amount),
            tolerance: b.tolerance().map(|t| t.to_string()),
            // Filled in by `attach_balance_diffs` after validation runs (#1663);
            // `directive_from_core` has no ledger-wide context on its own.
            diff: None,
            meta: meta(&b.meta),
        }),
        Directive::Pad(p) => wit::Directive::Pad(wit::PadDir {
            date: p.date.to_string(),
            account: p.account.to_string(),
            source_account: p.source_account.to_string(),
            meta: meta(&p.meta),
        }),
        Directive::Commodity(c) => wit::Directive::Commodity(wit::CommodityDir {
            date: c.date.to_string(),
            currency: c.currency.to_string(),
            meta: meta(&c.meta),
        }),
        Directive::Price(p) => wit::Directive::Price(wit::PriceDir {
            date: p.date.to_string(),
            currency: p.currency.to_string(),
            amount: amount_from_core(&p.amount),
            meta: meta(&p.meta),
        }),
        Directive::Event(e) => wit::Directive::Event(wit::EventDir {
            date: e.date.to_string(),
            event_type: e.event_type.clone(),
            value: e.value.clone(),
            meta: meta(&e.meta),
        }),
        Directive::Note(n) => wit::Directive::Note(wit::NoteDir {
            date: n.date.to_string(),
            account: n.account.to_string(),
            comment: n.comment.clone(),
            tags: n
                .tags
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            links: n
                .links
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            meta: meta(&n.meta),
        }),
        Directive::Document(doc) => wit::Directive::Document(wit::DocumentDir {
            date: doc.date.to_string(),
            account: doc.account.to_string(),
            path: doc.path.clone(),
            tags: doc
                .tags
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            links: doc
                .links
                .iter()
                .map(std::string::ToString::to_string)
                .collect(),
            meta: meta(&doc.meta),
        }),
        Directive::Query(q) => wit::Directive::Query(wit::QueryDir {
            date: q.date.to_string(),
            name: q.name.clone(),
            query_string: q.query.clone(),
            meta: meta(&q.meta),
        }),
        Directive::Custom(c) => wit::Directive::Custom(wit::CustomDir {
            date: c.date.to_string(),
            custom_type: c.custom_type.clone(),
            // Carry the `value-type` tag (account/currency/tag/…) alongside the
            // value, which `meta-value` alone would flatten to `text`.
            values: c
                .values
                .iter()
                .map(|v| wit::TypedValue {
                    value_type: rustledger_core::meta_value_type_tag(v).to_string(),
                    value: meta_value_from_core(v),
                })
                .collect(),
            meta: meta(&c.meta),
        }),
    }
}

/// The name the loader gives source text (`ffi::helpers::load_source`), as
/// beancount's `load_string` names it, and so the file a source-text error
/// is in.
const SOURCE_NAME: &str = "<string>";

fn error(e: ffi::Error) -> wit::Error {
    wit::Error {
        message: e.message,
        code: e.code,
        filename: e.file,
        line: e.line,
        column: e.column,
        field: e.field,
        // DTO uses usize; WIT uses u32.
        entry_index: e.entry_index.map(|i| i as u32),
        severity: e.severity,
        phase: e.phase,
    }
}

/// Flatten a map into a key-sorted `list<tuple>` (WIT has no map type, so the
/// surface models maps as deterministically-ordered pair lists).
fn pairs<V>(m: std::collections::HashMap<String, V>) -> Vec<(String, V)> {
    let mut v: Vec<_> = m.into_iter().collect();
    v.sort_by(|a, b| a.0.cmp(&b.0));
    v
}

fn options(o: ffi::LedgerOptions) -> wit::LedgerOptions {
    wit::LedgerOptions {
        title: o.title,
        operating_currency: o.operating_currency,
        name_assets: o.name_assets,
        name_liabilities: o.name_liabilities,
        name_equity: o.name_equity,
        name_income: o.name_income,
        name_expenses: o.name_expenses,
        documents: o.documents,
        commodities: o.commodities,
        booking_method: o.booking_method,
        display_precision: pairs(o.display_precision),
        render_commas: o.render_commas,
        inferred_tolerance_default: pairs(o.inferred_tolerance_default),
        inferred_tolerance_multiplier: o.inferred_tolerance_multiplier,
        infer_tolerance_from_cost: o.infer_tolerance_from_cost,
        account_rounding: o.account_rounding,
        account_previous_balances: o.account_previous_balances,
        account_previous_earnings: o.account_previous_earnings,
        account_previous_conversions: o.account_previous_conversions,
        account_current_earnings: o.account_current_earnings,
        account_current_conversions: o.account_current_conversions,
        account_unrealized_gains: o.account_unrealized_gains,
        conversion_currency: o.conversion_currency,
        use_total_cost_lot_matching: o.use_total_cost_lot_matching,
    }
}

/// `ledger.load` — parse + book `source`, returning a typed load result.
///
/// `expand_pads` materializes `pad` directives into synthesized `Padding`
/// transactions (balance consumers opt in); default-off is source-faithful (#1628).
pub fn load(source: &str, filename: &str, expand_pads: bool) -> out::LoadResult {
    // A relative `document` path resolves next to `filename`, as the loader
    // resolves a file's (#3482): the entries carry the path a `load-file` of
    // that file would, and its validation (`semantic_validation_errors`)
    // looks there too.
    let dir = std::path::Path::new(filename)
        .parent()
        .filter(|d| !d.as_os_str().is_empty());
    load_result(
        ffi::helpers::load_source_in(source, dir),
        filename,
        expand_pads,
    )
}

/// Run the semantic validation session over a loaded result and return its
/// validation-phase errors. No load error stops it, as none stops the
/// validating loader `rledger check` runs: a parse error is reported and the
/// entries that did parse are validated, as `check` and bean-check validate
/// them. It used to return nothing on any parse-phase error, so one syntax
/// error hid every other finding (#2949).
///
/// Shared by `validate` and the `load`/`load_file` path so the primary load
/// surface reports balance-assertion failures (and the other Late checks) like
/// beancount's `loader.load_file` — not only `validate`. Embedders that load via
/// `load` (rustfava) would otherwise see a failing `balance` as `errors: []`
/// (#1663).
///
/// `filename` is the name the embedder gave the source, if any: a relative
/// `document` path resolves next to it, as beancount resolves it against the
/// filename handed to its parser. Without one there is nothing to resolve a
/// relative path against, so it is reported missing; the process's working
/// directory is never used (#2650).
fn semantic_validation_errors(
    loaded: &ffi::helpers::LoadResult,
    filename: Option<&str>,
) -> (Vec<ffi::Error>, Vec<rustledger_validate::BalanceActual>) {
    let today = jiff::ZonedDateTime::now().date();
    // The options `rledger check` validates with, from the ledger's own
    // (`LoadResult::validation_options`): a default set ignored
    // `tolerance_multiplier`, so a balance a pad left within the ledger's
    // tolerance was reported where `check` reports the pad unused (#2901).
    let mut validation_options = loaded.validation_options.clone();
    if let Some(dir) = filename
        .map(std::path::Path::new)
        .and_then(std::path::Path::parent)
        .filter(|d| !d.as_os_str().is_empty())
    {
        validation_options = validation_options.with_document_base(dir);
    }
    let session = rustledger_validate::ValidationSession::new(validation_options);
    // Early over the stream as written, Late (below) over the booked one, the
    // two streams the validating loader gives them: Early over the booked
    // stream saw elided amounts already filled in, so an E3002 on a
    // transaction booking still books was never reported here (#3001).
    let (mut session, mut verrs) = session.run_early_spanned(&loaded.pre_booking_directives, today);
    // A transaction booking refused is set aside as the validating loader
    // sets it aside (`Ledger::booking_refused`): Early saw it as written, Late
    // does not, and the session reports the account errors Early held for it.
    // Late over it counted its unbooked postings into the balances, so a
    // balance after a refused STRICT reduction reported a different
    // accumulated amount from `rledger check` and bean-check (#2937).
    let booked: std::borrow::Cow<'_, [rustledger_core::Spanned<Directive>]> =
        if loaded.booking_refused.is_empty() {
            std::borrow::Cow::Borrowed(&loaded.spanned_directives)
        } else {
            let mut booked = Vec::with_capacity(loaded.spanned_directives.len());
            for (index, directive) in loaded.spanned_directives.iter().enumerate() {
                if loaded.booking_refused.binary_search(&index).is_ok() {
                    session.note_refused_by_booking(directive);
                } else {
                    booked.push(directive.clone());
                }
            }
            std::borrow::Cow::Owned(booked)
        };
    let (session, late) = session.run_late_spanned(&booked, today);
    verrs.extend(late);
    // Capture the per-balance computed results (#1663) before `finalize` consumes
    // the session.
    let actuals = session.balance_actuals().to_vec();
    verrs.extend(session.finalize());
    // `load_source` already ran booking, which reports reduction failures
    // (insufficient units / no-matching-lot / ambiguous match) WITH transaction
    // context. The validation session re-derives the same failures context-free
    // (its reduce-check is a standalone-validation safety net), so a fresh error
    // here would duplicate the one already in `loaded.errors` — once with
    // context, once without (#1668). Drop a session error when a load error is
    // identical or is that message followed by booking's ` (date, "narration")`
    // suffix.
    let load_msgs: Vec<&str> = loaded.errors.iter().map(|e| e.message.as_str()).collect();
    let is_dup_of_booking = |msg: &str| {
        let with_ctx = format!("{msg} (");
        load_msgs
            .iter()
            .any(|lm| *lm == msg || lm.starts_with(&with_ctx))
    };
    let errors = verrs
        .into_iter()
        // Advisory-only diagnostics (E1004, closing an account with a
        // balance) are not reported, as `rledger check` and bean-check do not
        // report them; `rledger lint closed-nonempty` does (#2937).
        .filter(|err| !err.code.is_advisory_only())
        .filter(|err| !is_dup_of_booking(&err.message))
        .map(|err| {
            let mut e = ffi::Error::new(&err.message).validate_phase();
            // Preserve severity, like the loader path already does. Every
            // validation finding was crossing as `severity: "error"` because
            // that is `Error::new`'s default, so a WARNING flipped
            // `validate-result.valid` to false. Harmless while every validation
            // code was an error; E11001 is a warning that fires on ordinary
            // Fava-budgeted ledgers, so a host gating on `valid` would call a
            // perfectly loadable ledger broken over an extension-point
            // directive Fava itself ignores.
            if err.code.severity() == rustledger_validate::Severity::Warning {
                e.severity = "warning".to_string();
            }
            e.code = Some(err.code.code().to_string());
            // A span is a place in the source text (file id 0) only: one in a
            // plugin's directive (a placeholder id) or another file says
            // nothing about the text, and was mapped to whatever line of it
            // the offset fell on (#2935). The same file-id rule as the WASM
            // surface's `validation_error_to_wasm`
            // (`rustledger-wasm/src/helpers.rs`), which points back here;
            // change both together. The location itself is not a copy: both
            // read it from the loader's canonical, `SourceMap::locate`.
            if let Some(span) = err.span.filter(|_| err.file_id.is_none_or(|id| id == 0)) {
                // Line and column as the loader locates a finding, so as
                // `rledger check` reports them; the column was left out
                // (review of #2946, pinned by `check_parity`, whose BOM case
                // reads a column past 1).
                match loaded.source_map.locate(0, span.start()) {
                    Some(location) => {
                        e = e.with_line(location.line as u32);
                        e.column = Some(location.column as u32);
                    }
                    None => e = e.with_line(loaded.line_lookup.byte_to_line(span.start())),
                }
                e.file = Some(SOURCE_NAME.to_string());
            }
            e
        })
        .collect();
    (errors, actuals)
}

/// Attach the computed `diff` (`computed − asserted`) to each `balance`
/// directive entry from the validator's recorded results (#1663), keyed by
/// `(date, account, currency, asserted)`.
///
/// The asserted amount is part of the key because the other three do not
/// identify an assertion: a ledger may assert the same account and currency
/// twice on one date, with different amounts and so different differences.
/// Keying without it collapsed them, and one directive received the other's
/// diff (#2239; the query layer had the same bug, fixed in #2238).
///
/// The asserted number is compared as the STRING the WIT directive carries.
/// Both sides come from `Decimal::to_string()` on the same value --
/// `amount_from_core` for the directive, `BalanceActual::asserted` for the
/// validator's record -- so they agree by construction. Two assertions
/// matching on all four are the same assertion and share a difference, so
/// collapsing those is harmless.
///
/// Unlike `#balances.discrepancy`, this attaches a diff for EVERY assertion,
/// passing ones included, and the value is the RAW signed difference rather
/// than a pass/fail verdict. It is zero only on an exact match: an assertion
/// that passes *within tolerance* carries its real difference, e.g. `-0.01`
/// for `100.01` asserted against an accumulated `100.00` under a `0.05`
/// tolerance. That is this surface's contract (#1663) -- a consumer renders
/// per-assertion detail from it -- and it is why the query column, which
/// reports only failures, could not simply reuse this.
fn attach_balance_diffs(
    entries: &mut [wit::Directive],
    actuals: &[rustledger_validate::BalanceActual],
) {
    if actuals.is_empty() {
        return;
    }
    let map: std::collections::HashMap<(String, String, String, String), rustledger_core::Decimal> =
        actuals
            .iter()
            .map(|a| {
                (
                    (
                        a.date.to_string(),
                        a.account.to_string(),
                        a.currency.to_string(),
                        a.asserted.to_string(),
                    ),
                    a.diff,
                )
            })
            .collect();
    for entry in entries.iter_mut() {
        if let wit::Directive::Balance(b) = entry {
            let key = (
                b.date.clone(),
                b.account.clone(),
                b.amount.currency.clone(),
                b.amount.number.clone(),
            );
            if let Some(diff) = map.get(&key) {
                b.diff = Some(wit::Amount {
                    number: diff.to_string(),
                    currency: b.amount.currency.clone(),
                });
            }
        }
    }
}

/// Build a WIT load-result from a consumed `ffi-wasi` load result (shared by
/// `load` and `batch`). `batch` always passes `expand_pads = false` — its load
/// section is source-faithful and its queries pad-expand separately.
fn load_result(
    loaded: ffi::helpers::LoadResult,
    filename: &str,
    expand_pads: bool,
) -> out::LoadResult {
    // #1663: run semantic validation (balance assertions and the other Late
    // checks) so `load`/`load_file` report them like beancount's
    // `loader.load_file` — not only `validate`. Computed before `loaded` is
    // consumed below.
    let (validation_errs, balance_actuals) = semantic_validation_errors(&loaded, Some(filename));

    // Synthesized pad transactions have no source line (tagged 0).
    let (directives, directive_lines) = if expand_pads {
        ffi::helpers::expand_pads(
            loaded.directives,
            loaded.directive_lines,
            &0u32,
            loaded.padding,
        )
    } else {
        (loaded.directives, loaded.directive_lines)
    };
    let mut entries: Vec<wit::Directive> = directives
        .iter()
        .zip(directive_lines.iter())
        .map(|(d, &line)| directive_from_core(d, line, filename))
        .collect();
    // #1663 (Part 2): stamp each `balance` directive with `computed − asserted`.
    attach_balance_diffs(&mut entries, &balance_actuals);
    let mut errors = errors_beside_validation(loaded.errors, &loaded.error_restates_e3002);
    errors.extend(validation_errs);
    // Last, once validation has run: in `errors` an option diagnostic is a
    // parse-phase error, which would have skipped it (#2929).
    errors.extend(loaded.option_errors);
    // The source is the loader's `<string>`; its errors are in the file the
    // embedder named, as its entries are.
    for e in &mut errors {
        if e.file.as_deref() == Some(SOURCE_NAME) {
            e.file = Some(filename.to_string());
        }
    }
    out::LoadResult {
        entries,
        errors: errors.into_iter().map(error).collect(),
        options: options(loaded.options),
        plugins: loaded
            .plugins
            .into_iter()
            .map(|p| wit::Plugin {
                name: p.name,
                config: p.config,
            })
            .collect(),
        includes: loaded
            .includes
            .into_iter()
            .map(|i| wit::SourceInclude {
                path: i.path,
                lineno: i.lineno,
            })
            .collect(),
    }
}

// ---- query + validate ----

fn realized_cost(c: &rustledger_core::Cost) -> wit::Cost {
    // A booked position carries a concrete per-unit cost (mirrors #1399).
    wit::Cost {
        number: Some(wit::CostNumber::PerUnit(c.number.to_string())),
        currency: Some(c.currency.to_string()),
        date: c.date.map(|d| d.to_string()),
        label: c.label.clone(),
    }
}

fn position(p: &rustledger_core::Position) -> wit::Position {
    wit::Position {
        units: wit::Amount {
            number: p.units.number.to_string(),
            currency: p.units.currency.to_string(),
        },
        cost: p.cost.as_ref().map(realized_cost),
    }
}

/// `rustledger_query::Value` → WIT `query-value` (mirrors `value_to_json`,
/// but typed). `object`/`set` are self-referential — WIT can't type them, so
/// they fall to the `json` escape hatch via the reused `value_to_json`.
fn query_value(v: &Value) -> wit::QueryValue {
    use wit::QueryValue as Q;
    match v {
        Value::Null => Q::Null,
        Value::Boolean(b) => Q::Boolean(*b),
        Value::Integer(i) => Q::Integer(*i),
        Value::String(s) => Q::Text(s.clone()),
        Value::Date(d) => Q::Date(d.to_string()),
        Value::Number(n) => Q::Number(n.to_string()),
        Value::Amount(a) => Q::Amount(wit::Amount {
            number: a.number.to_string(),
            currency: a.currency.to_string(),
        }),
        Value::Position(p) => Q::Position(position(p)),
        // The positions the CLI prints for the same cell (#3261): same-key
        // lots netted, a lot sold down to zero dropped, in display order.
        Value::Inventory(inv) => Q::Inventory(
            rustledger_query::output_positions(inv)
                .iter()
                .map(|p| position(&p.to_position()))
                .collect(),
        ),
        // `other_accounts`, a list in bean-query, goes out as the set its
        // registry types it (#3592), as it always has. `open.currencies`, a
        // list there typed `list`, goes out in the same case, its members in
        // the order the directive declares them and its column's datatype
        // `list` (#3609).
        Value::StringSet(set) | Value::StringList(set) | Value::List(set) => {
            Q::StringSet(set.clone())
        }
        Value::Metadata(m) => Q::Metadata(
            // `Display`, matching the canonical CLI, not `Debug` (which leaked
            // the Rust wrapper, e.g. `String("foo")`).
            m.iter()
                .map(|(k, val)| (k.to_string(), format!("{val}")))
                .collect(),
        ),
        Value::Interval(iv) => Q::Interval(wit::Interval {
            years: iv.years(),
            months: iv.months(),
            days: iv.days(),
        }),
        // A per-type `meta` goes as the object it renders as, without its
        // location keys (#3517): the same `json` case and content as before.
        Value::Object(_) | Value::TableMeta(_) | Value::Set(_) => {
            Q::Json(value_to_json(v).to_string())
        }
    }
}

/// `rustledger_query::Value` → `serde_json` form, for the `object`/`set` cases
/// that WIT can't type (they are self-referential). Self-contained equivalent of
/// the former JSON DTO query-value conversion — recursion has to handle every
/// nested variant even though only `object`/`set` reach it here.
fn value_to_json(value: &Value) -> Json {
    match value {
        Value::Null => Json::Null,
        Value::Boolean(b) => Json::Bool(*b),
        Value::Integer(i) => serde_json::json!(i),
        Value::String(s) => Json::String(s.clone()),
        Value::Date(d) => Json::String(d.to_string()),
        Value::Number(d) => serde_json::json!({ "number": d.to_string() }),
        Value::Amount(a) => serde_json::json!({
            "number": a.number.to_string(),
            "currency": a.currency.to_string(),
        }),
        Value::Position(p) => position_to_json(p),
        Value::Inventory(inv) => {
            let positions: Vec<Json> = rustledger_query::output_positions(inv)
                .iter()
                .map(|p| position_to_json(&p.to_position()))
                .collect();
            serde_json::json!({ "positions": positions })
        }
        Value::StringSet(set) | Value::StringList(set) | Value::List(set) => {
            serde_json::json!(set)
        }
        Value::Object(_) | Value::TableMeta(_) => Json::Object(
            value
                .rendered_object()
                .into_iter()
                .flatten()
                .map(|(k, v)| (k.clone(), value_to_json(v)))
                .collect(),
        ),
        Value::Metadata(m) => {
            // `Display`, matching the canonical CLI, not `Debug`.
            let obj: serde_json::Map<String, Json> = m
                .iter()
                .map(|(k, v)| (k.to_string(), serde_json::json!(format!("{v}"))))
                .collect();
            Json::Object(obj)
        }
        // The `relativedelta` fields (#3602), as the CLI's JSON has them.
        Value::Interval(iv) => serde_json::json!({
            "years": iv.years(),
            "months": iv.months(),
            "days": iv.days(),
        }),
        Value::Set(set) => Json::Array(set.iter().map(value_to_json).collect()),
    }
}

/// A position's units (+ realized per-unit cost, when held at cost) as JSON.
/// Mirrors the former JSON DTO position conversion.
fn position_to_json(p: &rustledger_core::Position) -> Json {
    let mut obj = serde_json::json!({
        "units": {
            "number": p.units.number.to_string(),
            "currency": p.units.currency.to_string(),
        }
    });
    if let Some(cost) = &p.cost {
        let mut cost_obj = serde_json::json!({
            "number": { "kind": "per_unit", "value": cost.number.to_string() },
            "currency": cost.currency.to_string(),
        });
        if let Some(date) = cost.date {
            cost_obj["date"] = Json::String(date.to_string());
        }
        if let Some(label) = &cost.label {
            cost_obj["label"] = Json::String(label.clone());
        }
        obj["cost"] = cost_obj;
    }
    obj
}

/// Datatype string for a query `Value` (column-type inference). Self-contained
/// equivalent of the former JSON DTO datatype helper.
const fn value_datatype(value: &Value) -> &'static str {
    match value {
        Value::Null => "null",
        Value::Boolean(_) => "bool",
        Value::Integer(_) => "int",
        Value::String(_) => "str",
        Value::Date(_) => "date",
        Value::Number(_) => "Decimal",
        Value::Amount(_) => "Amount",
        Value::Position(_) => "Position",
        Value::Inventory(_) => "Inventory",
        Value::StringSet(_) | Value::StringList(_) | Value::Set(_) => "set",
        Value::List(_) => "list",
        Value::Object(_) | Value::TableMeta(_) => "object",
        Value::Metadata(_) => "Metadata",
        Value::Interval(_) => "Interval",
    }
}

fn simple_error(message: String) -> wit::Error {
    error(ffi::Error::new(message))
}

/// `ledger.validate` — parse + semantic validation. Mirrors the JSON-RPC
/// `handle_validate` orchestration (`load_source` + `ValidationSession`).
pub fn validate(source: &str) -> out::ValidateResult {
    let load = ffi::helpers::load_source(source);
    let (validation_errs, _actuals) = semantic_validation_errors(&load, None);
    let mut errors = errors_beside_validation(load.errors, &load.error_restates_e3002);
    errors.extend(validation_errs);
    validate_result(errors, load.option_errors)
}

/// The errors of a load that did not validate, as a surface that validates it
/// itself reports them: all but the booking failures that restate an E3002
/// its validation reports (#2998), so one cause is one error, as in
/// `rledger check`. `restates` is parallel to `errors`
/// ([`ffi::helpers::LoadResult::error_restates_e3002`]).
fn errors_beside_validation(errors: Vec<ffi::Error>, restates: &[bool]) -> Vec<ffi::Error> {
    errors
        .into_iter()
        .zip(restates.iter().copied().chain(std::iter::repeat(false)))
        .filter(|&(_, restated)| !restated)
        .map(|(error, _)| error)
        .collect()
}

/// The validate-result for a load's `errors` (its own and its validation
/// findings) and its option diagnostics, shared by `validate` and
/// `validate-file` so the two count alike.
///
/// The option diagnostics go last and are counted in neither count: they are
/// parse-phase on the wire, and `parse-error-count` counts the source's parse
/// errors (#2929). `valid` goes by severity: it was `errors.is_empty()`, so a
/// warning alone (an E7003 duplicate option, a plugin's notice) made a ledger
/// invalid that `rledger check` passes.
fn validate_result(
    mut errors: Vec<ffi::Error>,
    option_errors: Vec<ffi::Error>,
) -> out::ValidateResult {
    let parse_error_count = errors.iter().filter(|e| e.phase == "parse").count();
    let validate_error_count = errors.iter().filter(|e| e.phase == "validate").count();
    errors.extend(option_errors);
    out::ValidateResult {
        valid: !errors.iter().any(ffi::Error::is_error),
        errors: errors.into_iter().map(error).collect(),
        parse_error_count: parse_error_count as u32,
        validate_error_count: validate_error_count as u32,
    }
}

/// `query.execute` — run a BQL query against `source`.
pub fn query(source: &str, query_str: &str) -> out::QueryResult {
    query_loaded(&ffi::helpers::load_source(source), query_str)
}

/// The ledger's effective booking method from the loaded options, the
/// default BQL realizes with (#2386).
///
/// `booking_method` is the options' `booking-method`, the loader's option value, `"STRICT"` unless the file
/// set it, and every FFI load books with the STRICT `LoadOptions` default, so
/// parsing it gives the loader's `Ledger::booking_method`. An unparsable
/// value falls back to STRICT, as the loader does.
/// The accounts `FROM ... OPEN ON / CLOSE / CLEAR` summarize into (#2401,
/// #2406), resolved from the options' leaf names (#2408).
fn summary_accounts_from(o: &SummaryOptions<'_>) -> rustledger_query::executor::SummaryAccounts {
    rustledger_query::executor::SummaryAccounts {
        // The options carry LEAF names under `name_equity`, as beancount's
        // options map does (#2408); resolve them the one way the loader does.
        previous_balances: rustledger_loader::resolve_leaf_account(
            o.name_equity,
            o.previous_balances,
        ),
        previous_earnings: rustledger_loader::resolve_leaf_account(
            o.name_equity,
            o.previous_earnings,
        ),
        previous_conversions: rustledger_loader::resolve_leaf_account(
            o.name_equity,
            o.previous_conversions,
        ),
        current_earnings: rustledger_loader::resolve_leaf_account(
            o.name_equity,
            o.current_earnings,
        ),
        // Unset (a host's own options may omit it), beancount's default leaf,
        // as the loader's `Options::current_conversions_account` resolves it.
        current_conversions: rustledger_loader::resolve_leaf_account(
            o.name_equity,
            o.current_conversions
                .unwrap_or(rustledger_loader::DEFAULT_CURRENT_CONVERSIONS),
        ),
        conversion_currency: o.conversion_currency.unwrap_or("NOTHING").to_owned(),
    }
}

/// The option fields [`summary_accounts_from`] reads, borrowed from either the
/// wasi-side `LedgerOptions` or the WIT one, which carry the same names.
struct SummaryOptions<'o> {
    name_equity: &'o str,
    previous_balances: &'o str,
    previous_earnings: &'o str,
    previous_conversions: &'o str,
    current_earnings: &'o str,
    current_conversions: Option<&'o str>,
    conversion_currency: Option<&'o str>,
}

/// Borrow the summary-account fields of an options value; both
/// `LedgerOptions` types spell them identically.
macro_rules! summary_options {
    ($o:expr) => {
        SummaryOptions {
            name_equity: &$o.name_equity,
            previous_balances: &$o.account_previous_balances,
            previous_earnings: &$o.account_previous_earnings,
            previous_conversions: &$o.account_previous_conversions,
            current_earnings: &$o.account_current_earnings,
            current_conversions: $o.account_current_conversions.as_deref(),
            conversion_currency: $o.conversion_currency.as_deref(),
        }
    };
}

/// Refuse when a load error blocks queries, then run one query over the
/// pad-expanded directives (FFI's `load_source` does not pad-expand, so
/// balance-computing consumers must opt in explicitly).
///
/// The rule is the file-based surfaces' (#2861, #2882): a parse error or a
/// booking failure refuses, reporting the load's errors; any other load error,
/// a plugin's among them, is reported ahead of the rows. Before #2882 any load
/// error refused, a plugin's warning included.
fn query_loaded(loaded: &ffi::helpers::LoadResult, query_str: &str) -> out::QueryResult {
    if loaded.blocks_queries() {
        return out::QueryResult {
            columns: Vec::new(),
            rows: Vec::new(),
            errors: load_errors(loaded),
        };
    }
    let directives =
        rustledger_booking::merge_with_padding_spanned(&loaded.spanned_directives, loaded.padding);
    let memo = std::sync::OnceLock::new();
    with_load_errors(
        loaded,
        run_query(
            &directives,
            &loaded.source_map,
            loaded_query_context(loaded, &memo),
            query_str,
        ),
    )
}

/// The errors a query over `loaded` lists: the load's errors, then its option
/// diagnostics as a query lists them (#2929): a rejected `booking_method`'s
/// E7002 is the refusal that says why the query does not answer (#2911,
/// [`rustledger_loader::Ledger::query_option_errors`]).
fn load_errors(loaded: &ffi::helpers::LoadResult) -> Vec<wit::Error> {
    loaded
        .errors
        .iter()
        .chain(&loaded.query_option_errors)
        .cloned()
        .map(error)
        .collect()
}

/// `result` with `loaded`'s errors (none of which blocks queries) ahead of
/// the query's own, as a session's `query` reports them.
fn with_load_errors(
    loaded: &ffi::helpers::LoadResult,
    mut result: out::QueryResult,
) -> out::QueryResult {
    result.errors.splice(0..0, load_errors(loaded));
    result
}

/// The context of a query over a source loaded with
/// [`ffi::helpers::load_source`]: the options' classification, and
/// `#balances.discrepancy` recomputed from the source only when a query reads
/// it (#2823), so an ordinary query costs nothing extra and the load stays
/// load-only.
fn loaded_query_context<'a>(
    loaded: &'a ffi::helpers::LoadResult,
    memo: &'a std::sync::OnceLock<Vec<rustledger_loader::BalanceDiscrepancy>>,
) -> rustledger_query::executor::LedgerContext<'a> {
    rustledger_query::executor::LedgerContext {
        account_types: account_types_from(&loaded.options),
        booking_method: booking_method_from(&loaded.options.booking_method),
        summary_accounts: summary_accounts_from(&summary_options!(loaded.options)),
        balance_discrepancies: rustledger_query::executor::BalanceDiscrepancies::recomputed_from(
            &loaded.source_map,
            rustledger_loader::LoadOptions::default(),
            memo,
        ),
    }
}

/// Run one query against already-loaded, pad-expanded directives.
/// Build the config-aware account-type classifier from loaded ledger
/// options, so BQL `POSSIGN`/`ACCOUNT_SORTKEY` honor `name_*` renames the
/// way beanquery does (L5).
fn account_types_from(
    options: &rustledger_ffi_wasi::LedgerOptions,
) -> rustledger_core::AccountTypes {
    rustledger_core::AccountTypes {
        assets: options.name_assets.clone(),
        liabilities: options.name_liabilities.clone(),
        equity: options.name_equity.clone(),
        income: options.name_income.clone(),
        expenses: options.name_expenses.clone(),
    }
}

/// The ledger-wide booking method for the held options' `booking-method`,
/// resolved by the loader's one rule, [`rustledger_loader::Options::effective_booking_method`],
/// over the loader's default, rather than parsed here (#2911): the value is
/// read back through `Options::set`, so it is validated as the loader
/// validates the option.
fn booking_method_from(booking_method: &str) -> rustledger_core::BookingMethod {
    let mut options = rustledger_loader::Options::new();
    options.set("booking_method", booking_method);
    options.effective_booking_method(rustledger_loader::LoadOptions::default().booking_method)
}

/// Run one query over pad-expanded, spanned `directives` (their source
/// columns resolve from `source_map`, #2825) with the ledger's `context`,
/// through [`Executor::for_ledger`], the constructor the CLI and the WASM
/// API use too.
pub fn run_query(
    directives: &[rustledger_core::Spanned<rustledger_core::Directive>],
    source_map: &rustledger_loader::SourceMap,
    context: rustledger_query::executor::LedgerContext<'_>,
    query_str: &str,
) -> out::QueryResult {
    run_query_with_tables(directives, source_map, context, query_str, None)
}

/// [`run_query`], with the tables earlier `CREATE TABLE`s made: the query
/// sees them, and leaves behind any it creates (#2579). A `session` passes
/// its own, so a table one `query` call makes is there for the next.
fn run_query_with_tables(
    directives: &[rustledger_core::Spanned<rustledger_core::Directive>],
    source_map: &rustledger_loader::SourceMap,
    context: rustledger_query::executor::LedgerContext<'_>,
    query_str: &str,
    tables: Option<&std::cell::RefCell<rustledger_query::executor::CreatedTables>>,
) -> out::QueryResult {
    let parsed = match parse_query(query_str) {
        Ok(q) => q,
        Err(e) => {
            return out::QueryResult {
                columns: vec![],
                rows: vec![],
                errors: vec![simple_error(e.to_string())],
            };
        }
    };
    let mut executor = Executor::for_ledger(directives, source_map, context);
    if let Some(tables) = tables {
        executor.set_created_tables(tables.take());
    }
    let executed = executor.execute(&parsed);
    // Back to the session whatever the query did: a failed query leaves
    // the tables as they were.
    if let Some(tables) = tables {
        tables.replace(executor.take_created_tables());
    }
    match executed {
        Ok(result) => {
            // Infer each column's datatype from its first NON-NULL value.
            // First-row-only inference declared "null" for columns whose
            // first row happened to be NULL, and baked in whichever shape row
            // one carried for expressions that were type-unstable across rows
            // (#1701) — the host trusts this declaration when deserializing
            // every row.
            let columns = if result.rows.is_empty() {
                result
                    .columns
                    .iter()
                    .map(|name| wit::ColumnInfo {
                        name: name.clone(),
                        datatype: "str".to_string(),
                    })
                    .collect()
            } else {
                result
                    .columns
                    .iter()
                    .enumerate()
                    .map(|(i, name)| {
                        let datatype = result
                            .rows
                            .iter()
                            .map(|row| &row[i])
                            .find(|v| !matches!(v, Value::Null))
                            .map_or("null", value_datatype);
                        wit::ColumnInfo {
                            name: name.clone(),
                            datatype: datatype.to_string(),
                        }
                    })
                    .collect()
            };
            let rows = result
                .rows
                .iter()
                .map(|row| row.iter().map(query_value).collect())
                .collect();
            out::QueryResult {
                columns,
                rows,
                errors: vec![],
            }
        }
        Err(e) => out::QueryResult {
            columns: vec![],
            rows: vec![],
            errors: vec![simple_error(format!("Query error: {e}"))],
        },
    }
}

/// The error every query of a refused [`batch`] reports first. When a load
/// error caused the refusal, it is in the batch's `load`. When a rejected
/// `booking_method` whose booking differs from the request caused it (#2911),
/// the batch's `load` lists that option's plain E7002 among its option
/// diagnostics (#2929), and the refusal, which says why no query answers,
/// follows this error in each query's own errors.
const BATCH_REFUSED: &str = "Cannot execute query: a parse or booking error leaves the ledger incomplete, or a rejected booking_method books a method other than the one the ledger asks for; see the load errors and the errors that follow";

/// `query.batch`: load `source` once, then run several queries against it,
/// by [`query`]'s rule (#2882): when a load error blocks queries (a parse
/// error, a booking failure), every query refuses with the one error naming
/// that; otherwise pads are expanded once for all queries, and each result
/// reports the load's errors ahead of its own, as [`query`] does (the
/// semantic validation errors the batch's `load` lists are not among them).
///
/// Before #2882 any load error refused, a plugin's warning included, with
/// `Cannot execute query: parse errors exist` whatever the cause.
pub fn batch(source: &str, queries: &[String]) -> out::BatchResult {
    let loaded = ffi::helpers::load_source(source);
    let query_results: Vec<out::QueryResult> = if loaded.blocks_queries() {
        queries
            .iter()
            .map(|_| out::QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
                // The refusal names itself; the cause is in the load, or,
                // for a rejected `booking_method`, follows it here (#2911):
                // the load lists only that option's plain E7002.
                errors: std::iter::once(simple_error(BATCH_REFUSED.to_string()))
                    .chain(loaded.query_refusal.iter().cloned().map(error))
                    .collect(),
            })
            .collect()
    } else {
        let directives = rustledger_booking::merge_with_padding_spanned(
            &loaded.spanned_directives,
            loaded.padding,
        );
        // One memo for the batch: discrepancies are recomputed at most once,
        // by the first query that reads them (#2823).
        let memo = std::sync::OnceLock::new();
        queries
            .iter()
            .map(|q| {
                with_load_errors(
                    &loaded,
                    run_query(
                        &directives,
                        &loaded.source_map,
                        loaded_query_context(&loaded, &memo),
                        q,
                    ),
                )
            })
            .collect()
    };
    // One name for the source across the batch: its entries and load errors
    // are `<stdin>`, so its query errors are too, not the loader's `<string>`.
    let queries = query_results
        .into_iter()
        .map(|mut r| {
            r.errors = named_source(r.errors, STDIN_NAME);
            r
        })
        .collect();
    out::BatchResult {
        load: load_result(loaded, STDIN_NAME, false),
        queries,
    }
}

/// The name a source-text surface with no name from the embedder gives its
/// entries (`batch`, a session from source).
const STDIN_NAME: &str = "<stdin>";

/// `errors` with the loader's name for the source text ([`SOURCE_NAME`])
/// replaced by `name`, the one the surface gives its entries, so an error
/// and the entry it is about name one file.
fn named_source(errors: Vec<wit::Error>, name: &str) -> Vec<wit::Error> {
    errors
        .into_iter()
        .map(|mut e| {
            if e.filename.as_deref() == Some(SOURCE_NAME) {
                e.filename = Some(name.to_string());
            }
            e
        })
        .collect()
}

// ---- file variants ----

fn read_file(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("Failed to read file '{path}': {e}"))
}

/// `ledger.loadFile` — load from a path, resolving `include` directives, with
/// a post-booking plugin pass.
///
/// Includes are confined to the entry file's directory tree by default;
/// `allow_unrestricted_includes == true` lifts that path-traversal protection
/// (so the safe state is the `false`/zero default). The flag is negated into
/// the loader's `path_security` at the boundary.
/// A filesystem that reads from the WASI-preopened disk but delegates GPG
/// decryption to the **host** via the `host.decrypt` import.
///
/// A WASI guest can neither spawn `gpg` nor reach the user's keyring, so
/// `.gpg`/`.asc` inputs can't be decrypted in the sandbox. The embedder (which
/// runs natively and holds that authority) satisfies the import — the
/// capability-passing pattern the WASI/component model is built around (#1667).
#[derive(Debug)]
struct HostDecryptFs(rustledger_loader::DiskFileSystem);

impl rustledger_loader::FileSystem for HostDecryptFs {
    fn read(
        &self,
        path: &std::path::Path,
    ) -> Result<rustledger_loader::SourceText, rustledger_loader::LoadError> {
        self.0.read(path)
    }

    fn exists(&self, path: &std::path::Path) -> bool {
        self.0.exists(path)
    }

    fn dir_exists(&self, path: &std::path::Path) -> bool {
        self.0.dir_exists(path)
    }

    fn is_encrypted(&self, path: &std::path::Path) -> bool {
        self.0.is_encrypted(path)
    }

    fn normalize(&self, path: &std::path::Path) -> std::path::PathBuf {
        self.0.normalize(path)
    }

    fn normalize_lexical(&self, path: &std::path::Path) -> std::path::PathBuf {
        self.0.normalize_lexical(path)
    }

    fn supports_parallel_read(&self) -> bool {
        self.0.supports_parallel_read()
    }

    fn glob(&self, pattern: &str) -> Result<Vec<std::path::PathBuf>, String> {
        self.0.glob(pattern)
    }

    fn decrypt(
        &self,
        path: &std::path::Path,
    ) -> Result<rustledger_loader::SourceText, rustledger_loader::LoadError> {
        // Read the ciphertext from the sandbox, then hand it to the host to
        // decrypt with its keyring (the guest cannot) — #1667.
        let ciphertext =
            std::fs::read(path).map_err(|e| rustledger_loader::LoadError::Decryption {
                path: path.to_path_buf(),
                message: format!("failed to read encrypted file: {e}"),
            })?;
        let plaintext =
            crate::rustledger::ledger::host::decrypt(&ciphertext).map_err(|message| {
                rustledger_loader::LoadError::Decryption {
                    path: path.to_path_buf(),
                    message,
                }
            })?;
        Ok(plaintext.into())
    }
}

pub fn load_file(
    path: &str,
    allow_unrestricted_includes: bool,
    plugins: &[String],
    expand_pads: bool,
) -> out::LoadResult {
    // The loader takes `path_security` (true = confine includes); the WIT flag
    // is inverted so the safe state is the `false`/zero default.
    let path_security = !allow_unrestricted_includes;
    // Inject a filesystem that routes GPG decryption to the `host.decrypt`
    // import — the sandbox can't run gpg or read the keyring (#1667).
    let fs = Box::new(HostDecryptFs(rustledger_loader::DiskFileSystem));
    // Validated as `rledger check` validates it, the findings at their own
    // file and line: `load-file` reported none at all (#2935).
    match ffi::helpers::load_file_with_fs(std::path::Path::new(path), path_security, Some(fs), true)
    {
        Ok(fl) => {
            // Only the load's own errors gate the host's plugins, and by
            // severity (`apply_plugins`): neither a validation finding nor an
            // option diagnostic leaves the directives unsound (#2929).
            let mut errors = fl.errors;
            let opts = fl.options;
            let padding = fl.padding;
            let plugin_dtos = fl.plugins;
            let loaded_files = fl.loaded_files;
            // Run requested plugins via the same helper the JSON-RPC handler uses.
            let plugin_names: Vec<&str> = plugins.iter().map(String::as_str).collect();
            let (directives, directive_lines, directive_files) = ffi::helpers::apply_plugins(
                &plugin_names,
                fl.directives,
                fl.directive_lines,
                fl.directive_files,
                &mut errors,
                &opts,
                &fl.source_map,
            );
            // The findings validate the ledger as written: the host's plugins
            // run after the pipeline, where `rledger check --plugin` runs its
            // inside. Then the option diagnostics, last (#2929).
            errors.extend(fl.validation_errors);
            errors.extend(fl.option_errors);
            // Opt-in pad expansion for balance consumers (#1628); synthesized
            // transactions have no source location.
            let (directives, directive_lines, directive_files) = if expand_pads {
                let tags: Vec<(u32, String)> =
                    directive_lines.into_iter().zip(directive_files).collect();
                let (directives, tags) = ffi::helpers::expand_pads(
                    directives,
                    tags,
                    &(0u32, "<synthesized>".to_string()),
                    padding,
                );
                let (lines, files): (Vec<u32>, Vec<String>) = tags.into_iter().unzip();
                (directives, lines, files)
            } else {
                (directives, directive_lines, directive_files)
            };
            let entries = directives
                .iter()
                .enumerate()
                .map(|(i, d)| {
                    let line = directive_lines.get(i).copied().unwrap_or(0);
                    let file = directive_files.get(i).map_or("<unknown>", String::as_str);
                    directive_from_core(d, line, file)
                })
                .collect();
            out::LoadResult {
                entries,
                errors: errors.into_iter().map(error).collect(),
                options: options(opts),
                plugins: plugin_dtos
                    .into_iter()
                    .map(|p| wit::Plugin {
                        name: p.name,
                        config: p.config,
                    })
                    .collect(),
                // File load reports the resolved file set (no per-include line),
                // carried in `includes` with lineno 0.
                includes: loaded_files
                    .into_iter()
                    .map(|p| wit::SourceInclude { path: p, lineno: 0 })
                    .collect(),
            }
        }
        Err(e) => out::LoadResult {
            entries: vec![],
            errors: vec![simple_error(e)],
            options: options(ffi::LedgerOptions::default()),
            plugins: vec![],
            includes: vec![],
        },
    }
}

/// Validate the ledger at `path` as `rledger check` does.
///
/// It is loaded as a file, its includes resolved (confined to the ledger's
/// tree, as `load-file` and `query-file` confine them by default), and
/// validated by the canonical pipeline, so every finding is reported at its
/// own file and line (#2935). It used to read the text and validate it as one
/// source, with no include resolution, so a ledger split across files was
/// validated without most of its directives. A load failure becomes an
/// invalid result carrying it.
pub fn validate_file(path: &str) -> out::ValidateResult {
    let fs = Box::new(HostDecryptFs(rustledger_loader::DiskFileSystem));
    match ffi::helpers::load_file_with_fs(std::path::Path::new(path), true, Some(fs), true) {
        Ok(fl) => {
            let mut errors = fl.errors;
            errors.extend(fl.validation_errors);
            validate_result(errors, fl.option_errors)
        }
        Err(e) => out::ValidateResult {
            valid: false,
            errors: vec![simple_error(e)],
            parse_error_count: 0,
            validate_error_count: 0,
        },
    }
}

/// Run a single BQL query against the ledger at `path`.
///
/// It is loaded as a file, as a `SessionState::from_file` with no extra
/// plugins loads it: its includes resolve (confined to the ledger's tree, as
/// `load-file` confines them by default) and the source columns name the real
/// files, as bean-query's do (#2825). It used to read the text and query it
/// as an unnamed source, with no include resolution. A load failure becomes an
/// errored result.
pub fn query_file(path: &str, query_str: &str) -> out::QueryResult {
    SessionState::from_file(path, false, &[]).query(query_str)
}

/// Run several BQL queries against the ledger at `path`, loading it once as
/// a file, as [`query_file`] does (#2825). The discrepancies a query reads
/// are computed once for the batch.
pub fn batch_file(path: &str, queries: &[String]) -> out::BatchResult {
    let session = SessionState::from_file(path, false, &[]);
    let queries = queries.iter().map(|q| session.query(q)).collect();
    out::BatchResult {
        load: session.info(),
        queries,
    }
}

// ---- builder: WIT input -> core directive (reverse of the output path) ----

fn json_from_meta_value(v: &wit::MetaValue) -> Json {
    match v {
        wit::MetaValue::Text(s) => Json::String(s.clone()),
        // A numeric string round-trips to MetaValue::Number via json_to_meta_value.
        wit::MetaValue::Number(s) => {
            serde_json::from_str(s).unwrap_or_else(|_| Json::String(s.clone()))
        }
        wit::MetaValue::Boolean(b) => Json::Bool(*b),
        wit::MetaValue::Amount(a) => {
            serde_json::json!({"number": a.number, "currency": a.currency})
        }
        wit::MetaValue::Null => Json::Null,
    }
}

fn input_meta(entries: &[(String, wit::MetaValue)]) -> std::collections::HashMap<String, Json> {
    entries
        .iter()
        .map(|(k, v)| (k.clone(), json_from_meta_value(v)))
        .collect()
}

fn input_amount(a: &wit::Amount) -> ffi::InputAmount {
    ffi::InputAmount {
        number: a.number.clone(),
        currency: a.currency.clone(),
    }
}

fn input_cost_number(n: &wit::CostNumber) -> ffi::InputCostNumber {
    match n {
        wit::CostNumber::PerUnit(v) => ffi::InputCostNumber::PerUnit { value: v.clone() },
        wit::CostNumber::Total(v) => ffi::InputCostNumber::Total { value: v.clone() },
        wit::CostNumber::PerUnitFromTotal((per_unit, total)) => {
            ffi::InputCostNumber::PerUnitFromTotal {
                per_unit: per_unit.clone(),
                total: total.clone(),
            }
        }
        wit::CostNumber::Compound((per_unit, total)) => ffi::InputCostNumber::Compound {
            per_unit: per_unit.clone(),
            total: total.clone(),
        },
    }
}

fn input_cost(c: &wit::InputCost) -> ffi::InputCost {
    ffi::InputCost {
        number: c.number.as_ref().map(input_cost_number),
        currency: c.currency.clone(),
        date: c.date.clone(),
        label: c.label.clone(),
        merge: c.merge,
    }
}

fn input_posting(p: &wit::InputPosting) -> ffi::InputPosting {
    ffi::InputPosting {
        account: p.account.clone(),
        units: p.units.as_ref().map(input_amount),
        cost: p.cost.as_ref().map(input_cost),
        price: p.price.as_ref().map(input_amount),
        meta: input_meta(&p.meta),
    }
}

fn input_entry(d: &wit::InputDirective) -> ffi::InputEntry {
    use ffi::InputEntry as E;
    use wit::InputDirective as I;
    match d {
        I::Transaction(t) => E::Transaction {
            date: t.date.clone(),
            flag: t.flag.clone(),
            payee: t.payee.clone(),
            narration: t.narration.clone(),
            tags: t.tags.clone(),
            links: t.links.clone(),
            postings: t.postings.iter().map(input_posting).collect(),
            meta: input_meta(&t.meta),
        },
        I::Open(o) => E::Open {
            date: o.date.clone(),
            account: o.account.clone(),
            currencies: o.currencies.clone(),
            booking: o.booking.clone(),
            meta: input_meta(&o.meta),
        },
        I::Close(c) => E::Close {
            date: c.date.clone(),
            account: c.account.clone(),
            meta: input_meta(&c.meta),
        },
        I::Balance(b) => E::Balance {
            date: b.date.clone(),
            account: b.account.clone(),
            amount: input_amount(&b.amount),
            meta: input_meta(&b.meta),
        },
        I::Pad(p) => E::Pad {
            date: p.date.clone(),
            account: p.account.clone(),
            source_account: p.source_account.clone(),
            meta: input_meta(&p.meta),
        },
        I::Commodity(c) => E::Commodity {
            date: c.date.clone(),
            currency: c.currency.clone(),
            meta: input_meta(&c.meta),
        },
        I::Price(p) => E::Price {
            date: p.date.clone(),
            currency: p.currency.clone(),
            amount: input_amount(&p.amount),
            meta: input_meta(&p.meta),
        },
        I::Event(e) => E::Event {
            date: e.date.clone(),
            event_type: e.event_type.clone(),
            value: e.value.clone(),
            meta: input_meta(&e.meta),
        },
        I::Note(n) => E::Note {
            date: n.date.clone(),
            account: n.account.clone(),
            comment: n.comment.clone(),
            tags: n.tags.clone(),
            links: n.links.clone(),
            meta: input_meta(&n.meta),
        },
        I::Document(doc) => E::Document {
            date: doc.date.clone(),
            account: doc.account.clone(),
            path: doc.path.clone(),
            tags: doc.tags.clone(),
            links: doc.links.clone(),
            meta: input_meta(&doc.meta),
        },
        I::Query(q) => E::Query {
            date: q.date.clone(),
            name: q.name.clone(),
            query_string: q.query_string.clone(),
            meta: input_meta(&q.meta),
        },
        I::Custom(c) => E::Custom {
            date: c.date.clone(),
            custom_type: c.custom_type.clone(),
            values: c.values.iter().map(json_from_meta_value).collect(),
            meta: input_meta(&c.meta),
        },
    }
}

/// `entry.create` — build one directive from typed input.
///
/// `stated_totals` is the ledger's `use_total_cost_lot_matching` (WIT 5.0.0):
/// a booked cost whose total is the one the author stated converts only with
/// it ([`ffi::input_entry_to_directive_with`]).
pub fn create(entry: &wit::InputDirective, stated_totals: bool) -> Result<wit::Directive, String> {
    let core = ffi::input_entry_to_directive_with(&input_entry(entry), stated_totals)?;
    Ok(directive_from_core(&core, 0, "<created>"))
}

/// `entry.createBatch` — all-or-nothing (first failure fails the call).
pub fn create_batch(
    entries: &[wit::InputDirective],
    stated_totals: bool,
) -> Result<Vec<wit::Directive>, String> {
    entries.iter().map(|e| create(e, stated_totals)).collect()
}

fn directive_date(d: &wit::Directive) -> &str {
    use wit::Directive as D;
    match d {
        D::Transaction(t) => &t.date,
        D::Open(o) => &o.date,
        D::Close(c) => &c.date,
        D::Balance(b) => &b.date,
        D::Pad(p) => &p.date,
        D::Commodity(c) => &c.date,
        D::Price(p) => &p.date,
        D::Event(e) => &e.date,
        D::Note(n) => &n.date,
        D::Document(doc) => &doc.date,
        D::Query(q) => &q.date,
        D::Custom(c) => &c.date,
    }
}

/// `entry.filter` — filter directives by date range, matching the JSON-RPC
/// `filter_entries`: `commodity` is always dropped, `open` is kept while still
/// active (`date < end`), `close` is kept from `begin` on (`date >= begin`),
/// and everything else is kept within `[begin, end)`. Entries with an absent or
/// unparsable date are dropped. Unparsable bounds return the input unchanged
/// (the WIT signature has no error channel).
pub fn filter(entries: Vec<wit::Directive>, begin: &str, end: &str) -> Vec<wit::Directive> {
    let (Ok(begin), Ok(end)) = (
        begin.parse::<rustledger_core::NaiveDate>(),
        end.parse::<rustledger_core::NaiveDate>(),
    ) else {
        return entries;
    };
    entries
        .into_iter()
        .filter(|d| {
            let Ok(date) = directive_date(d).parse::<rustledger_core::NaiveDate>() else {
                return false;
            };
            match d {
                wit::Directive::Commodity(_) => false,
                wit::Directive::Open(_) => date < end,
                wit::Directive::Close(_) => date >= begin,
                _ => date >= begin && date < end,
            }
        })
        .collect()
}

// ---- util ----

use crate::exports::rustledger::ledger::util as out_util;

/// `util.types` — static type metadata about this build.
pub fn types_info() -> out_util::TypesInfo {
    let strs = |xs: &[&str]| xs.iter().map(|s| (*s).to_string()).collect();
    out_util::TypesInfo {
        all_directives: strs(&[
            "transaction",
            "balance",
            "open",
            "close",
            "commodity",
            "pad",
            "event",
            "note",
            "document",
            "price",
            "query",
            "custom",
        ]),
        booking_methods: strs(&[
            "STRICT",
            "STRICT_WITH_SIZE",
            "NONE",
            "AVERAGE",
            "FIFO",
            "LIFO",
            "HIFO",
        ]),
        missing: out_util::MissingSentinel {
            description: "Represents a missing/interpolated amount in a posting".to_string(),
            json_representation: "null or {currency_only: string}".to_string(),
        },
        account_types: strs(&ffi::helpers::ACCOUNT_TYPES),
    }
}

/// `util.isEncrypted` — true for `.gpg` / `.asc` files (by extension).
#[must_use]
pub fn is_encrypted(path: &str) -> bool {
    std::path::Path::new(path)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("gpg") || ext.eq_ignore_ascii_case("asc"))
}

/// `util.getAccountType` — the (lowercased) type root of an account name.
#[must_use]
pub fn get_account_type(account: &str) -> String {
    ffi::helpers::account_type(account).to_string()
}

// ---- format ----

/// `format.source` — canonically reformat beancount source (best-effort; parse
/// errors don't abort, since the WIT signature has no error channel).
#[must_use]
pub fn format_source(source: &str) -> String {
    let parsed = rustledger_parser::parse(source);
    rustledger_parser::format::format_source_with_parsed(&parsed, source)
}

/// `format.file` — reformat the file at `path`. On read error the message is
/// returned as the body (the WIT signature has no error channel).
#[must_use]
pub fn format_file(path: &str) -> String {
    match read_file(path) {
        Ok(src) => format_source(&src),
        Err(e) => e,
    }
}

fn format_directives(dirs: &[rustledger_core::Directive]) -> Result<String, String> {
    let config = rustledger_core::format::FormatConfig::default();
    rustledger_parser::format::canonicalize_directives(dirs.iter(), &config)
        .map_err(|e| e.to_string())
}

/// `format.entry` — render one constructed directive to canonical text.
/// `stated_totals` as on [`create`].
pub fn format_entry(entry: &wit::InputDirective, stated_totals: bool) -> Result<String, String> {
    let dir = ffi::input_entry_to_directive_with(&input_entry(entry), stated_totals)?;
    format_directives(std::slice::from_ref(&dir))
}

/// `format.entries` — render constructed directives to canonical text.
/// `stated_totals` as on [`create`].
pub fn format_entries(
    entries: &[wit::InputDirective],
    stated_totals: bool,
) -> Result<String, String> {
    let mut dirs = Vec::with_capacity(entries.len());
    for e in entries {
        dirs.push(ffi::input_entry_to_directive_with(
            &input_entry(e),
            stated_totals,
        )?);
    }
    format_directives(&dirs)
}

/// Render LOADED directives to canonical beancount text (3.6.0). The
/// loaded->input down-conversion is the same one `session.from-entries` and
/// `builder.query-entries` use, so an entry that round-trips there renders
/// here. `stated_totals` as on [`create`].
pub fn format_loaded(entries: &[wit::Directive], stated_totals: bool) -> Result<String, String> {
    let mut dirs = Vec::with_capacity(entries.len());
    for e in entries {
        dirs.push(loaded_to_core(e, stated_totals)?);
    }
    format_directives(&dirs)
}

/// A loaded WIT `directive` back to a core one: the one ingress every surface
/// that takes loaded directives back shares (`format-loaded`, `clamp`,
/// `query-entries`, a session from entries, `dedup`).
///
/// `stated_totals` is the ledger's `use_total_cost_lot_matching` (WIT 5.0.0):
/// with it, a sale's `per-unit-from-total` cost whose total is the one the
/// author stated (beancount#1055) converts, as the loader converts it for
/// that ledger's plugins; without it the cost check is the strict one, as on
/// every ledger without the option.
fn loaded_to_core(
    d: &wit::Directive,
    stated_totals: bool,
) -> Result<rustledger_core::Directive, String> {
    ffi::input_entry_to_directive_with(&loaded_directive_to_input(d), stated_totals)
}

// ---- builder: clamp (WIT loaded directives -> core -> ops::clamp -> WIT) ----

fn loaded_meta(m: &wit::Meta) -> std::collections::HashMap<String, Json> {
    // Drop source location (filename/lineno/hash); keep user key/values. The
    // user pairs have the same shape as an input entry's meta.
    input_meta(&m.user)
}

fn loaded_cost_to_input(c: &wit::Cost) -> ffi::InputCost {
    ffi::InputCost {
        number: c.number.as_ref().map(input_cost_number),
        currency: c.currency.clone(),
        date: c.date.clone(),
        label: c.label.clone(),
        merge: false,
    }
}

fn loaded_posting_to_input(p: &wit::Posting) -> ffi::InputPosting {
    ffi::InputPosting {
        account: p.account.clone(),
        units: p.units.as_ref().map(input_amount),
        cost: p.cost.as_ref().map(loaded_cost_to_input),
        price: p.price.as_ref().map(input_amount),
        meta: input_meta(&p.meta),
    }
}

/// A loaded WIT `directive` -> `InputEntry`, so it can be reconstructed into a
/// core `Directive` via `input_entry_to_directive` (dropping the source-location
/// metadata, which is re-derived on output).
fn loaded_directive_to_input(d: &wit::Directive) -> ffi::InputEntry {
    use ffi::InputEntry as E;
    use wit::Directive as D;
    match d {
        D::Transaction(t) => E::Transaction {
            date: t.date.clone(),
            flag: t.flag.clone(),
            payee: t.payee.clone(),
            narration: t.narration.clone(),
            tags: t.tags.clone(),
            links: t.links.clone(),
            postings: t.postings.iter().map(loaded_posting_to_input).collect(),
            meta: loaded_meta(&t.meta),
        },
        D::Open(o) => E::Open {
            date: o.date.clone(),
            account: o.account.clone(),
            currencies: o.currencies.clone(),
            booking: o.booking.clone(),
            meta: loaded_meta(&o.meta),
        },
        D::Close(c) => E::Close {
            date: c.date.clone(),
            account: c.account.clone(),
            meta: loaded_meta(&c.meta),
        },
        D::Balance(b) => E::Balance {
            date: b.date.clone(),
            account: b.account.clone(),
            amount: input_amount(&b.amount),
            meta: loaded_meta(&b.meta),
        },
        D::Pad(p) => E::Pad {
            date: p.date.clone(),
            account: p.account.clone(),
            source_account: p.source_account.clone(),
            meta: loaded_meta(&p.meta),
        },
        D::Commodity(c) => E::Commodity {
            date: c.date.clone(),
            currency: c.currency.clone(),
            meta: loaded_meta(&c.meta),
        },
        D::Price(p) => E::Price {
            date: p.date.clone(),
            currency: p.currency.clone(),
            amount: input_amount(&p.amount),
            meta: loaded_meta(&p.meta),
        },
        D::Event(e) => E::Event {
            date: e.date.clone(),
            event_type: e.event_type.clone(),
            value: e.value.clone(),
            meta: loaded_meta(&e.meta),
        },
        D::Note(n) => E::Note {
            date: n.date.clone(),
            account: n.account.clone(),
            comment: n.comment.clone(),
            tags: n.tags.clone(),
            links: n.links.clone(),
            meta: loaded_meta(&n.meta),
        },
        D::Document(doc) => E::Document {
            date: doc.date.clone(),
            account: doc.account.clone(),
            path: doc.path.clone(),
            tags: doc.tags.clone(),
            links: doc.links.clone(),
            meta: loaded_meta(&doc.meta),
        },
        D::Query(q) => E::Query {
            date: q.date.clone(),
            name: q.name.clone(),
            query_string: q.query_string.clone(),
            meta: loaded_meta(&q.meta),
        },
        D::Custom(c) => E::Custom {
            date: c.date.clone(),
            custom_type: c.custom_type.clone(),
            // `values` are now `typed-value`; the input DTO re-derives the type
            // from the value, so unwrap to the inner `meta-value`.
            values: c
                .values
                .iter()
                .map(|tv| json_from_meta_value(&tv.value))
                .collect(),
            meta: loaded_meta(&c.meta),
        },
    }
}

/// `entry.clamp` — clamp loaded directives to `[begin, end)` via the typed
/// [`rustledger_ops::clamp::clamp_indexed`].
///
/// In-window entries and carried-forward prices are handed back as their
/// **original** WIT directive (full fidelity + provenance) via the source index;
/// only the synthesized opening-balance / earnings summaries and the
/// conversions entry are built fresh (with the `<clamped>` sentinel). This matches `SessionState::clamp` so the
/// stateless and session clamp paths produce the same result — the divergence
/// that the JSON `clamp_entries` workaround left open (#1425).
///
/// `stated_totals` as on [`create`]: off, an entry carrying a stated-total
/// cost fails conversion and is dropped like any other.
pub fn clamp(
    entries: Vec<wit::Directive>,
    begin: &str,
    end: &str,
    stated_totals: bool,
) -> Vec<wit::Directive> {
    let (Ok(begin_date), Ok(end_date)) = (
        begin.parse::<rustledger_core::NaiveDate>(),
        end.parse::<rustledger_core::NaiveDate>(),
    ) else {
        // Unparsable bounds: return the input unchanged (no error channel).
        return entries;
    };

    // Convert inputs to core directives, remembering each one's position in
    // `entries` so a `clamp_indexed` source index can map an output back to the
    // exact original WIT directive. These are already-loaded WIT directives, so
    // conversion normally succeeds — with one known exception since the
    // account-name ingress gate: a held directive whose account is not a
    // lexable account name (possible via plugin-synthesized or
    // embedder-constructed directives; parser-produced accounts always
    // re-lex) now FAILS conversion and is dropped from the result. This
    // surface returns `Vec<wit::Directive>` with no error channel (matching
    // the unparsable-bounds early return above), so the drop is silent —
    // acceptable because such a directive could never round-trip through
    // text anyway; if that trade stops being acceptable, add a warnings
    // channel to the WIT signature. `orig_index` keeps the surviving cores
    // aligned to their WIT source.
    let mut core: Vec<rustledger_core::Directive> = Vec::with_capacity(entries.len());
    let mut orig_index: Vec<usize> = Vec::with_capacity(entries.len());
    for (i, d) in entries.iter().enumerate() {
        if let Ok(c) = loaded_to_core(d, stated_totals) {
            core.push(c);
            orig_index.push(i);
        }
    }

    // A bare directive list carries no ledger options, so classification and
    // the synthesized-summary account names fall back to beancount defaults
    // (#1806). The session's `clamp` uses the held options instead.
    // On overflow the opening-balance summary cannot be computed. The WIT
    // signature has no error channel (`clamp` returns a bare
    // `list<directive>`), so we hand back the input UNCLAMPED rather than emit a summary
    // built from a clamped total — the caller then sees real directives, never
    // a fabricated opening balance (#1863). Surfacing this as a typed error
    // needs a WIT contract change; tracked as follow-up.
    let Ok(clamped) = rustledger_ops::clamp::clamp_indexed(
        &core,
        begin_date,
        end_date,
        &rustledger_ops::clamp::ClampAccounts::default(),
    ) else {
        return entries;
    };
    clamped
        .into_iter()
        .map(|(d, src)| match src.and_then(|j| orig_index.get(j)) {
            // Pass-through: hand back the original WIT directive untouched.
            Some(&i) => entries[i].clone(),
            // Synthesized summary: build from core with the `<clamped>` source.
            None => directive_from_core(&d, 0, "<clamped>"),
        })
        .collect()
}

/// Run a BQL query against an already-loaded directive set (#1423).
/// The typed counterpart to `filter`/`clamp`: converts the WIT directives to
/// core, expands pads (as the source-based query does), then runs the query —
/// so the embedder queries the directives it holds with no re-parse/re-render.
///
/// Like `clamp`, a held directive that fails conversion is silently dropped
/// (`filter_map(..ok())`) — since the account-name ingress gate this includes
/// directives with un-lexable account names; see the note in [`clamp`].
///
/// `stated_totals` as on [`clamp`].
pub fn query_entries(
    entries: &[wit::Directive],
    query_str: &str,
    stated_totals: bool,
) -> out::QueryResult {
    // Entries the host hands in carry no source, so their source columns
    // read NULL, and with no source to validate there are no discrepancies.
    let spanned: Vec<_> = entries
        .iter()
        .filter_map(|d| loaded_to_core(d, stated_totals).ok())
        .map(rustledger_core::Spanned::synthesized)
        .collect();
    // The `query-entries` WIT contract carries no ledger options, so the
    // padding is the default mode's, measured at beancount's default
    // tolerance multiplier ([`rustledger_booking::Padding::DEFAULT`]), and
    // the classifier defaults to the standard five roots. Renamed-root ledgers
    // queried via host-provided entries won't POSSIGN-flip custom names —
    // `session.from-entries-with-options` (3.7.0, #1766) is the
    // options-carrying path; this free function is doc-soft-deprecated
    // in its favor.
    let directives = rustledger_booking::merge_with_padding_spanned(
        &spanned,
        rustledger_booking::Padding::DEFAULT,
    );
    run_query(
        &directives,
        &rustledger_loader::SourceMap::new(),
        rustledger_query::executor::LedgerContext {
            account_types: rustledger_core::AccountTypes::default(),
            booking_method: rustledger_core::BookingMethod::Strict,
            summary_accounts: rustledger_query::executor::SummaryAccounts::default(),
            balance_discrepancies: rustledger_query::executor::BalanceDiscrepancies::Unavailable,
        },
        query_str,
    )
}

// ---- stateful ledger handle (`resource session`, #1421) -------------------
//
// Normalizes the source and file load paths into one held state so the
// `query`/`filter`/`clamp` methods don't care which produced it. The win over
// the free functions: these run against the held *core* directives, so they
// never re-parse source nor round-trip a directive list through the host.

/// The `tolerance_multiplier` held options carry, for the padding a query
/// over held entries inserts (#2901). An empty value, as a zero-initialized
/// record from a guest language holds, is beancount's default, the same
/// treatment [`sanitize_options`] gives an empty root. A value that is not a
/// decimal is reported and replaced by the default too. Either way `options`
/// is rewritten to the value used, so `info()` echoes what pads.
fn held_tolerance_multiplier(
    options: &mut wit::LedgerOptions,
) -> (rust_decimal::Decimal, Option<wit::Error>) {
    let default = rustledger_booking::DEFAULT_TOLERANCE_MULTIPLIER;
    let given = options.inferred_tolerance_multiplier.trim();
    let (used, error) = if given.is_empty() {
        (default, None)
    } else {
        match given.parse::<rust_decimal::Decimal>() {
            Ok(value) => (value, None),
            Err(e) => (
                default,
                Some(held_option_error(
                    "E7002",
                    format!(
                        "invalid tolerance_multiplier {given:?} ({e}); using the default {default}"
                    ),
                )),
            ),
        }
    };
    options.inferred_tolerance_multiplier = used.to_string();
    (used, error)
}

/// Check the `booking_method` held options carry (#2911). It is read back,
/// exactly as given, through the loader's `Options`, so it is held to the
/// option's own rule: the exact method name, as in beancount (`"FIFO "` and
/// `"fifo"` are rejected, as there). Only an empty value, as a
/// zero-initialized record from a guest language holds, is the default, as
/// [`sanitize_options`] treats an empty root. Any other value the loader
/// rejects is reported, quoted as the host sent it, and replaced by the
/// default, so it cannot silently change what a query realizes with, and
/// `info()` echoes the method used.
fn held_booking_method(options: &mut wit::LedgerOptions) -> Option<wit::Error> {
    let default = rustledger_loader::LoadOptions::default().booking_method;
    if options.booking_method.is_empty() {
        options.booking_method = default.to_string();
        return None;
    }
    let mut checked = rustledger_loader::Options::new();
    checked.set("booking_method", &options.booking_method);
    if checked.warnings.is_empty() {
        return None;
    }
    let code = checked.warnings[0].code;
    let given = std::mem::replace(&mut options.booking_method, default.to_string());
    Some(held_option_error(
        code,
        format!(
            "invalid booking_method {given:?} (expected the exact method name, e.g. FIFO); \
             using the default {default}"
        ),
    ))
}

/// An invalid value in held options, as an error with the code the loader
/// gives the same option value in a ledger (E7002), so a host can match it
/// by code as it matches an option diagnostic from a load.
fn held_option_error(code: &str, message: String) -> wit::Error {
    let mut error = simple_error(message);
    error.code = Some(code.to_string());
    error
}

/// Replace empty `name-*` roots in host-supplied options with their
/// defaults: an empty root can never classify an account, so a
/// zero-initialized record from a guest language would silently break
/// every `POSSIGN`/`ACCOUNT_SORTKEY` result with no diagnostic (deep
/// review of #1805). Non-empty values pass through verbatim — including
/// duplicates, which are the host's to avoid.
fn sanitize_options(mut provided: wit::LedgerOptions) -> wit::LedgerOptions {
    let defaults = options(ffi::LedgerOptions::default());
    let fix = |field: &mut String, default: String| {
        if field.is_empty() {
            *field = default;
        }
    };
    fix(&mut provided.name_assets, defaults.name_assets);
    fix(&mut provided.name_liabilities, defaults.name_liabilities);
    fix(&mut provided.name_equity, defaults.name_equity);
    fix(&mut provided.name_income, defaults.name_income);
    fix(&mut provided.name_expenses, defaults.name_expenses);
    provided
}

/// Held state behind a `session` resource: the booked core directives + their
/// per-directive provenance, plus the load metadata, normalized across the
/// source and file load paths. Errors are pre-converted to WIT form (the file
/// path's failure case has only a message, not a rich `ffi::Error`).
pub struct SessionState {
    directives: Vec<rustledger_core::Directive>,
    lines: Vec<u32>,
    files: Vec<String>,
    /// What `info()` lists: the load's errors, then its option diagnostics.
    errors: Vec<wit::Error>,
    /// What a query lists: `errors`, with the option diagnostics as a query
    /// lists them, the refusal of a rejected `booking_method` in place of
    /// its plain E7002 (`rustledger_loader::Ledger::query_option_errors`,
    /// #2911, #2929).
    query_errors: Vec<wit::Error>,
    /// Whether a query refuses: the load reported an error that blocks
    /// queries (a parse error, a file that could not be read or decrypted, a
    /// booking failure: [`rustledger_loader::LedgerError::blocks_queries`],
    /// the rule the file-based query surfaces share, #2861), or the load
    /// failed outright. Every other error, an include of a missing file among
    /// them, is reported beside the rows. A session from source text follows
    /// the same rule (#2882); it refused on any load error before. A rejected
    /// `booking_method` whose ledger books another method refuses too
    /// (#2911). The option diagnostics are appended once the session plugins
    /// have run (#2929), so they never stop them.
    query_blocked: bool,
    options: wit::LedgerOptions,
    /// The ledger's padding (`rustledger_loader::Options::padding`), for the
    /// padding a query inserts: its `tolerance_multiplier` (a difference
    /// within a balance's tolerance is not padded, #2901), and none in raw
    /// mode unless declared (#3239). Held entries carry no mode in the WIT
    /// options, so they pad as the default mode does.
    padding: rustledger_booking::Padding,
    plugins: Vec<ffi::Plugin>,
    includes: Vec<(String, u32)>,
    /// Pad-expanded directives for querying, computed once on first `query`.
    padded: std::cell::OnceCell<Vec<rustledger_core::Directive>>,
    /// Each held directive's span and file id, so a query resolves its
    /// `filename` / `lineno` / `location` columns (#2825). Empty for held
    /// entries, which have no source.
    spans: Vec<(rustledger_core::Span, u16)>,
    /// The files the directives came from; empty for held entries.
    source_map: rustledger_loader::SourceMap,
    /// The pad-expanded, spanned stream `query` runs on, built once.
    padded_spanned: std::cell::OnceCell<Vec<rustledger_core::Spanned<rustledger_core::Directive>>>,
    /// `#balances.discrepancy`, recomputed from the sources the first time a
    /// query reads it and kept for the session (#2823).
    discrepancies: std::sync::OnceLock<Vec<rustledger_loader::BalanceDiscrepancy>>,
    /// The plugins the session ran on top of the file's own (`from_file`'s
    /// `plugins`), so the discrepancy rerun runs them too and validates the
    /// data the queries see.
    session_plugins: Vec<String>,
    /// The tables this session's `CREATE TABLE`s made, there for its later
    /// queries (#2579). Each `query` builds a fresh executor over the held
    /// directives and lends it these.
    created_tables: std::cell::RefCell<rustledger_query::executor::CreatedTables>,
}

/// Rebuild each held directive's `(span, file_id)` from the line and file the
/// session tracks for it, so a query resolves its source columns (#2825).
///
/// The span starts at the directive's line, which is all the directive-level
/// columns read; a posting's own columns come from the posting's span, which
/// the directive carries. A `(file, line)` that is one of `source_map`'s
/// placeholder locations (a load-time plugin's, such as `<auto_accounts>`, 0)
/// gets that placeholder's id, so it reads as the CLI reads it. Any other
/// directive whose file is not in `source_map`, or whose line is 0 (one a
/// session plugin synthesized), is synthesized: its source columns read NULL.
fn spans_from_lines(
    lines: &[u32],
    files: &[String],
    source_map: &rustledger_loader::SourceMap,
    placeholders: &std::collections::HashSet<(String, u32)>,
) -> Vec<(rustledger_core::Span, u16)> {
    // Keyed as the session's files are named: by each file's displayed path,
    // which is what the load recorded for its directives (#3494).
    let ids: std::collections::HashMap<String, usize> = source_map
        .files()
        .iter()
        .enumerate()
        .map(|(id, f)| (f.display_path().display().to_string(), id))
        .collect();
    lines
        .iter()
        .zip(files)
        .map(|(&line, file)| {
            ids.get(file)
                .and_then(|&id| {
                    // The line's start is the parser's `span.start()`: a
                    // directive must begin at column 0 (P0012), so this
                    // side-span keys `#balances.discrepancy` as the loader does.
                    let start = source_map.get(id)?.line_start(line as usize)?;
                    Some((
                        rustledger_core::Span::new(start, start),
                        u16::try_from(id).ok()?,
                    ))
                })
                .or_else(|| {
                    placeholders.contains(&(file.clone(), line)).then(|| {
                        (
                            rustledger_core::Span::ZERO,
                            source_map.placeholder_file_id(std::path::Path::new(file), line),
                        )
                    })
                })
                .unwrap_or((
                    rustledger_core::Span::ZERO,
                    rustledger_core::SYNTHESIZED_FILE_ID,
                ))
        })
        .collect()
}

impl SessionState {
    /// Parse + book from source text (single synthetic `<stdin>` filename).
    pub fn from_source(source: &str) -> Self {
        let loaded = ffi::helpers::load_source(source);
        let files = vec![STDIN_NAME.to_string(); loaded.directives.len()];
        let spans = loaded
            .spanned_directives
            .iter()
            .map(|s| (s.span, s.file_id))
            .collect();
        // The file-based rule (#2882): only a parse error or a booking failure
        // refuses; any other load error is reported beside the rows. Any load
        // error refused before.
        let query_blocked = loaded.blocks_queries();
        Self {
            directives: loaded.directives,
            lines: loaded.directive_lines,
            files,
            query_blocked,
            // The load's errors, then its option diagnostics (#2929), as a
            // load lists them and as a query does, in the file the entries
            // are in.
            query_errors: named_source(
                loaded
                    .errors
                    .iter()
                    .chain(&loaded.query_option_errors)
                    .cloned()
                    .map(error)
                    .collect(),
                STDIN_NAME,
            ),
            errors: named_source(
                loaded
                    .errors
                    .into_iter()
                    .chain(loaded.option_errors)
                    .map(error)
                    .collect(),
                STDIN_NAME,
            ),
            options: options(loaded.options),
            padding: loaded.padding,
            plugins: loaded.plugins,
            includes: loaded
                .includes
                .into_iter()
                .map(|i| (i.path, i.lineno))
                .collect(),
            padded: std::cell::OnceCell::new(),
            spans,
            source_map: loaded.source_map,
            padded_spanned: std::cell::OnceCell::new(),
            discrepancies: std::sync::OnceLock::new(),
            session_plugins: Vec::new(),
            created_tables: std::cell::RefCell::default(),
        }
    }

    /// Hold an already-loaded directive set (WIT 3.4.0, `from-entries`).
    /// The typed counterpart to `builder.query-entries`'s conversion step:
    /// wire directives convert to core ONCE here, and every subsequent
    /// method call runs against the held core list with no re-marshaling.
    /// Conversion failures (e.g. un-lexable accounts, see the note on
    /// `clamp`) drop the directive, mirroring `query-entries`.
    pub fn from_entries(entries: &[wit::Directive]) -> Self {
        // Held entries carry no ledger options (they were stripped at
        // the original load); defaults here match what a stand-alone
        // directive set implies. Embedders holding the original load's
        // options should use `from_entries_with_options` (#1766).
        Self::from_entries_with_options(entries, options(ffi::LedgerOptions::default()))
    }

    /// `from_entries` with the ledger's options attached (WIT 3.7.0,
    /// #1766). What the held options DO today: `query` builds its
    /// account classifier from the `name-*` roots (BQL
    /// `POSSIGN`/`ACCOUNT_SORTKEY` on renamed-root ledgers),
    /// `info()` echoes the full record, and `format` (3.8.0) renders
    /// with the held `display_precision`. Booked-time options
    /// (booking-method, tolerances) cannot re-apply — the entries are
    /// already booked — and clamp does not consume options yet (its
    /// hardcoded summary accounts are #1806).
    ///
    /// Empty `name-*` fields are replaced with their defaults (an
    /// empty root can never classify — a zero-initialized record from
    /// a guest language would silently break every classification);
    /// duplicated roots are the host's to avoid: classification
    /// matches roots exactly, first match wins.
    pub fn from_entries_with_options(
        entries: &[wit::Directive],
        options: wit::LedgerOptions,
    ) -> Self {
        let mut options = sanitize_options(options);
        let (tolerance_multiplier, multiplier_error) = held_tolerance_multiplier(&mut options);
        // A sale the ledger booked at its stated total converts only when the
        // options say the ledger sets `use_total_cost_lot_matching` (WIT 5.0.0).
        let stated_totals = options.use_total_cost_lot_matching;
        let booking_method_error = held_booking_method(&mut options);
        // The one-time conversion is this API's whole reason to exist —
        // reserve up front so a large ledger doesn't reallocate through
        // the collect (review catch; drops are rare, over-reserving by
        // the dropped count is fine).
        let mut directives: Vec<rustledger_core::Directive> = Vec::with_capacity(entries.len());
        directives.extend(
            entries
                .iter()
                .filter_map(|d| loaded_to_core(d, stated_totals).ok()),
        );
        let n = directives.len();
        Self {
            directives,
            lines: vec![0; n],
            files: vec!["<entries>".to_string(); n],
            query_errors: multiplier_error
                .iter()
                .chain(&booking_method_error)
                .cloned()
                .collect(),
            errors: multiplier_error
                .into_iter()
                .chain(booking_method_error)
                .collect(),
            query_blocked: false,
            // The WIT options carry no `plugin_processing_mode`: held entries
            // pad as the default mode does.
            padding: rustledger_booking::Padding::new(tolerance_multiplier, true),
            options,
            plugins: vec![],
            includes: vec![],
            padded: std::cell::OnceCell::new(),
            spans: Vec::new(),
            source_map: rustledger_loader::SourceMap::new(),
            padded_spanned: std::cell::OnceCell::new(),
            discrepancies: std::sync::OnceLock::new(),
            session_plugins: Vec::new(),
            created_tables: std::cell::RefCell::default(),
        }
    }

    /// Parse + book from a file path. Mirrors the free `load_file`'s handling
    /// (path-security flag inversion, requested-plugin pass, per-directive
    /// file provenance); a load failure becomes an empty ledger whose single
    /// error carries the message.
    pub fn from_file(path: &str, allow_unrestricted_includes: bool, plugins: &[String]) -> Self {
        let path_security = !allow_unrestricted_includes;
        match ffi::helpers::load_file(std::path::Path::new(path), path_security) {
            Ok(fl) => {
                // The file-based query rule (#2861,
                // `LedgerError::blocks_queries`): only a parse error, a file
                // that could not be read or decrypted, or a booking failure
                // stops it. Every other error (an include of a missing file,
                // an include cycle, a plugin's) is reported beside the rows
                // and does not stop the session plugins either.
                let (mut errors, mut notices) = (Vec::new(), Vec::new());
                for (e, blocks) in fl.errors.into_iter().zip(fl.error_blocks_queries) {
                    if blocks {
                        errors.push(e);
                    } else {
                        notices.push(e);
                    }
                }
                // Decided by the load alone: an error a session plugin reports
                // below is reported, as a file plugin's is, not a refusal.
                // A rejected `booking_method` refuses queries too (#2911),
                // but is kept out of `errors`, which gate the session plugins.
                let query_blocked = !errors.is_empty() || fl.query_refusal.is_some();
                let padding = fl.padding;
                let opts = fl.options;
                let plugin_dtos = fl.plugins;
                let loaded_files = fl.loaded_files;
                let plugin_names: Vec<&str> = plugins.iter().map(String::as_str).collect();
                // A load-time plugin's directive travels with its placeholder
                // location, not the flattened `<unknown>`, 0, so the session
                // plugins keep it and a query reports it (#2825).
                let (mut in_lines, mut in_files) = (fl.directive_lines, fl.directive_files);
                let mut placeholders = std::collections::HashSet::new();
                for (i, placeholder) in fl.directive_placeholders.into_iter().enumerate() {
                    if let Some((name, line)) = placeholder {
                        in_lines[i] = line;
                        in_files[i].clone_from(&name);
                        placeholders.insert((name, line));
                    }
                }
                let (directives, mut lines, mut files) = ffi::helpers::apply_plugins(
                    &plugin_names,
                    fl.directives,
                    in_lines,
                    in_files,
                    &mut errors,
                    &opts,
                    &fl.source_map,
                );
                // Spans from each directive's line and file, AFTER the session
                // plugins ran: they can add or drop directives, and `lines` /
                // `files` follow them where a load-time span list would not.
                let fl_source_map = fl.source_map;
                let spans = spans_from_lines(&lines, &files, &fl_source_map, &placeholders);
                // Entries still carry `<unknown>`, 0 for these, the "generated
                // entry" fingerprint embedders key on, as `load-file` does.
                for (i, (_, file_id)) in spans.iter().enumerate() {
                    if fl_source_map.placeholder(*file_id).is_some()
                        && placeholders.contains(&(files[i].clone(), lines[i]))
                    {
                        lines[i] = 0;
                        files[i] = "<unknown>".to_string();
                    }
                }
                Self {
                    directives,
                    lines,
                    files,
                    query_blocked,
                    // The option diagnostics last, once the session plugins
                    // have run, which they must not stop (#2929): as a load
                    // lists them, and as a query does.
                    query_errors: notices
                        .iter()
                        .chain(&errors)
                        .chain(&fl.query_option_errors)
                        .cloned()
                        .map(error)
                        .collect(),
                    errors: notices
                        .into_iter()
                        .chain(errors)
                        .chain(fl.option_errors)
                        .map(error)
                        .collect(),
                    options: options(opts),
                    padding,
                    plugins: plugin_dtos,
                    includes: loaded_files.into_iter().map(|p| (p, 0)).collect(),
                    padded: std::cell::OnceCell::new(),
                    spans,
                    source_map: fl_source_map,
                    padded_spanned: std::cell::OnceCell::new(),
                    discrepancies: std::sync::OnceLock::new(),
                    session_plugins: plugins.to_vec(),
                    created_tables: std::cell::RefCell::default(),
                }
            }
            Err(e) => Self {
                directives: vec![],
                lines: vec![],
                files: vec![],
                query_errors: vec![simple_error(e.clone())],
                errors: vec![simple_error(e)],
                query_blocked: true,
                options: options(ffi::LedgerOptions::default()),
                padding: rustledger_booking::Padding::DEFAULT,
                plugins: vec![],
                includes: vec![],
                padded: std::cell::OnceCell::new(),
                spans: Vec::new(),
                source_map: rustledger_loader::SourceMap::new(),
                padded_spanned: std::cell::OnceCell::new(),
                discrepancies: std::sync::OnceLock::new(),
                session_plugins: Vec::new(),
                created_tables: std::cell::RefCell::default(),
            },
        }
    }

    /// The held directives as WIT, carrying their real line/file provenance.
    fn entries(&self) -> Vec<wit::Directive> {
        self.directives
            .iter()
            .enumerate()
            .map(|(i, d)| {
                let line = self.lines.get(i).copied().unwrap_or(0);
                let file = self.files.get(i).map_or("<unknown>", String::as_str);
                directive_from_core(d, line, file)
            })
            .collect()
    }

    /// The load result the host materializes once (entries/errors/options/...).
    pub fn info(&self) -> out::LoadResult {
        out::LoadResult {
            entries: self.entries(),
            errors: self.errors.clone(),
            options: self.options.clone(),
            plugins: self
                .plugins
                .iter()
                .map(|p| wit::Plugin {
                    name: p.name.clone(),
                    config: p.config.clone(),
                })
                .collect(),
            includes: self
                .includes
                .iter()
                .map(|(path, lineno)| wit::SourceInclude {
                    path: path.clone(),
                    lineno: *lineno,
                })
                .collect(),
        }
    }

    /// Run a BQL query against the held ledger (no re-parse).
    pub fn query(&self, query_str: &str) -> out::QueryResult {
        if self.query_blocked {
            return out::QueryResult {
                columns: vec![],
                rows: vec![],
                errors: self.query_errors.clone(),
            };
        }
        let directives = self.padded_spanned.get_or_init(|| {
            rustledger_booking::merge_with_padding_spanned(
                &rustledger_query::executor::spanned_from_parts(&self.directives, &self.spans),
                self.padding,
            )
        });
        let mut result = run_query_with_tables(
            directives,
            &self.source_map,
            rustledger_query::executor::LedgerContext {
                account_types: self.account_types(),
                booking_method: booking_method_from(&self.options.booking_method),
                summary_accounts: summary_accounts_from(&summary_options!(self.options)),
                balance_discrepancies:
                    rustledger_query::executor::BalanceDiscrepancies::recomputed_from(
                        &self.source_map,
                        self.rerun_options(),
                        &self.discrepancies,
                    ),
            },
            query_str,
            Some(&self.created_tables),
        );
        // The non-blocking load errors still reach the caller, ahead of the
        // query's own.
        result
            .errors
            .splice(0..0, self.query_errors.iter().cloned());
        result
    }

    /// The load options the discrepancy rerun uses: the session's plugins
    /// run after the file's own, as `from_file` ran them, so the rerun
    /// validates the data the session's queries see (#2823).
    fn rerun_options(&self) -> rustledger_loader::LoadOptions {
        rustledger_loader::LoadOptions {
            extra_plugins: self
                .session_plugins
                .iter()
                .map(|name| rustledger_loader::ExtraPlugin {
                    name: name.clone(),
                    config: None,
                })
                .collect(),
            ..Default::default()
        }
    }

    /// The held options' account-root classifier — the single place the
    /// session turns its `name-*` roots into an [`rustledger_core::AccountTypes`], shared by
    /// `query` (BQL classification), `clamp` (summary classification) and
    /// `budget` (income-vs-expense sign normalization and total bucketing).
    fn account_types(&self) -> rustledger_core::AccountTypes {
        rustledger_core::AccountTypes {
            assets: self.options.name_assets.clone(),
            liabilities: self.options.name_liabilities.clone(),
            equity: self.options.name_equity.clone(),
            income: self.options.name_income.clone(),
            expenses: self.options.name_expenses.clone(),
        }
    }

    /// The held options' clamp configuration (#1806): the account-root
    /// classifier, the `account_previous_balances` / `_earnings` summary
    /// account names, and the `account_current_conversions` /
    /// `conversion_currency` of the conversions entry at the window's end.
    /// So `session.clamp` books into the ledger's OWN accounts, where the
    /// options-less builder free `clamp` falls back to beancount defaults.
    fn clamp_accounts(&self) -> rustledger_ops::clamp::ClampAccounts {
        // Leaves under `name_equity`, as beancount's options map holds them
        // (#2408), resolved the one way BQL's summaries resolve them.
        let summary = summary_accounts_from(&summary_options!(self.options));
        rustledger_ops::clamp::ClampAccounts {
            types: self.account_types(),
            previous_balances: summary.previous_balances,
            previous_earnings: summary.previous_earnings,
            // The held ledger's effective method, as its load resolved it.
            booking_method: booking_method_from(&self.options.booking_method),
            current_conversions: summary.current_conversions,
            conversion_currency: summary.conversion_currency,
        }
    }

    /// Keep only directives within `[begin, end)`. Reuses the free `filter`'s
    /// date predicate over the held directives (filter is lossless).
    pub fn filter(&self, begin: &str, end: &str) -> Vec<wit::Directive> {
        filter(self.entries(), begin, end)
    }

    /// Clamp to `[begin, end)`, running `rustledger_ops::clamp` **directly on
    /// the held core directives** — no WIT -> core -> WIT round-trip, the value
    /// the resource exists to deliver (#1421).
    /// Flag duplicate candidates against the HELD directives using the
    /// batch canonical (`rustledger_ops::dedup::find_fuzzy_duplicates`),
    /// which precomputes each held transaction's comparison key once —
    /// per-candidate matching would rebuild every key for every candidate.
    /// Same matcher as `rledger extract --existing`, unscoped (the session
    /// has no importer account): a shared id link with the same first-posting
    /// account, commodity and amount, or the same date and the same
    /// first-posting account, commodity and amount with similar
    /// payee/narration text. Held transactions are a multiset — each flags
    /// at most one candidate (#2421). One bool per
    /// candidate, in input order; a candidate that fails conversion (or
    /// isn't a transaction) is never flagged, mirroring the documented
    /// `from-entries` drop policy for the held side.
    pub fn dedup(&self, candidates: &[wit::Directive]) -> Vec<bool> {
        // Convert per-candidate so one unconvertible candidate can't shift
        // flags out of alignment with the input order. `None` marks it.
        let cores: Vec<Option<rustledger_core::Directive>> = candidates
            .iter()
            .map(|d| loaded_to_core(d, self.options.use_total_cost_lot_matching).ok())
            .collect();
        let convertible: Vec<rustledger_core::Directive> =
            cores.iter().flatten().cloned().collect();
        let matches = rustledger_ops::dedup::find_fuzzy_duplicates(
            &convertible,
            &self.directives,
            &rustledger_ops::dedup::FuzzyDedupConfig::default(),
        );
        let dup_in_convertible: std::collections::HashSet<usize> =
            matches.iter().map(|m| m.new_index).collect();
        // Map convertible-space indices back to candidate-space.
        let mut flags = vec![false; candidates.len()];
        let mut j = 0;
        for (i, core) in cores.iter().enumerate() {
            if core.is_some() {
                flags[i] = dup_in_convertible.contains(&j);
                j += 1;
            }
        }
        flags
    }

    /// Render the held directives to canonical text honoring the ledger's
    /// display precision (WIT 3.8.0, #1766) — the options-aware rendering
    /// `format.format-loaded` can't do (a bare directive list carries no
    /// options). Builds the `DisplayContext` with the canonical
    /// [`rustledger_core::DisplayContext::from_directives`] (the exact
    /// builder the CLI's loader uses: amount-scan inference, then the held
    /// options' `display_precision` overrides, then per-commodity
    /// `precision:` metadata) and renders through the same
    /// `canonicalize_directives` path as the free `format` interface —
    /// only the config differs. `render_commas` IS honored here: this path
    /// holds the ledger's options, and a grouped numeral is something every
    /// conforming reader must accept (the grammar admits it), so the parser —
    /// not the file — is the machine boundary. `rledger format` groups only
    /// when given `--ledger <root>`, which is how it brings a ledger's options
    /// into scope; bare `rledger format <file>` has none and emits ungrouped
    /// text.
    pub fn format(&self) -> Result<String, String> {
        // The session holds the ledger's options, so this path can honor
        // `render_commas` on disk — the boundary a machine consumer crosses is
        // the PARSER, and the grammar admits grouped numerals. (Contrast the
        // csv/json surfaces, whose consumers have no grammar; those stay
        // separator-free unconditionally.) `rledger format` still passes
        // `false` because it is a per-file text transform with no options in
        // scope; giving it a context is a separate decision about whether
        // `format` becomes a ledger operation.
        let ctx = rustledger_core::DisplayContext::from_directives(
            self.directives.iter(),
            self.options
                .display_precision
                .iter()
                .map(|(c, p)| (c.as_str(), *p)),
            self.options.render_commas,
        );
        let config = rustledger_core::format::FormatConfig {
            number_display: Some(ctx),
            ..Default::default()
        };
        rustledger_parser::format::canonicalize_directives(self.directives.iter(), &config)
            .map_err(|e| e.to_string())
    }

    /// The account-type root for `account`, honoring this ledger's
    /// `name_assets` … `name_expenses` renames (WIT 3.11.0, #1964).
    ///
    /// The free `util.get-account-type` classifies with hardcoded English
    /// roots, so on a ledger that renames Expenses it answers "unknown" while
    /// `report balsheet` — which classifies through
    /// [`rustledger_core::AccountTypes`], the canonical AGENTS.md names —
    /// gets it right. Same ledger, different answers depending on the surface
    /// asked. That utility cannot fix it: its interface holds no ledger. A
    /// session does, so this one goes through the canonical.
    ///
    /// Returns the canonical lowercase kind — `assets`, `liabilities`,
    /// `equity`, `income`, `expenses`, or `unknown` — exactly the vocabulary
    /// `util.get-account-type` already returns, so a caller can swap one for
    /// the other without re-reading the strings. `AccountTypes::root_name` is
    /// the inverse when the ledger's own display name is wanted.
    pub fn account_type(&self, account: &str) -> String {
        let types = rustledger_core::AccountTypes {
            assets: self.options.name_assets.clone(),
            liabilities: self.options.name_liabilities.clone(),
            equity: self.options.name_equity.clone(),
            income: self.options.name_income.clone(),
            expenses: self.options.name_expenses.clone(),
        };
        types
            .kind(account)
            .map_or_else(|| "unknown".to_string(), |k| k.as_str().to_string())
    }

    /// Investment returns over the held ledger (WIT 3.9.0, #1847): the
    /// `rledger report returns` engine over the boundary, so a host charts
    /// returns without re-deriving the cash-flow extraction or the XIRR/TWR
    /// math. Delegates to [`rustledger_query::scope_returns`] — the *same*
    /// composition the CLI's `report returns` calls — over the same interpolated,
    /// pad-expanded stream `query` builds (reused via the `padded` cell; booking is
    /// not required — net units are valued at market), so the two surfaces cannot
    /// compute different figures for one ledger.
    ///
    /// A parse-recovered load error does not block it — it computes over the held
    /// directives just as the CLI's `report returns` renders over them (errors
    /// surface separately, here via `info().errors`). It values **net units at
    /// market**, so a cost-basis / lot error (an over-sell, an empty-cost `{}` sale
    /// with no matching lot — the common state of imported brokerage data) does NOT
    /// block the report: the units net (possibly negative) and value at market,
    /// like beancount + beangrow. `rledger check` remains the validator. The only
    /// genuinely-unvaluable inputs error (see below). The CLI and this op agree on
    /// every ledger.
    ///
    /// `investments`/`income` are the scope's account-name prefixes; `currency`
    /// is the single reporting currency (empty → the ledger's first
    /// `operating_currency`); `end` is the horizon + terminal-valuation date.
    ///
    /// # Errors
    /// `Err(message)` when `end` is empty/unparseable, no reporting currency
    /// resolves (empty `currency` and no `operating_currency`), a boundary or
    /// terminal flow cannot be priced, or an elided/uninterpolated posting leaves a
    /// scope-relevant quantity unknown — an in-scope holding, or an external
    /// boundary leg whose cash flow is unknown (the one shape net-units cannot
    /// value). A cost-basis/lot error is NOT an error here.
    pub fn returns(
        &self,
        investments: &[String],
        income: &[String],
        currency: &str,
        end: &str,
    ) -> Result<out::ReturnsResult, String> {
        let end_date: NaiveDate = end
            .parse()
            .map_err(|_| format!("invalid end-date {end:?} (expected YYYY-MM-DD)"))?;
        // Reporting currency: the caller's, else the ledger's first operating
        // currency, else an actionable error (returns are single-currency).
        let reporting_currency = if currency.is_empty() {
            self.options
                .operating_currency
                .first()
                .cloned()
                .ok_or_else(|| {
                    "no reporting currency: pass a currency or set `option \"operating_currency\"`"
                        .to_string()
                })?
        } else {
            currency.to_string()
        };
        let directives = self
            .padded
            .get_or_init(|| rustledger_booking::merge_with_padding(&self.directives, self.padding));
        let scope = rustledger_returns::Scope::new(investments.to_vec(), income.to_vec());
        let returns =
            rustledger_query::scope_returns(directives, &scope, &reporting_currency, end_date)
                .map_err(|e| e.to_string())?;
        Ok(out::ReturnsResult {
            // usize -> u32: a cash-flow count is one per boundary-crossing
            // posting, so it cannot approach u32::MAX in any real ledger; the
            // saturating clamp is unreachable defensive code, not a lossy path.
            cash_flows: u32::try_from(returns.cash_flows).unwrap_or(u32::MAX),
            invested: returns.invested.to_string(),
            distributions: returns.distributions.to_string(),
            current_value: returns.current_value.to_string(),
            money_weighted: returns.money_weighted,
            time_weighted: returns.time_weighted,
        })
    }

    /// `session.budget` — budgeted vs actual over the held ledger (WIT 3.10.0).
    ///
    /// The engine is [`rustledger_budget`], the same crate the CLI report and
    /// `rledger check`'s E11001 use, so a host cannot get a different answer
    /// from the one `rledger report budget` prints on the same ledger. Nothing
    /// about supersession, calendar anchoring or the pro-rata accrual is
    /// re-derived here; this function only converts.
    ///
    /// Amounts are raw decimal strings, matching `returns` — the boundary does
    /// not display-format, because the host owns locale and precision.
    pub fn budget(
        &self,
        from: &str,
        to: &str,
        children: bool,
        account_filter: &str,
    ) -> Result<out::BudgetResult, String> {
        let parse = |s: &str, what: &str| -> Result<NaiveDate, String> {
            s.parse::<NaiveDate>()
                .map_err(|_| format!("invalid {what} {s:?} (expected YYYY-MM-DD)"))
        };
        let from_date = parse(from, "from-date")?;
        let to_date = parse(to, "to-date")?;
        if to_date <= from_date {
            return Err(format!(
                "empty window: to ({to}) must be after from ({from}); the window is \
                 half-open [from, to)"
            ));
        }
        // Padded, like every other balance-computing consumer: pad-synthesized
        // postings are spending as much as any other, and reading the
        // source-faithful stream made the CLI report disagree with `balances`
        // on the very same ledger.
        let directives = self
            .padded
            .get_or_init(|| rustledger_booking::merge_with_padding(&self.directives, self.padding));
        let types = self.account_types();
        let budgets = rustledger_budget::Budgets::from_directives(directives);
        let filter = (!account_filter.is_empty()).then_some(account_filter);
        // Rows, totals AND warnings from one call. Assembling the warning list
        // here is what let this surface disagree with the CLI about which
        // budgets deserved a complaint, and in what order.
        let cmp = budgets.compare(directives, &types, from_date, to_date, children, filter);

        let amount = |v: Option<rust_decimal::Decimal>| v.map(|d| d.to_string());
        Ok(out::BudgetResult {
            rows: cmp
                .rows
                .iter()
                .map(|r| out::BudgetRow {
                    account: r.account.as_str().to_string(),
                    currency: r.currency.as_str().to_string(),
                    budgeted: amount(r.budgeted),
                    actual: amount(r.actual),
                    remaining: amount(r.remaining()),
                    used: r.used_fraction(),
                })
                .collect(),
            totals: cmp
                .totals
                .iter()
                .map(|t| out::BudgetTotal {
                    // The account TYPE, not the ledger's configured root name:
                    // a host switching on this must not have to know whether
                    // the ledger said `option "name_expenses"`.
                    //
                    // Through `AccountTypeKind::as_str`, the same table
                    // `util.get-account-type` answers from — `format!("{k:?}")`
                    // agreed by coincidence and would have changed the wire the
                    // day someone renamed a variant. A root outside the five is
                    // lowercased too, so two totals can never differ only in
                    // case.
                    // `kind` is a CLOSED vocabulary — the five types plus
                    // "other" — and `root` carries the ledger's own spelling.
                    // Lowercasing an unrecognized root into the same space as
                    // the five made two distinct totals collide on the only key
                    // this record offers.
                    kind: match &t.bucket {
                        rustledger_budget::Bucket::Typed(k) => k.as_str().to_string(),
                        rustledger_budget::Bucket::Other(_) => "other".to_string(),
                    },
                    root: match &t.bucket {
                        rustledger_budget::Bucket::Typed(k) => types.root_name(*k).to_string(),
                        rustledger_budget::Bucket::Other(root) => root.as_str().to_string(),
                    },
                    currency: t.currency.as_str().to_string(),
                    budgeted: amount(t.budgeted),
                    actual: amount(t.actual),
                    remaining: amount(t.remaining()),
                    used: t.used_fraction(),
                })
                .collect(),
            // Unreadable budget directives are reported, not fatal: one typo
            // must not cost the host every other budget in the ledger.
            // The same diagnosis the CLI prints, as a stable tag. A host with
            // rows and totals but no explanation for a blank panel is exactly
            // the ambiguity `Empty` exists to remove.
            empty: cmp.empty.map(|e| e.code().to_string()),
            errors: cmp
                .errors
                .into_iter()
                .map(|e| wit::Error {
                    message: format!("{}: {}", e.date, e.reason),
                    code: None,
                    filename: None,
                    line: None,
                    column: None,
                    field: e.account.map(|a| a.as_str().to_string()),
                    entry_index: None,
                    severity: "warning".to_string(),
                    phase: "budget".to_string(),
                })
                .collect(),
        })
    }

    pub fn clamp(&self, begin: &str, end: &str) -> Vec<wit::Directive> {
        let (Ok(begin_date), Ok(end_date)) = (
            begin.parse::<rustledger_core::NaiveDate>(),
            end.parse::<rustledger_core::NaiveDate>(),
        ) else {
            return self.entries();
        };
        // Pass-through entries (in-window directives, carried-forward prices)
        // keep their original filename/lineno via the source index; only the
        // synthesized opening-balance / earnings summaries fall back to the
        // `<clamped>` sentinel. (#1425 — restores provenance that the old
        // `clamp` -> `directive_to_json(d, 0, "<clamped>")` mapping dropped.)
        // The held options drive classification + summary account names
        // (#1806), so a renamed-root ledger clamps into its own accounts.
        // See the note in the free-function `clamp` above: no WIT error
        // channel, so an out-of-range opening balance degrades to unclamped
        // output rather than a fabricated summary (#1863).
        let Ok(clamped) = rustledger_ops::clamp::clamp_indexed(
            &self.directives,
            begin_date,
            end_date,
            &self.clamp_accounts(),
        ) else {
            // Same fallback as an unparsable date above: hand back every
            // entry unclamped. Returning an empty list would silently drop the
            // whole ledger, which is worse than not clamping.
            return self.entries();
        };
        clamped
            .into_iter()
            .map(|(d, src)| {
                let (line, file) = src
                    .and_then(|i| self.lines.get(i).copied().zip(self.files.get(i)))
                    .map_or((0, "<clamped>"), |(line, file)| (line, file.as_str()));
                directive_from_core(&d, line, file)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    //! Field-level correctness of the direct core→WIT conversion
    //! (`directive_from_core`). The cross-binding parity crate
    //! (`rustledger-ffi-component-tests`) only checks entry *counts*; this pins
    //! the actual mapped fields for a comprehensive ledger, and in particular
    //! the metadata-fidelity fix: numeric metadata now surfaces as the typed
    //! `meta-value::number` (the old JSON-DTO path stringified it to
    //! `meta-value::text`).

    use super::{cost_number_from_core, directive_from_core, ffi, input_cost_number, wit};
    use rustledger_core::Directive;

    // Covers most directive types, a posting carrying BOTH cost and price, and
    // transaction metadata with a NUMERIC value (`num`) and a STRING value
    // (`note`) — the two whose typing the fix distinguishes.
    const LEDGER: &str = r#"
2024-01-01 open Assets:Stock
2024-01-01 open Assets:Cash
2024-01-01 commodity AAPL
  name: "Apple Inc"
2024-01-15 * "Broker" "Buy shares" #trip ^inv-1
  num: 42.50
  note: "hello"
  Assets:Stock  10 AAPL {150.00 USD} @ 155.00 USD
  Assets:Cash  -1500.00 USD
2024-02-01 balance Assets:Cash  -1500.00 USD
2024-03-01 price AAPL  160.00 USD
2024-03-04 document Assets:Cash "/docs/x.pdf" #dtag ^dlink
2024-03-05 query "recent" "SELECT date, account"
2024-03-06 custom "budget" "groceries" 500.00
2024-12-31 close Assets:Cash
"#;

    fn dir_meta(d: &wit::Directive) -> &wit::Meta {
        use wit::Directive as D;
        match d {
            D::Transaction(t) => &t.meta,
            D::Open(o) => &o.meta,
            D::Close(c) => &c.meta,
            D::Balance(b) => &b.meta,
            D::Pad(p) => &p.meta,
            D::Commodity(c) => &c.meta,
            D::Price(p) => &p.meta,
            D::Event(e) => &e.meta,
            D::Note(n) => &n.meta,
            D::Document(doc) => &doc.meta,
            D::Query(q) => &q.meta,
            D::Custom(c) => &c.meta,
        }
    }

    fn user_get<'a>(m: &'a wit::Meta, key: &str) -> &'a wit::MetaValue {
        m.user
            .iter()
            .find(|(k, _)| k == key)
            .map_or_else(|| panic!("missing meta key {key}"), |(_, v)| v)
    }

    fn load() -> (Vec<Directive>, Vec<u32>) {
        let loaded = ffi::helpers::load_source(LEDGER);
        let msgs: Vec<String> = loaded.errors.iter().map(|e| e.message.clone()).collect();
        assert!(loaded.errors.is_empty(), "unexpected load errors: {msgs:?}");
        (loaded.directives, loaded.directive_lines)
    }

    /// Every directive's `meta` carries the source location we passed in, and a
    /// non-empty hash matching `compute_directive_hash` (proves the meta record
    /// is wired through `directive_from_core`/`meta_from_core`).
    #[test]
    fn meta_source_location_and_hash_wired() {
        let (dirs, lines) = load();
        assert!(!dirs.is_empty());
        for (d, &line) in dirs.iter().zip(&lines) {
            let w = directive_from_core(d, line, "<test>");
            let m = dir_meta(&w);
            assert_eq!(m.filename, "<test>");
            assert_eq!(m.lineno, line);
            assert_eq!(m.hash, ffi::compute_directive_hash(d));
            assert!(!m.hash.is_empty());
            // User entries are key-sorted (deterministic, unlike the source map).
            let keys: Vec<&String> = m.user.iter().map(|(k, _)| k).collect();
            let mut sorted = keys.clone();
            sorted.sort();
            assert_eq!(keys, sorted, "meta user entries must be key-sorted");
        }
    }

    /// THE FIDELITY FIX: a numeric metadatum is now `meta-value::number` (typed),
    /// while a string metadatum stays `meta-value::text`. The old
    /// `directive(directive_to_json(..))` path gave `text` for BOTH.
    #[test]
    fn numeric_metadata_is_typed_number_string_is_text() {
        let (dirs, lines) = load();
        let txn = dirs
            .iter()
            .zip(&lines)
            .find_map(|(d, &l)| match directive_from_core(d, l, "<test>") {
                wit::Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .expect("transaction present");

        match user_get(&txn.meta, "num") {
            wit::MetaValue::Number(s) => assert_eq!(s, "42.50"),
            _ => panic!(
                "numeric metadata must be typed meta-value::number (the old DTO \
                 path collapsed it to text)"
            ),
        }
        match user_get(&txn.meta, "note") {
            wit::MetaValue::Text(s) => assert_eq!(s, "hello"),
            _ => panic!("string metadata must be meta-value::text"),
        }
    }

    /// Full field check of the transaction + its cost/price posting.
    #[test]
    fn transaction_fields_and_posting_cost_price() {
        let (dirs, lines) = load();
        let txn = dirs
            .iter()
            .zip(&lines)
            .find_map(|(d, &l)| match directive_from_core(d, l, "<test>") {
                wit::Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .expect("transaction present");

        assert_eq!(txn.date, "2024-01-15");
        assert_eq!(txn.flag, "*");
        assert_eq!(txn.payee.as_deref(), Some("Broker"));
        assert_eq!(txn.narration.as_deref(), Some("Buy shares"));
        assert_eq!(txn.tags, vec!["trip".to_string()]);
        assert_eq!(txn.links, vec!["inv-1".to_string()]);
        assert_eq!(txn.postings.len(), 2);

        let stock = &txn.postings[0];
        assert_eq!(stock.account, "Assets:Stock");
        let units = stock.units.as_ref().expect("units");
        assert_eq!(units.number, "10");
        assert_eq!(units.currency, "AAPL");
        let cost = stock.cost.as_ref().expect("cost");
        match &cost.number {
            Some(wit::CostNumber::PerUnit(v)) => assert_eq!(v, "150.00"),
            _ => panic!("expected per-unit cost number"),
        }
        assert_eq!(cost.currency.as_deref(), Some("USD"));
        let price = stock.price.as_ref().expect("price");
        assert_eq!(price.number, "155.00");
        assert_eq!(price.currency, "USD");

        let cash = &txn.postings[1];
        assert_eq!(cash.account, "Assets:Cash");
        let cu = cash.units.as_ref().expect("units");
        assert_eq!(cu.number, "-1500.00");
        assert_eq!(cu.currency, "USD");
        assert!(cash.cost.is_none());
        assert!(cash.price.is_none());
    }

    /// A note's tags (its own and a `pushtag` block's) and links leave
    /// through `note-dir` and come back through `input-note` and through a
    /// loaded directive passed back in (#2573: all three dropped them).
    #[test]
    fn note_tags_and_links_round_trip() {
        let loaded = ffi::helpers::load_source(
            "2024-01-01 open Assets:Cash\n\
             pushtag #pushed\n\
             2024-03-05 note Assets:Cash \"called\" #ntag ^nlink\n\
             poptag #pushed\n",
        );
        assert!(loaded.errors.is_empty());
        let wit_note = loaded
            .directives
            .iter()
            .map(|d| directive_from_core(d, 1, "<test>"))
            .find(|w| matches!(w, wit::Directive::Note(_)))
            .expect("note");
        let wit::Directive::Note(n) = &wit_note else {
            unreachable!()
        };
        assert_eq!(n.tags, ["ntag", "pushed"]);
        assert_eq!(n.links, ["nlink"]);

        let note_tags = |d: Directive| match d {
            Directive::Note(n) => (
                n.tags.iter().map(ToString::to_string).collect::<Vec<_>>(),
                n.links.iter().map(ToString::to_string).collect::<Vec<_>>(),
            ),
            other => panic!("expected a note, got {other:?}"),
        };
        let back = ffi::input_entry_to_directive(&super::loaded_directive_to_input(&wit_note))
            .expect("converts");
        assert_eq!(
            note_tags(back),
            (vec!["ntag".into(), "pushed".into()], vec!["nlink".into()])
        );
        let input = wit::InputDirective::Note(wit::InputNote {
            date: "2024-03-05".into(),
            account: "Assets:Cash".into(),
            comment: "called".into(),
            tags: vec!["b".into(), "a".into()],
            links: vec!["l".into()],
            meta: vec![],
        });
        let back = ffi::input_entry_to_directive(&super::input_entry(&input)).expect("converts");
        assert_eq!(
            note_tags(back),
            (vec!["a".into(), "b".into()], vec!["l".into()])
        );
    }

    /// Spot-check the remaining directive shapes (balance/price/commodity/
    /// document/custom/close), including typed `custom` arguments.
    #[test]
    fn other_directive_shapes() {
        let (dirs, lines) = load();
        let wits: Vec<wit::Directive> = dirs
            .iter()
            .zip(&lines)
            .map(|(d, &l)| directive_from_core(d, l, "<test>"))
            .collect();

        // balance: amount + tolerance None (none was written).
        let bal = wits
            .iter()
            .find_map(|w| match w {
                wit::Directive::Balance(b) => Some(b),
                _ => None,
            })
            .expect("balance");
        assert_eq!(bal.account, "Assets:Cash");
        assert_eq!(bal.amount.number, "-1500.00");
        assert_eq!(bal.amount.currency, "USD");
        assert!(bal.tolerance.is_none());

        // price.
        let price = wits
            .iter()
            .find_map(|w| match w {
                wit::Directive::Price(p) => Some(p),
                _ => None,
            })
            .expect("price");
        assert_eq!(price.currency, "AAPL");
        assert_eq!(price.amount.number, "160.00");
        assert_eq!(price.amount.currency, "USD");

        // commodity: string meta stays text.
        let com = wits
            .iter()
            .find_map(|w| match w {
                wit::Directive::Commodity(c) => Some(c),
                _ => None,
            })
            .expect("commodity");
        assert_eq!(com.currency, "AAPL");
        match user_get(&com.meta, "name") {
            wit::MetaValue::Text(s) => assert_eq!(s, "Apple Inc"),
            _ => panic!("commodity name meta must be text"),
        }

        // document: tags + links carried.
        let doc = wits
            .iter()
            .find_map(|w| match w {
                wit::Directive::Document(d) => Some(d),
                _ => None,
            })
            .expect("document");
        assert_eq!(doc.path, "/docs/x.pdf");
        assert_eq!(doc.tags, vec!["dtag".to_string()]);
        assert_eq!(doc.links, vec!["dlink".to_string()]);

        // custom: typed values carry their value-type tag; numeric arg is number.
        let custom = wits
            .iter()
            .find_map(|w| match w {
                wit::Directive::Custom(c) => Some(c),
                _ => None,
            })
            .expect("custom");
        assert_eq!(custom.custom_type, "budget");
        assert_eq!(custom.values.len(), 2);
        assert_eq!(custom.values[0].value_type, "string");
        match &custom.values[0].value {
            wit::MetaValue::Text(s) => assert_eq!(s, "groceries"),
            _ => panic!("custom string arg must be text"),
        }
        assert_eq!(custom.values[1].value_type, "number");
        match &custom.values[1].value {
            wit::MetaValue::Number(s) => assert_eq!(s, "500.00"),
            _ => panic!("custom numeric arg must be number"),
        }

        // close.
        let close = wits
            .iter()
            .find_map(|w| match w {
                wit::Directive::Close(c) => Some(c),
                _ => None,
            })
            .expect("close");
        assert_eq!(close.account, "Assets:Cash");
    }

    /// WIT `cost-number` mapping, both directions — the fifth `CostNumber`
    /// wire mirror. The four JSON mirrors are held to one canonical shape
    /// by `rustledger-wasm/tests/cost_number_wire_parity.rs` (W1); the WIT
    /// variant is positional rather than `kind`-tagged, so what parity
    /// means HERE is: every core variant lowers to the same-named WIT arm
    /// with the same string payloads (scale preserved), and every WIT arm
    /// raises into the matching `InputCostNumber` variant. A new
    /// `CostNumber` variant makes both matches non-exhaustive, forcing an
    /// update at exactly these two sites.
    #[test]
    fn cost_number_lowers_to_matching_wit_arms() {
        let d = |s: &str| rustledger_core::Decimal::from_str_exact(s).unwrap();
        match cost_number_from_core(rustledger_core::CostNumber::PerUnit { value: d("100") }) {
            wit::CostNumber::PerUnit(v) => assert_eq!(v, "100"),
            other => panic!("PerUnit lowered to wrong arm: {other:?}"),
        }
        match cost_number_from_core(rustledger_core::CostNumber::Total { value: d("1500") }) {
            wit::CostNumber::Total(v) => assert_eq!(v, "1500"),
            other => panic!("Total lowered to wrong arm: {other:?}"),
        }
        match cost_number_from_core(rustledger_core::CostNumber::Compound {
            per_unit: d("5.00"),
            total: d("10.00"),
        }) {
            wit::CostNumber::Compound((per_unit, total)) => {
                assert_eq!(per_unit, "5.00", "scale must be preserved");
                assert_eq!(total, "10.00");
            }
            other => panic!("Compound lowered to wrong arm: {other:?}"),
        }
        match cost_number_from_core(rustledger_core::CostNumber::PerUnitFromTotal(
            rustledger_core::BookedCost {
                per_unit: d("150"),
                total: d("300"),
            },
        )) {
            wit::CostNumber::PerUnitFromTotal((per_unit, total)) => {
                assert_eq!(per_unit, "150");
                assert_eq!(total, "300");
            }
            other => panic!("PerUnitFromTotal lowered to wrong arm: {other:?}"),
        }
    }

    /// An inventory cell lists the positions `rledger query` prints for it
    /// (#3261): a lot sold down to zero is left out, and the rest come in
    /// display order (currency, then quantity, largest first), each with its
    /// cost. It listed every raw lot, the emptied one included, in the order
    /// they were acquired.
    #[test]
    fn inventory_cell_lists_the_positions_the_cli_prints_3261() {
        use rustledger_core::{Amount, Cost, Decimal, Inventory, Position};
        let lot = |units: i64, cost: i64| {
            Position::with_cost(
                Amount::new(Decimal::from(units), "X"),
                Cost::new(Decimal::from(cost), "USD"),
            )
        };
        let mut inv = Inventory::new();
        inv.add(lot(1, 90)).expect("add");
        inv.add(lot(2, 100)).expect("add");
        inv.add(lot(5, 120)).expect("add");
        inv.add(lot(-2, 100)).expect("add");
        let value = rustledger_query::Value::Inventory(std::sync::Arc::new(inv));

        let wit::QueryValue::Inventory(positions) = super::query_value(&value) else {
            panic!("an inventory lowers to `inventory`");
        };
        let got: Vec<(String, Option<String>)> = positions
            .iter()
            .map(|p| {
                let cost = p.cost.as_ref().and_then(|c| match &c.number {
                    Some(wit::CostNumber::PerUnit(n)) => Some(n.clone()),
                    _ => None,
                });
                (p.units.number.clone(), cost)
            })
            .collect();
        assert_eq!(
            got,
            [
                ("5".to_string(), Some("120".to_string())),
                ("1".to_string(), Some("90".to_string())),
            ]
        );
    }

    /// A per-type table's `meta` (#3517) goes over the wire as the `json`
    /// object it always was, its location and `__*` keys left out as every
    /// renderer leaves them: the contract is unchanged.
    #[test]
    fn table_meta_lowers_to_json_without_hidden_keys_3517() {
        use rustledger_query::Value;
        let map = [
            ("__automatic__", Value::Boolean(true)),
            ("filename", Value::String("a.beancount".into())),
            ("kind", Value::String("k".into())),
            ("lineno", Value::Integer(2)),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
        let wit::QueryValue::Json(json) = super::query_value(&Value::TableMeta(Box::new(map)))
        else {
            panic!("a per-type meta lowers to `json`");
        };
        assert_eq!(json, r#"{"kind":"k"}"#);
    }

    #[test]
    fn wit_cost_number_raises_to_matching_input_variants() {
        let cases = [
            wit::CostNumber::PerUnit("100".to_string()),
            wit::CostNumber::Total("1500".to_string()),
            wit::CostNumber::Compound(("5.00".to_string(), "10.00".to_string())),
            wit::CostNumber::PerUnitFromTotal(("150".to_string(), "300".to_string())),
        ];
        for case in &cases {
            match (case, input_cost_number(case)) {
                (wit::CostNumber::PerUnit(v), ffi::InputCostNumber::PerUnit { value }) => {
                    assert_eq!(&value, v);
                }
                (wit::CostNumber::Total(v), ffi::InputCostNumber::Total { value }) => {
                    assert_eq!(&value, v);
                }
                (
                    wit::CostNumber::Compound((p, t)),
                    ffi::InputCostNumber::Compound { per_unit, total },
                ) => {
                    assert_eq!(&per_unit, p);
                    assert_eq!(&total, t);
                }
                (
                    wit::CostNumber::PerUnitFromTotal((p, t)),
                    ffi::InputCostNumber::PerUnitFromTotal { per_unit, total },
                ) => {
                    assert_eq!(&per_unit, p);
                    assert_eq!(&total, t);
                }
                (case, got) => panic!("WIT {case:?} raised to wrong variant: {got:?}"),
            }
        }
    }

    /// WIT 3.4.0 `session.from-entries`: a held directive set answers
    /// queries with no per-call marshaling, and conversion-failing
    /// directives (un-lexable accounts) are dropped like
    /// `builder.query-entries` — observable via `info()`.
    #[test]
    fn session_from_entries_holds_and_queries() {
        use super::SessionState;
        // Round-trip the comprehensive LEDGER through the real load path
        // (parse + book) into WIT directives, then hold them in a session
        // built from that WIT list.
        let loaded = ffi::helpers::load_source(LEDGER);
        let wit_dirs: Vec<wit::Directive> = loaded
            .directives
            .iter()
            .map(|d| directive_from_core(d, 0, "<test>"))
            .collect();
        let n = wit_dirs.len();
        let session = SessionState::from_entries(&wit_dirs);
        assert_eq!(
            session.info().entries.len(),
            n,
            "all well-formed directives must survive the hold"
        );
        let result = session.query("SELECT account, sum(position) GROUP BY account");
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        assert!(!result.rows.is_empty());

        // An un-lexable account drops its directive (mirrors query-entries).
        let bad = directive_from_core(
            &rustledger_core::Directive::Open(rustledger_core::Open::new(
                rustledger_core::naive_date(2024, 1, 1).unwrap(),
                "bad account name",
            )),
            0,
            "<test>",
        );
        let session = SessionState::from_entries(&[bad]);
        assert_eq!(session.info().entries.len(), 0);
    }
}

// ---- importer interface (3.5.0) ------------------------------------------
//
// The `rledger extract` engine over the component boundary (roadmap "import
// over the component boundary"). Content arrives as bytes from the host —
// there is no file to read — so extraction goes through the importer crate's
// content-based entry points (`CsvImporter::extract_string`,
// `OfxImporter::extract_from_string`). The declarative config is ONE
// `importers.toml` entry parsed by the canonical
// `rustledger_importer::toml_entry` schema module shared with the CLI.

use crate::exports::rustledger::ledger::importer as imp;
use rustledger_importer::csv_importer::CsvImporter;
use rustledger_importer::{DetectedFormat, OfxImporter, detect_format, toml_entry};

/// Names of built-in importers that recognize the file. Delegates to the
/// canonical `rustledger_importer::detect_format` — the extension is
/// authoritative when recognized; the content sniff only decides for
/// absent/unrecognized extensions (misnamed downloads).
pub fn import_identify(filename: &str, content: &[u8]) -> Vec<String> {
    match detect_format(filename, content) {
        Some(DetectedFormat::Ofx) => vec!["OFX/QFX".to_string()],
        Some(DetectedFormat::Csv) => vec!["CSV".to_string()],
        None => Vec::new(),
    }
}

/// Infer a CSV mapping; returns an `importers.toml` entry (bare TOML table)
/// that round-trips into [`import_extract`].
pub fn import_infer(_filename: &str, content: &[u8]) -> Result<String, String> {
    let text = std::str::from_utf8(content).map_err(|_| "content is not UTF-8".to_string())?;
    let inferred = rustledger_importer::csv_inference::infer_csv_config(text)
        .ok_or_else(|| "content does not look like parseable CSV".to_string())?;
    toml_entry::entry_toml_from_inferred("inferred", &inferred).map_err(|e| e.to_string())
}

/// Extract directives from statement bytes using a declarative config entry.
///
/// Mirrors the CLI's semantics: `currency` defaults to USD when the entry
/// omits it (the schema's documented default — the CLI applies the same
/// default when neither `--currency` nor the entry names one), and
/// non-UTF-8 content is decoded lossily so
/// a Latin-1 OFX 1.x download degrades to replacement characters in text
/// fields instead of dead-ending a file `identify` just recognized.
pub fn import_extract(
    filename: &str,
    content: &[u8],
    config: &str,
) -> Result<imp::ExtractResult, String> {
    let result = extract_native(filename, content, config)?;
    Ok(imp::ExtractResult {
        entries: result
            .directives
            .iter()
            .map(|d| directive_from_core(d, 0, filename))
            .collect(),
        warnings: result.diagnostics.iter().map(extract_warning).collect(),
    })
}

/// [`import_extract`] with every input row accounted for (WIT 5.1.0,
/// #3398): the same extraction, with each entry's source row and every
/// coded diagnostic.
pub fn import_extract_outcomes(
    filename: &str,
    content: &[u8],
    config: &str,
) -> Result<imp::ExtractOutcomesResult, String> {
    let result = extract_native(filename, content, config)?;
    Ok(imp::ExtractOutcomesResult {
        entries: result
            .directives
            .iter()
            .map(|d| directive_from_core(d, 0, filename))
            .collect(),
        sources: result
            .sources
            .iter()
            .map(|s| s.as_ref().and_then(source_ref))
            .collect(),
        diagnostics: result
            .diagnostics
            .iter()
            .map(|d| imp::ImportDiagnostic {
                code: d.code.code().to_string(),
                status: d.status().as_str().to_string(),
                source: d.source.as_ref().and_then(source_ref),
                entry_index: d.directive.and_then(|i| u32::try_from(i).ok()),
                count: d.count.and_then(|c| u32::try_from(c).ok()),
                message: d.message.clone(),
            })
            .collect(),
    })
}

/// A row locator over the boundary. `None` only for a kind this component
/// does not know how to say (the enum is non-exhaustive).
fn source_ref(source: &rustledger_importer::SourceRef) -> Option<imp::SourceRef> {
    use rustledger_importer::SourceRef;
    match source {
        SourceRef::Row { row, line } => Some(imp::SourceRef::Row(imp::RowSource {
            row: *row,
            line: *line,
        })),
        SourceRef::Transaction { index, id } => {
            Some(imp::SourceRef::Transaction(imp::TransactionSource {
                index: *index,
                id: id.clone(),
            }))
        }
        _ => None,
    }
}

/// The extraction both `extract` and `extract-outcomes` return, with the
/// entry's payee rules applied. One function, so the two cannot differ.
fn extract_native(
    filename: &str,
    content: &[u8],
    config: &str,
) -> Result<rustledger_importer::ImportResult, String> {
    let mut entry = toml_entry::ImporterEntry::from_toml_str(config).map_err(|e| e.to_string())?;
    if entry.preprocess.is_some() {
        return Err(
            "`preprocess` is not available over the component boundary (a WASI \
             component cannot exec): run the preprocessor on the host and pass \
             its output as `content`"
                .to_string(),
        );
    }
    if entry.currency.is_none() {
        entry.currency = Some("USD".to_string());
    }
    // The entry's `[importers.payees]` (#2550), validated before extracting.
    // One entry is all this surface receives, so there is no shared table.
    let payee_rules = entry.payee_rules(None).map_err(|e| e.to_string())?;
    let text = String::from_utf8_lossy(content);

    let mut result = if detect_format(filename, content) == Some(DetectedFormat::Ofx) {
        // OFX needs only account/currency; column mappings don't apply.
        // `account` is required HERE (not defaulted): the builder would
        // otherwise silently target Expenses:Unknown, which is wrong for
        // the asset/liability account a statement belongs to.
        let Some(ref account) = entry.account else {
            return Err("OFX extraction requires `account` in the config entry".to_string());
        };
        let mut builder = rustledger_importer::ImporterConfig::csv().account(account);
        if let Some(ref currency) = entry.currency {
            builder = builder.currency(currency);
        }
        let cfg = builder.build().map_err(|e| e.to_string())?;
        OfxImporter
            .extract_from_string(&text, &cfg)
            .map_err(|e| e.to_string())?
    } else {
        let cfg = toml_entry::build_config_from_entry(&entry).map_err(|e| e.to_string())?;
        CsvImporter
            .extract_string(&text, &cfg)
            .map_err(|e| e.to_string())?
    };

    // After the importer, whose account mappings matched the raw text, as
    // the CLI does.
    payee_rules.apply(&mut result.directives);
    Ok(result)
}

/// An import diagnostic as the structured `error` record (severity
/// `warning`, phase `extract`), the diagnostic shape of every other
/// surface: its import code, the physical line of the CSV row it is about,
/// and the entry it is about (WIT 5.1.0 fills the three; the fields were
/// reserved for them in 3.5.0).
fn extract_warning(diagnostic: &rustledger_importer::ImportDiagnostic) -> wit::Error {
    wit::Error {
        message: diagnostic.message.clone(),
        code: Some(diagnostic.code.code().to_string()),
        filename: None,
        line: diagnostic
            .source
            .as_ref()
            .and_then(rustledger_importer::SourceRef::line),
        column: None,
        field: None,
        entry_index: diagnostic.directive.and_then(|i| u32::try_from(i).ok()),
        severity: "warning".to_string(),
        phase: "extract".to_string(),
    }
}

#[cfg(test)]
mod session_options_tests {
    //! The `from-entries-with-options` carrier (WIT 3.7.0, #1766): a
    //! session rebuilt from another session's `info()` must classify
    //! accounts with the LEDGER's roots, where the options-less
    //! `from_entries` falls back to the defaults. POSSIGN is the exact
    //! observable the L5 note recorded as broken.

    use super::SessionState;

    const RENAMED: &str = "\
option \"name_income\" \"Einnahmen\"
2024-01-01 open Einnahmen:Salary
2024-01-01 open Assets:Bank

2024-01-02 * \"pay\"
  Assets:Bank  100.00 USD
  Einnahmen:Salary
";

    /// The first cell of the first row as the typed numeric value —
    /// exact-variant matching, not a debug-substring proxy (Copilot
    /// review: `contains("-100")` also matches "-1000").
    fn first_number(result: &super::out::QueryResult) -> String {
        match result
            .rows
            .first()
            .and_then(|r| r.first())
            .expect("query returns at least one row")
        {
            super::wit::QueryValue::Number(n) => n.clone(),
            other => panic!("POSSIGN must return query-value::number, got {other:?}"),
        }
    }

    #[test]
    fn with_options_honors_renamed_roots_where_from_entries_defaults() {
        let loaded = SessionState::from_source(RENAMED);
        let info = loaded.info();
        assert!(
            info.errors.is_empty(),
            "fixture must load: {:?}",
            info.errors
        );

        // POSSIGN negates income-rooted accounts; "Einnahmen" is income
        // only when the ledger's renamed roots are carried.
        let query = "SELECT possign(100, 'Einnahmen:Salary')";

        let with_options =
            SessionState::from_entries_with_options(&info.entries, info.options.clone());
        assert_eq!(
            first_number(&with_options.query(query)),
            "-100",
            "renamed income root must POSSIGN-negate"
        );

        let without_options = SessionState::from_entries(&info.entries);
        assert_eq!(
            first_number(&without_options.query(query)),
            "100",
            "options-less entries default the classifier (documented, #1766)"
        );
    }

    /// Empty `name-*` roots are replaced with defaults — a
    /// zero-initialized options record must not silently break every
    /// classification (deep review of #1805).
    #[test]
    fn empty_roots_fall_back_to_defaults() {
        let loaded = SessionState::from_source(RENAMED);
        let info = loaded.info();
        let mut options = info.options.clone();
        options.name_assets = String::new();
        let session = SessionState::from_entries_with_options(&info.entries, options);
        let echoed = session.info().options;
        assert_eq!(echoed.name_assets, "Assets", "empty root falls back");
        assert_eq!(
            echoed.name_income, "Einnahmen",
            "provided roots pass through"
        );
    }

    /// `info()` echoes the provided options — the session is the
    /// canonical carrier, so a host can round-trip them.
    #[test]
    fn info_echoes_provided_options() {
        let loaded = SessionState::from_source(RENAMED);
        let info = loaded.info();
        let session = SessionState::from_entries_with_options(&info.entries, info.options.clone());
        assert_eq!(session.info().options.name_income, "Einnahmen");
        // And the options-less constructor documents its default.
        assert_eq!(
            SessionState::from_entries(&info.entries)
                .info()
                .options
                .name_income,
            "Income"
        );
    }

    /// #1806: `session.clamp` drives classification and the synthesized
    /// summary account names from the HELD options. A ledger renaming its
    /// income root and its `account_previous_earnings` must roll pre-window
    /// income into the configured account — where the options-less
    /// `from_entries` path falls back to beancount defaults.
    #[test]
    fn clamp_honors_held_options_for_classification_and_summaries() {
        const RENAMED_EARNINGS: &str = "\
option \"name_income\" \"Einnahmen\"
option \"name_equity\" \"Eigenkapital\"
option \"account_previous_earnings\" \"Gewinn\"
option \"account_previous_balances\" \"Anfang\"
2023-01-01 open Assets:Bank
2023-01-01 open Einnahmen:Lohn

2023-06-01 * \"pre-window pay\"
  Assets:Bank  100.00 EUR
  Einnahmen:Lohn  -100.00 EUR
";
        let loaded = SessionState::from_source(RENAMED_EARNINGS);
        let info = loaded.info();
        assert!(
            info.errors.is_empty(),
            "fixture must load: {:?}",
            info.errors
        );

        let mentions = |dirs: &[super::wit::Directive], account: &str| {
            dirs.iter().any(|d| {
                matches!(d, super::wit::Directive::Transaction(t)
                    if t.postings.iter().any(|p| p.account == account))
            })
        };

        // Held options: pre-window income (a RENAMED root) rolls up, and
        // the summary legs use the configured equity accounts.
        let held = SessionState::from_entries_with_options(&info.entries, info.options.clone());
        let clamped = held.clamp("2024-01-01", "2024-12-31");
        assert!(
            mentions(&clamped, "Eigenkapital:Gewinn"),
            "renamed income must roll into the configured earnings account"
        );
        assert!(
            mentions(&clamped, "Eigenkapital:Anfang"),
            "opening balance must use the configured contra account"
        );
        assert!(
            !mentions(&clamped, "Equity:Opening-Balances")
                && !mentions(&clamped, "Equity:Earnings:Previous"),
            "no hardcoded default summary accounts on a renamed ledger"
        );

        // Options-less path: same entries, but classification falls back to
        // defaults, so the renamed `Einnahmen` root is NOT income and no
        // earnings rollup is synthesized.
        let defaulted = SessionState::from_entries(&info.entries);
        let clamped = defaulted.clamp("2024-01-01", "2024-12-31");
        assert!(
            !mentions(&clamped, "Eigenkapital:Gewinn")
                && !mentions(&clamped, "Equity:Earnings:Previous"),
            "default classifier does not treat Einnahmen as income, so no earnings summary"
        );
    }
}

#[cfg(test)]
mod session_format_tests {
    //! `session.format` (WIT 3.8.0, #1766): render the held entries
    //! honoring the ledger's display precision. The distinguishing
    //! observable: an option precision WIDER than every written amount —
    //! inference alone can never produce it, so padding to it proves the
    //! held options reached the renderer.

    use super::SessionState;

    /// `USD:0.001` (3dp) is wider than the written 2dp, so the padded
    /// third decimal can only come from the option.
    const PRECISION_LEDGER: &str = "\
option \"display_precision\" \"USD:0.001\"
2024-01-01 open Assets:Bank
2024-01-15 balance Assets:Bank  100.50 USD
";

    #[test]
    fn format_pads_to_display_precision_option() {
        let session = SessionState::from_source(PRECISION_LEDGER);
        let info = session.info();
        assert!(
            info.errors.is_empty(),
            "fixture must load: {:?}",
            info.errors
        );
        let text = session.format().expect("held entries render");
        assert!(
            text.contains("2024-01-15 balance Assets:Bank 100.500 USD\n"),
            "option 3dp must pad the written 2dp amount, got:\n{text}"
        );
    }

    /// Held options' `tolerance_multiplier` reaches the padding a query
    /// inserts (#2901): under 2 a 0.03 difference against `balance 100.00`
    /// is within tolerance and nothing is padded. A value that is not a
    /// decimal is reported and replaced by the default, and `info()` echoes
    /// the value used.
    #[test]
    fn test_from_entries_with_options_uses_and_reports_the_tolerance_multiplier() {
        let loaded = SessionState::from_source(
            "2024-01-01 open Assets:A\n2024-01-01 open Equity:O\n\
             2024-01-02 * \"x\"\n  Assets:A  99.97 USD\n  Equity:O  -99.97 USD\n\
             2024-01-03 pad Assets:A Equity:O\n2024-01-10 balance Assets:A 100.00 USD\n",
        );
        let info = loaded.info();
        let padding = |state: &SessionState| {
            let result =
                state.query("SELECT sum(number) WHERE flag = 'P' AND account = 'Assets:A'");
            format!("{:?}", result.rows)
        };
        let with = |multiplier: &str| {
            let mut options = info.options.clone();
            options.inferred_tolerance_multiplier = multiplier.to_string();
            SessionState::from_entries_with_options(&info.entries, options)
        };

        let wide = with("2");
        assert!(wide.errors.is_empty(), "{:?}", wide.errors);
        assert_eq!(wide.info().options.inferred_tolerance_multiplier, "2");
        let default = with("0.5");
        assert_ne!(
            padding(&wide),
            padding(&default),
            "2 pads nothing, 0.5 pads 0.03"
        );

        let invalid = with("two");
        assert_eq!(invalid.errors.len(), 1, "{:?}", invalid.errors);
        assert!(
            invalid.errors[0]
                .message
                .contains("invalid tolerance_multiplier \"two\""),
            "{:?}",
            invalid.errors
        );
        // The code the loader gives the same value in a ledger.
        let mut loader = rustledger_loader::Options::new();
        loader.set("tolerance_multiplier", "two");
        assert_eq!(
            invalid.errors[0].code.as_deref(),
            Some(loader.warnings[0].code),
            "{:?}",
            invalid.errors
        );
        assert_eq!(invalid.errors[0].code.as_deref(), Some("E7002"));
        assert_eq!(invalid.info().options.inferred_tolerance_multiplier, "0.5");
        assert_eq!(padding(&invalid), padding(&default));

        let empty = with("");
        assert!(empty.errors.is_empty(), "{:?}", empty.errors);
        assert_eq!(empty.info().options.inferred_tolerance_multiplier, "0.5");
    }

    /// The round-trip that motivated the whole options carrier: a session
    /// rebuilt from another session's `info()` formats identically WITH
    /// the options, and falls back to entry-inferred precision without.
    #[test]
    fn from_entries_with_options_carries_display_precision() {
        let loaded = SessionState::from_source(PRECISION_LEDGER);
        let info = loaded.info();
        assert!(
            info.options
                .display_precision
                .contains(&("USD".to_string(), 3)),
            "loader must derive 3 digits from USD:0.001, got {:?}",
            info.options.display_precision
        );

        let with_options =
            SessionState::from_entries_with_options(&info.entries, info.options.clone());
        let text = with_options.format().expect("held entries render");
        assert!(
            text.contains("2024-01-15 balance Assets:Bank 100.500 USD\n"),
            "held options must pad to 3dp, got:\n{text}"
        );

        let without_options = SessionState::from_entries(&info.entries);
        let text = without_options.format().expect("held entries render");
        assert!(
            text.contains("2024-01-15 balance Assets:Bank 100.50 USD\n"),
            "options-less entries keep the entry-inferred 2dp, got:\n{text}"
        );
    }

    /// #2911: a host-supplied `booking-method` the loader would reject (a
    /// lowercase `fifo`) is reported as a session error and replaced by the
    /// default, so it cannot silently change what the session realizes with;
    /// a valid or empty one is not an error, and `info()` echoes the method
    /// used.
    #[test]
    fn test_from_entries_with_options_reports_an_invalid_booking_method() {
        let info = SessionState::from_source(PRECISION_LEDGER).info();
        let with = |method: &str| {
            let mut options = info.options.clone();
            options.booking_method = method.to_string();
            SessionState::from_entries_with_options(&info.entries, options)
        };

        let valid = with("FIFO");
        assert!(valid.errors.is_empty(), "{:?}", valid.errors);
        assert_eq!(valid.info().options.booking_method, "FIFO");

        let empty = with("");
        assert!(empty.errors.is_empty(), "{:?}", empty.errors);
        assert_eq!(empty.info().options.booking_method, "STRICT");

        // Lowercase, or a space on either side: each is what the loader
        // rejects (as beancount does), quoted exactly as the host sent it.
        for sent in ["fifo", "FIFO ", " FIFO"] {
            let rejected = with(sent);
            assert_eq!(rejected.errors.len(), 1, "{sent:?}: {:?}", rejected.errors);
            assert!(
                rejected.errors[0]
                    .message
                    .contains(&format!("invalid booking_method {sent:?}")),
                "{sent:?}: {:?}",
                rejected.errors
            );
            assert_eq!(
                rejected.errors[0].code.as_deref(),
                Some("E7002"),
                "{sent:?}: {:?}",
                rejected.errors
            );
            assert_eq!(rejected.info().options.booking_method, "STRICT", "{sent:?}");
        }
    }

    /// #2911, #2929: a session from a file whose `booking_method` was
    /// rejected still runs the host's session plugins, lists the option's
    /// E7002 among its errors (`info()`) and not the refusal as well, and its
    /// queries refuse, listing the refusal in the E7002's place
    /// (`Ledger::query_option_errors`).
    #[test]
    fn test_from_file_invalid_booking_method_refuses_queries_only() {
        const E7002: &str = "Invalid value \"fifo\" for option \"booking_method\"";
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("main.beancount");
        std::fs::write(
            &path,
            "option \"booking_method\" \"fifo\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Income:Salary\n\
             2024-01-02 * \"pay\"\n  Assets:Cash  100 USD\n  Income:Salary\n",
        )
        .expect("write");
        let session = SessionState::from_file(
            path.to_str().expect("utf-8"),
            true,
            &["check_commodity".to_string()],
        );
        // The session plugin ran (its finding is listed), which it would not
        // over a load error, and the refusal is not among the errors.
        assert!(
            session
                .errors
                .iter()
                .any(|e| e.message.contains("Missing Commodity")),
            "the session plugin must run: {:?}",
            session.errors
        );
        let listed = |errors: &[super::wit::Error]| {
            (
                errors
                    .iter()
                    .filter(|e| e.message.starts_with(E7002))
                    .count(),
                errors
                    .iter()
                    .filter(|e| e.message.contains("is not a booking method"))
                    .count(),
            )
        };
        assert_eq!(
            listed(&session.info().errors),
            (1, 0),
            "the E7002, not the refusal: {:?}",
            session.errors
        );
        let result = session.query("SELECT narration");
        assert!(result.columns.is_empty(), "{result:?}");
        assert_eq!(listed(&result.errors), (0, 1), "{result:?}");
    }

    /// Commodity `precision:` metadata travels IN the held entries (it is
    /// a directive, not an option), so even the options-less path honors
    /// it — and it wins over the option, same precedence as the loader
    /// (pinned currency-by-currency in
    /// `rustledger_core::display_context`'s precedence test).
    #[test]
    fn commodity_precision_metadata_survives_the_entries_round_trip() {
        const LEDGER: &str = "\
option \"display_precision\" \"USD:0.1\"
2024-01-01 commodity USD
  precision: 4
2024-01-01 open Assets:Bank
2024-01-15 balance Assets:Bank  100.50 USD
";
        let loaded = SessionState::from_source(LEDGER);
        let info = loaded.info();
        assert!(
            info.errors.is_empty(),
            "fixture must load: {:?}",
            info.errors
        );
        for session in [
            &loaded,
            &SessionState::from_entries_with_options(&info.entries, info.options.clone()),
            &SessionState::from_entries(&info.entries),
        ] {
            let text = session.format().expect("held entries render");
            assert!(
                text.contains("2024-01-15 balance Assets:Bank 100.5000 USD\n"),
                "commodity metadata 4dp must win everywhere, got:\n{text}"
            );
        }
    }
}

#[cfg(test)]
mod importer_tests {
    use super::*;

    const CSV: &str =
        "Date,Description,Amount\n2026-07-01,Coffee Shop,-4.50\n2026-07-02,Salary,2500.00\n";
    const OFX: &str = "OFXHEADER:100\nDATA:OFXSGML\n\n<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS>\n<CURDEF>USD\n<BANKTRANLIST>\n<STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20260701<TRNAMT>-4.50<FITID>1<NAME>Coffee</STMTTRN>\n</BANKTRANLIST></STMTRS></STMTTRNRS></BANKMSGSRSV1></OFX>\n";

    #[test]
    fn identify_by_extension_and_sniff() {
        assert_eq!(import_identify("bank.csv", CSV.as_bytes()), vec!["CSV"]);
        assert_eq!(import_identify("bank.qfx", OFX.as_bytes()), vec!["OFX/QFX"]);
        // Misnamed OFX download: content sniff catches it.
        assert_eq!(
            import_identify("statement.txt", OFX.as_bytes()),
            vec!["OFX/QFX"]
        );
        // Headerless junk matches nothing.
        assert!(import_identify("blob.bin", &[0u8, 159, 146, 150]).is_empty());
    }

    /// The extract -> dedup -> format-loaded loop a host review UI runs.
    #[test]
    fn dedup_flags_and_format_loaded_close_the_loop() {
        let config = "name = \"x\"\naccount = \"Assets:Bank\"\ndate_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\n";
        let first = import_extract("bank.csv", CSV.as_bytes(), config).expect("extracts");
        assert_eq!(first.entries.len(), 2);

        // Re-importing the same statement into a session holding it:
        // every entry is a duplicate; an empty session flags nothing.
        let held = SessionState::from_entries(&first.entries);
        assert_eq!(held.dedup(&first.entries), vec![true, true]);
        let empty = SessionState::from_entries(&[]);
        assert_eq!(empty.dedup(&first.entries), vec![false, false]);

        // A fuzzy near-miss agrees with the canonical matcher: same
        // date/amount, lightly-reworded narration is still a duplicate.
        let mut reworded = first.entries.clone();
        if let wit::Directive::Transaction(t) = &mut reworded[0] {
            t.narration = Some("Coffee Shop purchase".to_string());
        }
        assert_eq!(held.dedup(&reworded), vec![true, true]);

        // The WIT contract for `session.dedup` (3.13.0), claim by claim.
        // Held transactions are a multiset: two identical candidates against
        // one held entry flag only the first.
        let one = SessionState::from_entries(&first.entries[..1]);
        let twice = vec![first.entries[0].clone(), first.entries[0].clone()];
        assert_eq!(one.dedup(&twice), vec![true, false]);
        // Another first-posting commodity is a different transaction.
        let mut other_ccy = first.entries[..1].to_vec();
        if let wit::Directive::Transaction(t) = &mut other_ccy[0]
            && let Some(units) = t.postings[0].units.as_mut()
        {
            units.currency = "XYZ".to_string();
        }
        assert_eq!(one.dedup(&other_ccy), vec![false]);
        // A shared `^ofx-`/`^csv-` id link with the same first-posting money
        // flags a candidate whatever its text says.
        let mut linked = first.entries[..1].to_vec();
        if let wit::Directive::Transaction(t) = &mut linked[0] {
            t.links.push("csv-tx1".to_string());
        }
        let held_linked = SessionState::from_entries(&linked);
        let mut renamed = linked.clone();
        if let wit::Directive::Transaction(t) = &mut renamed[0] {
            t.narration = Some("Completely different text".to_string());
        }
        assert_eq!(held_linked.dedup(&renamed), vec![true]);

        // The extracted entries render to canonical text a host can write
        // into the ledger file.
        let text = format_loaded(&first.entries, false).expect("renders");
        assert!(text.contains("Assets:Bank"), "{text}");
        assert!(text.contains("2026-07-01"), "{text}");
    }

    /// The extension is authoritative: a CSV whose narration mentions
    /// "<OFX" must stay on the CSV path (review finding — the sniff must
    /// not override an explicit extension).
    #[test]
    fn csv_extension_beats_ofx_looking_content() {
        let csv = "Date,Description,Amount\n2026-07-01,REFUND <OFX PORTAL>,-4.50\n";
        assert_eq!(import_identify("bank.csv", csv.as_bytes()), vec!["CSV"]);
        let config = "name = \"x\"\naccount = \"Assets:Bank\"\ndate_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\n";
        let result = import_extract("bank.csv", csv.as_bytes(), config).expect("CSV path");
        assert_eq!(result.entries.len(), 1);
    }

    /// Currency defaults to USD (the schema's documented default), so an
    /// entry with only account works over the component exactly like the
    /// CLI, where the --currency flag default supplies it.
    #[test]
    fn currency_defaults_to_usd() {
        let config = "name = \"ofx\"\naccount = \"Assets:Checking\"\n";
        let result = import_extract("bank.ofx", OFX.as_bytes(), config).expect("extracts");
        assert_eq!(result.entries.len(), 1);
    }

    /// Latin-1 OFX (CHARSET:1252, the OFX 1.x default many banks emit) is
    /// decoded lossily instead of dead-ending a file identify recognized.
    #[test]
    fn latin1_ofx_extracts_lossily() {
        let mut bytes = OFX.replace("Coffee", "Entr~e").into_bytes();
        let idx = bytes.iter().position(|&b| b == b'~').expect("marker");
        bytes[idx] = 0xE9; // \u{e9} in Latin-1 (Entree with an accent) — invalid UTF-8
        assert_eq!(import_identify("bank.ofx", &bytes), vec!["OFX/QFX"]);
        let config = "name = \"ofx\"\naccount = \"Assets:Checking\"\ncurrency = \"USD\"\n";
        let result = import_extract("bank.ofx", &bytes, config).expect("lossy decode extracts");
        assert_eq!(result.entries.len(), 1);
    }

    /// The infer -> extract loop a GUI host runs: infer a mapping, append
    /// account/currency, extract with it.
    #[test]
    fn infer_round_trips_into_extract() {
        let config = import_infer("bank.csv", CSV.as_bytes()).expect("inferable");
        let config = format!("{config}account = \"Assets:Bank\"\ncurrency = \"USD\"\n");
        let result = import_extract("bank.csv", CSV.as_bytes(), &config).expect("extracts");
        assert_eq!(result.entries.len(), 2);
        let wit::Directive::Transaction(txn) = &result.entries[0] else {
            panic!("expected a transaction");
        };
        assert!(txn.postings.iter().any(|p| p.account == "Assets:Bank"));
        // Extracted entries carry the statement filename as provenance.
        assert_eq!(txn.meta.filename, "bank.csv");
    }

    #[test]
    fn extract_ofx_needs_only_account_and_currency() {
        let config = "name = \"ofx\"\naccount = \"Assets:Checking\"\ncurrency = \"USD\"\n";
        let result = import_extract("bank.ofx", OFX.as_bytes(), config).expect("extracts");
        assert_eq!(result.entries.len(), 1);
    }

    /// OFX without `account` is an error, not a silent import into the
    /// builder's Expenses:Unknown default (review comment).
    #[test]
    fn extract_ofx_without_account_is_rejected() {
        let err =
            import_extract("bank.ofx", OFX.as_bytes(), "name = \"ofx\"").expect_err("rejects");
        assert!(err.contains("account"), "{err}");
    }

    /// `preprocess` cannot exec inside a component — reject with guidance.
    #[test]
    fn extract_rejects_preprocess_entries() {
        let config = "name = \"pdf\"\naccount = \"Assets:Bank\"\npreprocess = [\"pdftotext\"]";
        let err = import_extract("x.csv", CSV.as_bytes(), config).expect_err("rejects");
        assert!(err.contains("host"), "{err}");
    }

    /// An entry's `[importers.payees]` (#2550) rewrites the payee over the
    /// component too, for CSV and OFX, leaving the narration as it was; a
    /// pattern that cannot compile is an error naming the entry.
    #[test]
    fn extract_applies_the_entry_payee_table() {
        let config = "name = \"x\"\naccount = \"Assets:Bank\"\ndate_column = \"Date\"\n\
            narration_column = \"Description\"\namount_column = \"Amount\"\n\
            [payees]\n\"/^coffee/\" = \"Cafe\"\n";
        let payees = |result: &imp::ExtractResult| -> Vec<(Option<String>, Option<String>)> {
            result
                .entries
                .iter()
                .filter_map(|d| match d {
                    wit::Directive::Transaction(t) => Some((t.payee.clone(), t.narration.clone())),
                    _ => None,
                })
                .collect()
        };
        let csv = import_extract("bank.csv", CSV.as_bytes(), config).expect("extracts");
        assert_eq!(
            payees(&csv)[0],
            (Some("Cafe".to_string()), Some("Coffee Shop".to_string()))
        );
        assert_eq!(payees(&csv)[1].0, None, "no rule matches Salary");

        let ofx_config =
            "name = \"o\"\naccount = \"Assets:Bank\"\n[payees]\n\"coffee\" = \"Cafe\"\n";
        let ofx = import_extract("bank.ofx", OFX.as_bytes(), ofx_config).expect("extracts");
        assert_eq!(payees(&ofx)[0].0.as_deref(), Some("Cafe"));

        let bad = "name = \"o\"\naccount = \"Assets:Bank\"\n[payees]\n\"/(/\" = \"Cafe\"\n";
        let err = import_extract("bank.ofx", OFX.as_bytes(), bad).expect_err("rejects");
        assert!(err.contains("importer 'o': [importers.payees]"), "{err}");
    }

    #[test]
    fn extract_rejects_malformed_config() {
        assert!(import_extract("bank.csv", CSV.as_bytes(), "not = [valid").is_err());
        // Missing `name` is a schema violation, same as the CLI.
        assert!(import_extract("bank.csv", CSV.as_bytes(), "account = \"Assets:Bank\"").is_err());
    }
}

/// `session.returns` (WIT 3.9.0, #1847): the returns engine over the boundary.
#[cfg(test)]
mod returns_tests {
    use super::SessionState;

    const LEDGER: &str = "\
option \"operating_currency\" \"USD\"
2020-01-01 open Assets:Invest:Broker
2020-01-01 open Assets:Cash
2020-01-01 open Income:Dividends

2020-01-01 * \"Buy 10 ACME\"
  Assets:Invest:Broker  10 ACME {100 USD}
  Assets:Cash

2020-07-01 * \"Dividend\"
  Assets:Cash  20 USD
  Income:Dividends

2021-01-01 price ACME  120 USD
";

    fn scope_args() -> (Vec<String>, Vec<String>) {
        (
            vec!["Assets:Invest".to_string()],
            vec!["Income".to_string()],
        )
    }

    /// Drift guard (canonical-function discipline): `session.returns` must equal
    /// [`rustledger_query::scope_returns`] over the same interpolated, pad-expanded
    /// stream. That helper is the SAME composition the CLI's `report returns`
    /// calls, so equality here pins the component against the CLI's returns path
    /// — not merely against a private copy of the engine wiring.
    #[test]
    fn returns_matches_shared_helper() {
        let state = SessionState::from_source(LEDGER);
        assert!(
            state.info().errors.is_empty(),
            "fixture must load: {:?}",
            state.info().errors
        );
        let (inv, inc) = scope_args();

        let via = state
            .returns(&inv, &inc, "USD", "2021-01-01")
            .expect("returns computes");

        // The shared helper both surfaces route through (CLI report_returns and
        // session.returns), so agreement here == CLI parity, not a self-check.
        let padded = rustledger_booking::merge_with_padding(&state.directives, state.padding);
        let scope = rustledger_returns::Scope::new(inv, inc);
        let end = "2021-01-01".parse().expect("date");
        let shared = rustledger_query::scope_returns(&padded, &scope, "USD", end)
            .expect("shared helper computes");

        // Decimal fields (rust_decimal → deterministic) are exact strings.
        assert_eq!(via.cash_flows, u32::try_from(shared.cash_flows).unwrap());
        assert_eq!(via.invested, shared.invested.to_string());
        assert_eq!(via.distributions, shared.distributions.to_string());
        assert_eq!(via.current_value, shared.current_value.to_string());
        // Rates are the same in-process computation, so identical; compare with
        // a tolerance anyway (clippy forbids exact float `==`).
        let same_rate = |a: Option<f64>, b: Option<f64>| match (a, b) {
            (Some(x), Some(y)) => (x - y).abs() < 1e-12,
            (None, None) => true,
            _ => false,
        };
        assert!(same_rate(via.money_weighted, shared.money_weighted));
        assert!(same_rate(via.time_weighted, shared.time_weighted));

        // Value anchors (numeric parse tolerates 1000 vs 1000.00 formatting).
        assert!((via.invested.parse::<f64>().unwrap() - 1000.0).abs() < 1e-9);
        assert!((via.current_value.parse::<f64>().unwrap() - 1200.0).abs() < 1e-9);
        assert!(
            via.money_weighted.is_some_and(|r| r > 0.0),
            "a held gain must yield a positive money-weighted return, got {:?}",
            via.money_weighted
        );
    }

    /// Empty `currency` falls back to the ledger's first `operating_currency`,
    /// matching the CLI's `--currency`-optional behavior.
    #[test]
    fn returns_currency_falls_back_to_operating() {
        let state = SessionState::from_source(LEDGER);
        let (inv, inc) = scope_args();
        let explicit = state.returns(&inv, &inc, "USD", "2021-01-01").unwrap();
        let fallback = state.returns(&inv, &inc, "", "2021-01-01").unwrap();
        assert_eq!(explicit.invested, fallback.invested);
        assert_eq!(explicit.current_value, fallback.current_value);
        // Same computation, so the money-weighted rate matches (tolerance
        // comparison — clippy forbids exact float `==`).
        match (explicit.money_weighted, fallback.money_weighted) {
            (Some(a), Some(b)) => assert!((a - b).abs() < 1e-12),
            (None, None) => {}
            other => panic!("currency fallback changed the rate: {other:?}"),
        }
    }

    #[test]
    fn returns_rejects_bad_end_date() {
        let state = SessionState::from_source(LEDGER);
        let (inv, inc) = scope_args();
        assert!(state.returns(&inv, &inc, "USD", "").is_err());
        assert!(state.returns(&inv, &inc, "USD", "not-a-date").is_err());
    }

    #[test]
    fn returns_errors_without_reporting_currency() {
        // No `operating_currency` and an empty `currency` arg → actionable error
        // rather than a return silently reported in the wrong currency.
        const NO_CCY: &str = "\
2020-01-01 open Assets:Invest:Broker
2020-01-01 open Assets:Cash
2020-01-01 * \"Buy\"
  Assets:Invest:Broker  10 ACME {100 USD}
  Assets:Cash
2021-01-01 price ACME  120 USD
";
        let state = SessionState::from_source(NO_CCY);
        let (inv, inc) = scope_args();
        let err = state.returns(&inv, &inc, "", "2021-01-01").unwrap_err();
        assert!(err.contains("reporting currency"), "got: {err}");
    }

    #[test]
    fn returns_proceeds_over_recovered_load_error() {
        // Like the CLI report (beancount/fava model), returns does NOT refuse on
        // a recovered load error — it computes over the held directives, and the
        // error surfaces separately via info().errors. Here a garbage line is a
        // recovered parse error with no investment activity, so returns is a clean
        // (empty) result, not an Err.
        const PARSE_ERR: &str = "\
option \"operating_currency\" \"USD\"
2020-01-01 open Assets:Invest:Broker
this line is not a valid directive @#$
";
        let state = SessionState::from_source(PARSE_ERR);
        assert!(!state.info().errors.is_empty(), "fixture must load-error");
        let (inv, inc) = scope_args();
        assert!(
            state.returns(&inv, &inc, "USD", "2021-01-01").is_ok(),
            "a recovered parse error must not block the report (errors are in info())"
        );
    }

    #[test]
    fn returns_tolerates_in_scope_booking_error() {
        // A booking-FAILED transaction (selling 10 units when only 5 were bought,
        // empty cost forcing a lot match) is re-merged into the held directives
        // UN-booked — the common state of imported brokerage data. Returns value
        // NET UNITS at market (never cost-basis lots), so this must NOT trap and
        // must NOT refuse the report: the over-sell nets to −5 ACME, valued at the
        // terminal price (−5 × 120 = −600). The booking error still surfaces via
        // info().errors; `rledger check` remains the validator (see #1850). Without
        // the net-units rewrite this native test would ABORT in the lot-matching
        // booking engine.
        const OVERSELL: &str = "\
option \"operating_currency\" \"USD\"
2020-01-01 open Assets:Invest:Broker
2020-01-01 open Assets:Cash
2020-01-01 * \"Buy 5 ACME\"
  Assets:Invest:Broker  5 ACME {100 USD}
  Assets:Cash
2020-06-01 * \"Sell 10 — more than held\"
  Assets:Invest:Broker  -10 ACME {}
  Assets:Cash  1000 USD
2021-01-01 price ACME  120 USD
";
        let state = SessionState::from_source(OVERSELL);
        assert!(
            !state.info().errors.is_empty(),
            "over-sell must surface as a booking load error"
        );
        let (inv, inc) = scope_args();
        let r = state
            .returns(&inv, &inc, "USD", "2021-01-01")
            .expect("net-units returns tolerate an in-scope over-sell");
        assert_eq!(r.current_value, "-600", "net −5 ACME × 120");
    }

    #[test]
    fn returns_from_entries_oversell_tolerated_not_traps() {
        // A `from_entries` session holds directives UN-booked with `errors:
        // vec![]`, so no load-error guard is involved at all. Returns value net
        // units at market, so an over-sell (reduce 10 of an empty-cost lot only 5
        // were bought into) nets to −5 ACME and is valued at the terminal price
        // (−5 × 120 = −600) — compute_returns, hence returns(), yields a clean Ok,
        // never a trap or refusal. This native test would abort without the
        // net-units rewrite (see #1850).
        use rustledger_core::{Amount, CostNumber, CostSpec, Decimal, Posting, Price, Transaction};
        let dt = |m, day| rustledger_core::naive_date(2020, m, day).unwrap();
        let buy = Transaction::new(dt(1, 1), "buy")
            .with_synthesized_posting(
                Posting::new(
                    "Assets:Invest:Broker",
                    Amount::new(Decimal::from(5), "ACME"),
                )
                .with_cost(
                    CostSpec::empty()
                        .with_number(CostNumber::PerUnit {
                            value: Decimal::from(100),
                        })
                        .with_currency("USD"),
                ),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(Decimal::from(-500), "USD"),
            ));
        let sell = Transaction::new(dt(6, 1), "oversell")
            .with_synthesized_posting(
                Posting::new(
                    "Assets:Invest:Broker",
                    Amount::new(Decimal::from(-10), "ACME"),
                )
                .with_cost(CostSpec::empty()),
            )
            .with_synthesized_posting(Posting::new(
                "Assets:Cash",
                Amount::new(Decimal::from(1000), "USD"),
            ));
        let price = Price::new(dt(12, 31), "ACME", Amount::new(Decimal::from(120), "USD"));
        let core = [
            rustledger_core::Directive::Transaction(buy),
            rustledger_core::Directive::Transaction(sell),
            rustledger_core::Directive::Price(price),
        ];
        let wit: Vec<_> = core
            .iter()
            .map(|d| super::directive_from_core(d, 0, "<test>"))
            .collect();
        let state = SessionState::from_entries(&wit);
        // from_entries carries no load errors; net-units tolerance is what matters.
        assert!(state.info().errors.is_empty());
        let (inv, inc) = scope_args();
        let r = state
            .returns(&inv, &inc, "USD", "2020-12-31")
            .expect("net-units returns tolerate an un-booked from_entries over-sell");
        assert_eq!(r.current_value, "-600", "net −5 ACME × 120");
    }
}

#[cfg(test)]
mod format_policy_tests {
    use super::SessionState;

    /// Both grouping tiers, over the FFI `session.format` surface.
    ///
    /// This surface honors `render_commas` and per-commodity `render_commas:`
    /// declarations — deliberately, per the doc on `SessionState::format`: the
    /// session holds the ledger's options, and the boundary a machine consumer
    /// crosses here is the PARSER, whose grammar admits grouped numerals.
    ///
    /// Nothing verified it. Deleting the flag from this path used to pass the
    /// entire workspace suite, because the construction was a second private
    /// copy of the loader's `build_display_context` and no test rendered
    /// through it. `DisplayContext::from_directives` now takes the flag as a
    /// parameter, so dropping it is a compile error rather than a silent
    /// downgrade — and this pins the behavior itself.
    const LEDGER: &str = "\
option \"render_commas\" \"TRUE\"

2024-01-01 commodity USD
2024-01-01 commodity JPY
  render_commas: FALSE

2024-01-01 open Assets:Bank
2024-01-01 open Assets:Yen
2024-01-01 open Equity:Open

2024-02-01 * \"big usd\"
  Assets:Bank    1234567.89 USD
  Equity:Open   -1234567.89 USD

2024-02-02 * \"big jpy\"
  Assets:Yen     9876543 JPY
  Equity:Open   -9876543 JPY
";

    #[test]
    fn format_honors_both_grouping_tiers() {
        let out = SessionState::from_source(LEDGER)
            .format()
            .expect("format succeeds");

        assert!(
            out.contains("1,234,567.89"),
            "the ledger-wide render_commas must group USD; got:\n{out}",
        );
        // The per-commodity opt-OUT is the half a global-only implementation
        // passes anyway, so it is the one that matters here.
        assert!(
            out.contains("9876543 JPY"),
            "JPY declares render_commas: FALSE and must stay ungrouped; got:\n{out}",
        );
        assert!(
            !out.contains("9,876,543"),
            "JPY was grouped despite its own declaration; got:\n{out}",
        );
    }

    /// Without `render_commas`, nothing groups — so the assertions above pin
    /// the OPTION rather than "this surface always groups".
    #[test]
    fn format_leaves_an_undeclared_ledger_ungrouped() {
        let plain = LEDGER.replace("option \"render_commas\" \"TRUE\"\n", "");
        let out = SessionState::from_source(&plain)
            .format()
            .expect("format succeeds");
        assert!(
            out.contains("1234567.89") && !out.contains("1,234,567.89"),
            "an undeclared ledger must not group; got:\n{out}",
        );
    }
}

#[cfg(test)]
mod account_type_tests {
    use super::SessionState;

    /// A renamed root classifies through the ledger's own names (#1964).
    ///
    /// `util.get-account-type` hardcodes the English roots, so it answers
    /// `unknown` for `Depenses:Food` while `report balsheet` — going through
    /// `AccountTypes`, the canonical — classifies it as Expenses. Two answers
    /// for one ledger depending on which surface is asked. This pins that the
    /// session agrees with the reports.
    const RENAMED: &str = "\
option \"name_expenses\" \"Depenses\"

2024-01-01 open Assets:Bank
2024-01-01 open Depenses:Food

2024-02-01 * \"lunch\"
  Depenses:Food   10.00 USD
  Assets:Bank    -10.00 USD
";

    #[test]
    fn account_type_honors_a_renamed_root() {
        let session = SessionState::from_source(RENAMED);
        assert_eq!(
            session.account_type("Depenses:Food"),
            "expenses",
            "the configured root must classify as Expenses",
        );

        // Non-vacuity, and the actual bug: the ledger-free utility cannot see
        // the rename, so it disagrees. If this ever starts returning
        // "Expenses" the utility gained ledger awareness and the two surfaces
        // no longer need separating.
        assert_eq!(
            super::get_account_type("Depenses:Food"),
            "unknown",
            "util.get-account-type is ledger-free and cannot see the rename",
        );
    }

    #[test]
    fn account_type_still_answers_for_default_roots() {
        let session = SessionState::from_source(RENAMED);
        assert_eq!(session.account_type("Assets:Bank"), "assets");
        // `Expenses:` is NOT a root on this ledger — it was renamed away, so
        // the canonical rejects it. Pins that the method reads the config
        // rather than accepting both spellings.
        assert_eq!(
            session.account_type("Expenses:Food"),
            "unknown",
            "the English root is not configured on this ledger",
        );
    }

    #[test]
    fn account_type_rejects_an_unknown_root() {
        let session = SessionState::from_source(RENAMED);
        assert_eq!(session.account_type("Nonsense:Thing"), "unknown");
    }
}

#[cfg(test)]
mod global_booking_method_tests {
    //! #2386: every component query path realizes `BALANCES` with the
    //! ledger's `option "booking_method"`, not a hardcoded default.
    //!
    //! Under a global NONE the sale at `{90 USD}`, a cost no lot has, books as
    //! its own `-2 X {90 USD}` lot (beancount 3.2.3 holds the same). Replayed
    //! under STRICT it reads as a reduction that finds no lot, and `BALANCES`
    //! failed with "No matching lot".

    use super::SessionState;

    const GLOBAL_NONE: &str = "\
option \"booking_method\" \"NONE\"
2020-01-01 open Assets:Stock
2020-01-01 open Assets:Cash
2020-01-02 * \"buy\"
  Assets:Stock  5 X {100 USD}
  Assets:Cash  -500 USD
2020-01-03 * \"sell at a cost no lot has\"
  Assets:Stock  -2 X {90 USD}
  Assets:Cash   180 USD
";

    fn assert_both_lots(result: &super::out::QueryResult, surface: &str) {
        assert!(
            result.errors.is_empty(),
            "{surface}: BALANCES must not error: {:?}",
            result.errors
        );
        let rows = format!("{:?}", result.rows);
        for number in ["\"100\"", "\"90\"", "\"-2\"", "\"5\""] {
            assert!(
                rows.contains(number),
                "{surface}: BALANCES must hold 5 X {{100 USD}} and -2 X {{90 USD}}, \
                 missing {number}: {rows}"
            );
        }
    }

    #[test]
    fn query_realizes_with_the_global_booking_method() {
        assert_both_lots(&super::query(GLOBAL_NONE, "BALANCES"), "query");
    }

    #[test]
    fn batch_realizes_with_the_global_booking_method() {
        let batch = super::batch(GLOBAL_NONE, &["BALANCES".to_owned()]);
        assert_both_lots(&batch.queries[0], "batch");
    }

    #[test]
    fn session_realizes_with_the_global_booking_method() {
        let session = SessionState::from_source(GLOBAL_NONE);
        assert_both_lots(&session.query("BALANCES"), "session");
    }
}

/// A session keeps the tables its `CREATE TABLE`s make for its later queries
/// (#2579). Each `query` built a fresh executor, so a table was gone by the
/// next call.
#[cfg(test)]
mod session_created_tables {
    use super::SessionState;

    const LEDGER: &str = "2024-01-01 open Assets:Cash\n\
        2024-01-01 open Expenses:Food\n\
        2024-01-02 * \"lunch\"\n  Expenses:Food  10 USD\n  Assets:Cash\n";

    fn ok(result: &super::out::QueryResult, query: &str) {
        assert!(result.errors.is_empty(), "{query}: {:?}", result.errors);
    }

    #[test]
    fn a_table_made_by_one_query_is_there_for_the_next() {
        let session = SessionState::from_source(LEDGER);
        let create = "CREATE TABLE spent AS SELECT account, number WHERE number > 0";
        ok(&session.query(create), create);
        let result = session.query("SELECT account FROM spent");
        ok(&result, "SELECT account FROM spent");
        assert_eq!(result.rows.len(), 1);

        // INSERT reaches the same table.
        let insert = "INSERT INTO spent VALUES ('Expenses:Rent', 5)";
        ok(&session.query(insert), insert);
        assert_eq!(session.query("SELECT * FROM spent").rows.len(), 2);

        // A failed query leaves the tables as they were.
        assert!(!session.query("SELECT nosuch FROM spent").errors.is_empty());
        assert!(!session.query(create).errors.is_empty(), "already exists");
        assert_eq!(session.query("SELECT * FROM spent").rows.len(), 2);

        // Each session has its own, and the free functions none.
        let other = SessionState::from_source(LEDGER);
        assert!(!other.query("SELECT * FROM spent").errors.is_empty());
        ok(&super::query(LEDGER, create), create);
        assert!(
            !super::query(LEDGER, "SELECT * FROM spent")
                .errors
                .is_empty()
        );
    }
}

#[cfg(test)]
mod format_source_tests {
    /// `format.source` is best-effort: it formats a file with parse errors,
    /// and must keep the text the parser could not read (#2794). It used to
    /// rebuild `open Assets:A junk` as `open Assets:A`, erasing the error.
    #[test]
    fn test_format_source_keeps_unparsable_text_in_a_directive() {
        let src = "2024-01-01 open Assets:A junk\n2024-01-02 *\n  Assets:A    1 USD\n  Assets:B\n";
        assert_eq!(
            super::format_source(src),
            "2024-01-01 open Assets:A junk\n2024-01-02 *\n  Assets:A  1 USD\n  Assets:B\n"
        );
    }
}

/// Every FFI query entry point resolves the source-location columns and
/// `#balances.discrepancy` (#2823, #2825), the same way the CLI does.
///
/// They read NULL here: the FFI built a bare executor with no source map and
/// no discrepancies. All entry points now go through `Executor::for_ledger`;
/// discrepancies are recomputed only when a query reads them, so the loads
/// stay load-only. Expected values are bean-query's (beanquery 0.2.0).
#[cfg(test)]
mod query_sources_tests {
    use super::wit;

    const LEDGER: &str = "2024-01-01 open Assets:Bank
2024-01-01 open Equity:Opening
2024-01-02 *
  Assets:Bank     10 USD
  Equity:Opening
2024-01-05 balance Assets:Bank 10.00 USD
2024-01-05 balance Assets:Bank 999.00 USD
";

    const QUERIES: [&str; 3] = [
        "SELECT filename, lineno, location FROM postings LIMIT 1",
        "SELECT meta('lineno'), entry_meta('filename') LIMIT 1",
        "SELECT account, discrepancy FROM #balances",
    ];

    fn cell(value: &wit::QueryValue) -> String {
        match value {
            wit::QueryValue::Null => "NULL".to_string(),
            wit::QueryValue::Integer(i) => i.to_string(),
            wit::QueryValue::Text(s) => s.clone(),
            wit::QueryValue::Amount(a) => format!("{} {}", a.number, a.currency),
            other => panic!("unexpected cell {other:?}"),
        }
    }

    fn rows(result: &super::out::QueryResult) -> Vec<Vec<String>> {
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        result
            .rows
            .iter()
            .map(|row| row.iter().map(cell).collect())
            .collect()
    }

    /// bean-query's answers on [`LEDGER`] loaded as `name`.
    fn expected(name: &str) -> Vec<Vec<Vec<String>>> {
        vec![
            vec![vec![
                name.to_string(),
                "4".to_string(),
                format!("{name}:4:"),
            ]],
            vec![vec!["4".to_string(), name.to_string()]],
            vec![
                vec!["Assets:Bank".to_string(), "NULL".to_string()],
                vec!["Assets:Bank".to_string(), "-989.00 USD".to_string()],
            ],
        ]
    }

    #[test]
    fn test_query_resolves_sources_and_discrepancy() {
        let got: Vec<_> = QUERIES
            .iter()
            .map(|q| rows(&super::query(LEDGER, q)))
            .collect();
        assert_eq!(got, expected("<string>"));
    }

    #[test]
    fn test_batch_resolves_sources_and_discrepancy() {
        let queries: Vec<String> = QUERIES.iter().map(|q| (*q).to_string()).collect();
        let batch = super::batch(LEDGER, &queries);
        let got: Vec<_> = batch.queries.iter().map(rows).collect();
        assert_eq!(got, expected("<string>"));
    }

    #[test]
    fn test_session_from_source_resolves_sources_and_discrepancy() {
        let session = super::SessionState::from_source(LEDGER);
        let got: Vec<_> = QUERIES.iter().map(|q| rows(&session.query(q))).collect();
        assert_eq!(got, expected("<string>"));
    }

    /// Every query surface pads as the ledger's mode says (#3239): in raw
    /// mode beancount's `pad` plugin does not run, so bean-query 3.2.3 sums
    /// no padding and neither do these, unless the source declares
    /// `beancount.ops.pad`. The same for the `load` surface's opt-in
    /// expansion.
    #[test]
    fn test_query_surfaces_follow_raw_mode() {
        let body = "2024-01-01 open Assets:A\n\
                    2024-01-01 open Equity:O\n\
                    2024-01-02 pad Assets:A Equity:O\n\
                    2024-01-03 balance Assets:A 10 USD\n";
        let q = "SELECT account, units(position) ORDER BY account";
        let padded = vec![
            vec!["Assets:A".to_string(), "10 USD".to_string()],
            vec!["Equity:O".to_string(), "-10 USD".to_string()],
        ];
        let raw = "option \"plugin_processing_mode\" \"raw\"\n";
        for (source, expected) in [
            (body.to_string(), padded.clone()),
            (format!("{raw}{body}"), Vec::new()),
            (format!("{raw}plugin \"beancount.ops.pad\"\n{body}"), padded),
        ] {
            assert_eq!(rows(&super::query(&source, q)), expected, "{source}");
            let session = super::SessionState::from_source(&source);
            assert_eq!(rows(&session.query(q)), expected, "{source}");
            let batch = super::batch(&source, &[q.to_string()]);
            assert_eq!(rows(&batch.queries[0]), expected, "{source}");
            let synths = super::load(&source, "<string>", true)
                .entries
                .iter()
                .filter(|e| matches!(e, wit::Directive::Transaction(t) if t.flag == "P"))
                .count();
            assert_eq!(synths, expected.len() / 2, "{source}");
        }
    }

    /// A temp file holding [`LEDGER`], removed on drop.
    struct TempLedger(std::path::PathBuf);

    impl TempLedger {
        fn new(tag: &str) -> Self {
            let path = std::env::temp_dir().join(format!(
                "rl-query-sources-{tag}-{}.beancount",
                std::process::id()
            ));
            std::fs::write(&path, LEDGER).expect("write the ledger");
            Self(path)
        }
    }

    impl Drop for TempLedger {
        fn drop(&mut self) {
            std::fs::remove_file(&self.0).expect("remove the ledger");
        }
    }

    #[test]
    fn test_session_from_file_resolves_sources_and_discrepancy() {
        let file = TempLedger::new("session");
        let session = super::SessionState::from_file(&file.0.display().to_string(), false, &[]);
        let name = session
            .query(QUERIES[0])
            .rows
            .first()
            .map(|row| cell(&row[0]))
            .expect("a row");
        let got: Vec<_> = QUERIES.iter().map(|q| rows(&session.query(q))).collect();
        assert_eq!(got, expected(&name));
        assert!(name.ends_with(".beancount"), "{name}");
    }

    /// Entries the host hands in carry no source: their source columns and
    /// discrepancies read NULL, as documented.
    #[test]
    fn test_query_entries_reads_null_sources() {
        let loaded = super::ffi::helpers::load_source(LEDGER);
        let entries: Vec<wit::Directive> = loaded
            .directives
            .iter()
            .map(|d| super::directive_from_core(d, 0, "<entries>"))
            .collect();
        let got = rows(&super::query_entries(&entries, QUERIES[0], false));
        assert_eq!(got, vec![vec!["NULL", "NULL", "NULL"]]);
        let got = rows(&super::query_entries(&entries, QUERIES[2], false));
        assert_eq!(
            got,
            vec![vec!["Assets:Bank", "NULL"], vec!["Assets:Bank", "NULL"]]
        );
    }

    /// Drift guard: the FFI answers what the CLI's query path answers on the
    /// same file. The CLI path is a validating load handed to
    /// `Executor::for_ledger` with `LedgerContext::from_ledger`, as
    /// `rledger query` does; the FFI loads without validation and recomputes
    /// discrepancies on demand.
    #[test]
    fn test_ffi_query_answers_like_the_cli_path() {
        let file = TempLedger::new("drift");
        let ledger = rustledger_loader::load(
            &file.0,
            &rustledger_loader::LoadOptions {
                validate: true,
                ..Default::default()
            },
        )
        .expect("loads");
        let directives = rustledger_booking::merge_with_padding_spanned(
            &ledger.directives,
            ledger.options.padding(),
        );
        let mut executor = rustledger_query::Executor::for_ledger(
            &directives,
            &ledger.source_map,
            rustledger_query::executor::LedgerContext::from_ledger(&ledger),
        );
        let session = super::SessionState::from_file(&file.0.display().to_string(), false, &[]);
        for q in QUERIES {
            let cli: Vec<Vec<String>> = executor
                .execute(&rustledger_query::parse(q).expect("parses"))
                .expect("runs")
                .rows
                .iter()
                .map(|row| {
                    row.iter()
                        .map(super::query_value)
                        .map(|v| cell(&v))
                        .collect()
                })
                .collect();
            assert_eq!(rows(&session.query(q)), cli, "{q}");
        }
    }
}

/// `query-file` / `batch-file` load the ledger as a file, so its includes
/// resolve and the source columns name the real files, as bean-query's do
/// (#2825); plugin-created directives name their plugin.
#[cfg(test)]
mod query_file_sources_tests {
    use super::wit;

    fn cell(value: &wit::QueryValue) -> String {
        match value {
            wit::QueryValue::Null => "NULL".to_string(),
            wit::QueryValue::Integer(i) => i.to_string(),
            wit::QueryValue::Text(s) => s.clone(),
            wit::QueryValue::Amount(a) => format!("{} {}", a.number, a.currency),
            other => panic!("unexpected cell {other:?}"),
        }
    }

    fn rows(result: &super::out::QueryResult) -> Vec<Vec<String>> {
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        result
            .rows
            .iter()
            .map(|row| row.iter().map(cell).collect())
            .collect()
    }

    /// A ledger split over an include, in a fresh temp directory removed on
    /// drop: `main.beancount` opens the accounts and includes `txn.beancount`.
    struct Tree(std::path::PathBuf);

    impl Tree {
        fn new(tag: &str) -> Self {
            let dir =
                std::env::temp_dir().join(format!("rl-query-file-{tag}-{}", std::process::id()));
            std::fs::create_dir_all(&dir).expect("create the directory");
            std::fs::write(
                dir.join("main.beancount"),
                "2024-01-01 open Assets:Bank\n2024-01-01 open Equity:Opening\ninclude \"txn.beancount\"\n",
            )
            .expect("write main");
            std::fs::write(
                dir.join("txn.beancount"),
                "2024-01-02 *\n  Assets:Bank     10 USD\n  Equity:Opening\n",
            )
            .expect("write txn");
            Self(dir)
        }

        fn main(&self) -> String {
            self.0.join("main.beancount").display().to_string()
        }
    }

    impl Drop for Tree {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.0).expect("remove the directory");
        }
    }

    const Q: &str = "SELECT filename, lineno, location FROM postings LIMIT 1";

    /// The posting is in the INCLUDED file, at its line 2.
    fn expected(tree: &Tree) -> Vec<Vec<String>> {
        let txn = std::fs::canonicalize(tree.0.join("txn.beancount"))
            .expect("canonical")
            .display()
            .to_string();
        vec![vec![txn.clone(), "2".to_string(), format!("{txn}:2:")]]
    }

    #[test]
    fn test_query_file_resolves_includes_and_real_paths() {
        let tree = Tree::new("query");
        assert_eq!(rows(&super::query_file(&tree.main(), Q)), expected(&tree));
    }

    #[test]
    fn test_batch_file_resolves_includes_and_real_paths() {
        let tree = Tree::new("batch");
        let batch = super::batch_file(&tree.main(), &[Q.to_string(), Q.to_string()]);
        assert!(batch.load.errors.is_empty(), "{:?}", batch.load.errors);
        let got: Vec<_> = batch.queries.iter().map(rows).collect();
        assert_eq!(got, vec![expected(&tree), expected(&tree)]);
    }

    /// bean-query 0.2.0: an Open `auto_accounts` created reports filename
    /// `<auto_accounts>` and its position in the plugin's output as lineno.
    #[test]
    fn test_query_names_the_plugin_that_created_a_directive() {
        let src = "plugin \"beancount.plugins.auto_accounts\"\n\n2024-01-02 *\n  Assets:Bank     10 USD\n  Equity:Opening\n";
        let got = rows(&super::query(
            src,
            "SELECT filename, lineno FROM #entries WHERE type = 'open' ORDER BY lineno",
        ));
        assert_eq!(
            got,
            vec![
                vec!["<auto_accounts>".to_string(), "0".to_string()],
                vec!["<auto_accounts>".to_string(), "1".to_string()],
            ]
        );
    }

    /// The same through a FILE: `query-file`, `batch-file` and a session from
    /// the file name the plugin, as the CLI does. They read NULL, the loader's
    /// placeholder flattened to `<unknown>`, 0. The session's entries keep
    /// that fingerprint.
    #[test]
    fn test_file_queries_name_the_plugin_that_created_a_directive() {
        let tree = Tree::new("auto-accounts");
        std::fs::write(
            tree.0.join("main.beancount"),
            "plugin \"beancount.plugins.auto_accounts\"\n\n2024-01-02 *\n  Assets:Bank     10 USD\n  Equity:Opening\n",
        )
        .expect("write main");
        let q = "SELECT type, filename, lineno FROM #entries WHERE type = 'open' ORDER BY lineno";
        let want = vec![
            vec![
                "open".to_string(),
                "<auto_accounts>".to_string(),
                "0".to_string(),
            ],
            vec![
                "open".to_string(),
                "<auto_accounts>".to_string(),
                "1".to_string(),
            ],
        ];
        assert_eq!(rows(&super::query_file(&tree.main(), q)), want);
        let batch = super::batch_file(&tree.main(), &[q.to_string()]);
        assert_eq!(rows(&batch.queries[0]), want);
        // With a session plugin, which runs on the placeholder locations.
        for plugins in [vec![], vec!["noduplicates".to_string()]] {
            let session = super::SessionState::from_file(&tree.main(), false, &plugins);
            assert_eq!(rows(&session.query(q)), want, "{plugins:?}");
            let opens: Vec<_> = session
                .directives
                .iter()
                .zip(session.lines.iter().zip(&session.files))
                .filter(|(d, _)| matches!(d, rustledger_core::Directive::Open(_)))
                .map(|(_, (line, file))| (*line, file.as_str()))
                .collect();
            assert_eq!(opens, vec![(0, "<unknown>"), (0, "<unknown>")]);
        }
    }

    /// A load error that leaves no existing file unread or unparsed does not
    /// stop the file queries (`LoadError::blocks_queries`, #2861): a file
    /// included twice, an include cycle (bean-query reports both as
    /// `Duplicate filename parsed` and answers), and a glob matching nothing
    /// are reported beside the rows. So is an include outside the root,
    /// which refused before 3.17.0: it is left unread and the query answers
    /// without it (bean-query does not confine, and reads it).
    #[test]
    fn test_file_queries_answer_over_a_complete_ledger_load_error() {
        let opens = "2024-01-01 open Assets:Bank\n2024-01-01 open Equity:Opening\n";
        let txn = "2024-01-02 *\n  Assets:Bank     10 USD\n  Equity:Opening\n";
        let cases = [
            (
                "duplicate",
                "include \"txn.beancount\"\ninclude \"txn.beancount\"\n",
                String::new(),
                "Duplicate filename parsed",
            ),
            (
                "cycle",
                "include \"txn.beancount\"\n",
                "include \"main.beancount\"\n".to_string(),
                "include cycle",
            ),
            (
                "glob",
                "include \"txn.beancount\"\ninclude \"missing/*.beancount\"\n",
                String::new(),
                "does not match any files",
            ),
        ];
        for (tag, includes, txn_tail, message) in cases {
            let tree = Tree::new(tag);
            std::fs::write(tree.0.join("main.beancount"), format!("{opens}{includes}"))
                .expect("write main");
            std::fs::write(tree.0.join("txn.beancount"), format!("{txn}{txn_tail}"))
                .expect("write txn");
            let reported = |errors: &[wit::Error]| {
                assert_eq!(errors.len(), 1, "{tag}: {errors:?}");
                assert!(errors[0].message.contains(message), "{tag}: {errors:?}");
            };
            let answered = |result: &super::out::QueryResult| {
                reported(&result.errors);
                let got: Vec<Vec<String>> = result
                    .rows
                    .iter()
                    .map(|row| row.iter().map(cell).collect())
                    .collect();
                assert_eq!(got, expected(&tree), "{tag}");
            };
            answered(&super::query_file(&tree.main(), Q));
            let batch = super::batch_file(&tree.main(), &[Q.to_string()]);
            reported(&batch.load.errors);
            answered(&batch.queries[0]);
            let session =
                super::SessionState::from_file(&tree.main(), false, &["noduplicates".to_string()]);
            answered(&session.query(Q));
        }

        let tree = Tree::new("outside");
        std::fs::write(
            tree.0.join("main.beancount"),
            "include \"txn.beancount\"\ninclude \"../outside.beancount\"\n",
        )
        .expect("write main");
        let answered = super::query_file(&tree.main(), Q);
        assert!(
            !answered.rows.is_empty()
                && answered
                    .errors
                    .iter()
                    .any(|e| e.message.contains("path traversal")),
            "{answered:?}"
        );
    }

    /// The discrepancy rerun runs the session's plugins after the file's
    /// own, as `from_file` ran them, so it validates the data the session's
    /// queries see.
    #[test]
    fn test_session_rerun_runs_the_session_plugins() {
        let tree = Tree::new("plugins");
        let plugins = vec!["noduplicates".to_string()];
        let session = super::SessionState::from_file(&tree.main(), false, &plugins);
        let names: Vec<_> = session
            .rerun_options()
            .extra_plugins
            .into_iter()
            .map(|p| p.name)
            .collect();
        assert_eq!(names, plugins);
        assert!(
            super::SessionState::from_file(&tree.main(), false, &[])
                .rerun_options()
                .extra_plugins
                .is_empty()
        );
    }
}

/// The FFI side of the drift guard for the rule for whether a file-based query
/// answers despite load errors (#2861). The same ledgers the loader, CLI and
/// WASM tests run must give exactly the same rows here, or refuse, reporting
/// the same load error.
#[cfg(test)]
mod query_answer_rule {
    include!("../../rustledger-loader/tests/query_answer_rule/cases.rs");

    use super::wit;

    /// Write `case`'s files under a fresh directory; return it with the entry.
    fn write_case(case: &QueryRuleCase) -> (tempfile::TempDir, String) {
        let dir = tempfile::tempdir().expect("tempdir");
        for (path, text) in case.files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
            std::fs::write(&path, text).expect("write");
        }
        let entry = dir
            .path()
            .join(case.entry)
            .to_str()
            .expect("utf-8 path")
            .to_string();
        (dir, entry)
    }

    fn text(value: &wit::QueryValue) -> String {
        match value {
            wit::QueryValue::Text(s) => s.clone(),
            other => panic!("expected a narration, got {other:?}"),
        }
    }

    /// `result` is exactly `case`'s answer: its rows, or a refusal, with its
    /// load error among the reported errors.
    fn check(case: &QueryRuleCase, surface: &str, result: &super::out::QueryResult) {
        let context = format!("{} via {surface}: {result:?}", case.name);
        let got: Vec<String> = result
            .rows
            .iter()
            .map(|row| {
                assert_eq!(row.len(), 1, "{context}");
                text(&row[0])
            })
            .collect();
        if let Some(rows) = case.rows {
            assert_eq!(got, rows, "{context}");
        } else {
            assert!(got.is_empty(), "{context}");
            assert!(!result.errors.is_empty(), "{context}");
        }
        if let Some(error) = case.error {
            assert!(
                result.errors.iter().any(|e| e.message.contains(error)),
                "`{error}` not reported: {context}"
            );
        }
    }

    #[test]
    fn test_file_queries_answer_or_refuse_by_the_shared_rule() {
        for case in QUERY_RULE_CASES {
            let (_dir, entry) = write_case(case);
            // `query-file`, `batch-file` and a session without
            // `allow-unrestricted-includes` confine includes to the tree.
            if case.confinement != Confinement::UnconfinedOnly {
                check(
                    case,
                    "query-file",
                    &super::query_file(&entry, QUERY_RULE_QUERY),
                );
                let batch = super::batch_file(&entry, &[QUERY_RULE_QUERY.to_string()]);
                check(case, "batch-file", &batch.queries[0]);
                let session = super::SessionState::from_file(&entry, false, &[]);
                check(
                    case,
                    "session.from-file (confined)",
                    &session.query(QUERY_RULE_QUERY),
                );
            }
            if case.confinement != Confinement::ConfinedOnly {
                let session = super::SessionState::from_file(&entry, true, &[]);
                check(
                    case,
                    "session.from-file (unrestricted)",
                    &session.query(QUERY_RULE_QUERY),
                );
            }
        }
    }

    /// The source-text surfaces follow the same rule (#2882) on the cases
    /// whose ledger is one file: `query`, `batch` and a session from source.
    /// Before, each refused over any load error, so the plugin-error case
    /// returned no rows.
    #[test]
    fn test_source_queries_answer_or_refuse_by_the_shared_rule() {
        let mut ran = 0;
        for case in QUERY_RULE_CASES.iter().filter(|c| c.source_text) {
            ran += 1;
            let source = case
                .files
                .iter()
                .find(|(path, _)| *path == case.entry)
                .expect("the entry file")
                .1;
            check(case, "query", &super::query(source, QUERY_RULE_QUERY));
            let batch = super::batch(source, &[QUERY_RULE_QUERY.to_string()]);
            check(case, "batch", &batch.queries[0]);
            if case.rows.is_none() {
                // The refusal names itself; the cause is in the load.
                assert_eq!(
                    batch.queries[0].errors[0].message,
                    super::BATCH_REFUSED,
                    "{}",
                    case.name
                );
                // A rejected `booking_method` is not a load error (#2911);
                // its reason travels with the refusal instead.
                assert!(
                    !batch.load.errors.is_empty()
                        || batch.queries[0]
                            .errors
                            .iter()
                            .any(|e| e.message.contains("booking_method")),
                    "{}",
                    case.name
                );
            }
            let session = super::SessionState::from_source(source);
            check(
                case,
                "session from source",
                &session.query(QUERY_RULE_QUERY),
            );
        }
        assert!(ran >= 4, "only {ran} source-text cases");
    }
}

/// Drift guard (#2901): `validate` and `load` validate with the ledger's own
/// options, as `rledger check` does. They used to validate with a default
/// set that ignored `tolerance_multiplier`.
#[cfg(test)]
mod validation_options_tests {
    /// 99.97 held against a balance of 100.00: within the tolerance
    /// `tolerance_multiplier` 2 gives, outside the default one.
    const HELD: &str = "option \"tolerance_multiplier\" \"2\"\n\
        2024-01-01 open Assets:A\n2024-01-01 open Equity:O\n\
        2024-01-02 * \"x\"\n  Assets:A  99.97 USD\n  Equity:O\n";
    const BALANCE: &str = "2024-01-10 balance Assets:A 100.00 USD\n";
    const PAD: &str = "2024-01-03 pad Assets:A Equity:O\n";

    /// The messages `rledger check` reports for `source`: a validating load
    /// of it as a file.
    fn check(source: &str) -> Vec<String> {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("ledger.beancount");
        std::fs::write(&path, source).expect("write the ledger");
        let ledger = rustledger_loader::load(
            &path,
            &rustledger_loader::LoadOptions {
                validate: true,
                ..Default::default()
            },
        )
        .expect("loads");
        ledger.errors.iter().map(|e| e.message.clone()).collect()
    }

    /// bean-check 3.2.3: with the pad, `Unused Pad entry` (the difference is
    /// within the tolerance, so nothing is padded); without it, nothing.
    #[test]
    fn test_validate_and_load_read_the_tolerance_multiplier_as_check_does() {
        let padded = format!("{HELD}{PAD}{BALANCE}");
        let unpadded = format!("{HELD}{BALANCE}");
        for (source, expected) in [
            (padded.as_str(), vec!["Unused Pad entry".to_string()]),
            (unpadded.as_str(), Vec::new()),
        ] {
            let check = check(source);
            assert_eq!(check, expected, "rledger check");
            let validate: Vec<String> = super::validate(source)
                .errors
                .iter()
                .map(|e| e.message.clone())
                .collect();
            assert_eq!(validate, check, "validate");
            for expand in [false, true] {
                let load: Vec<String> = super::load(source, "ledger.beancount", expand)
                    .errors
                    .iter()
                    .map(|e| e.message.clone())
                    .collect();
                assert_eq!(load, check, "load, expand_pads {expand}");
            }
        }
    }
}

/// The FFI side of the drift guard against `rledger check` (#2929, #2935):
/// `load`, `load-file`, `validate` and `validate-file` must report exactly the
/// diagnostics `rustledger/tests/ffi_check_parity_test.rs` pins `check` to:
/// code, severity, file, line and message, on the WIT `error` record itself
/// (4.0.0 carries `code` and `filename`).
#[cfg(test)]
mod check_parity {
    include!("../../rustledger/tests/ffi_check_parity/cases.rs");

    use super::{out, wit};

    /// Code, severity, file, line, column, message.
    type Row = (
        Option<String>,
        String,
        Option<String>,
        Option<u32>,
        Option<u32>,
        String,
    );

    fn write_case(case: &CheckParityCase) -> (tempfile::TempDir, String) {
        let dir = tempfile::tempdir().expect("tempdir");
        for (path, text) in case.files {
            std::fs::write(dir.path().join(path), text).expect("write");
        }
        let entry = dir
            .path()
            .join(case.entry)
            .to_str()
            .expect("utf-8 path")
            .to_string();
        (dir, entry)
    }

    /// `errors` as compared rows, each file relative to `dir` when it is in
    /// it.
    fn rows(errors: &[wit::Error], dir: Option<&std::path::Path>) -> Vec<Row> {
        let mut rows: Vec<Row> = errors
            .iter()
            .map(|e| {
                let file = e.filename.as_ref().map(|f| {
                    dir.and_then(|dir| std::path::Path::new(f).strip_prefix(dir).ok())
                        .map_or_else(|| f.clone(), |p| p.display().to_string())
                });
                (
                    e.code.clone(),
                    e.severity.clone(),
                    file,
                    e.line,
                    e.column,
                    e.message.clone(),
                )
            })
            .collect();
        rows.sort();
        rows
    }

    /// `case`'s diagnostics as rows, the entry file named `entry_as` (the
    /// name a source-text surface gives it).
    fn expected(case: &CheckParityCase, entry_as: &str) -> Vec<Row> {
        let mut rows: Vec<Row> = case
            .diagnostics
            .iter()
            .map(|d| {
                (
                    Some(d.code.to_string()),
                    d.severity.to_string(),
                    d.file
                        .map(|f| if f == case.entry { entry_as } else { f }.to_string()),
                    d.line,
                    d.column,
                    d.message.to_string(),
                )
            })
            .collect();
        rows.sort();
        rows
    }

    /// The counts `validate` and `validate-file` give every case: invalid,
    /// no parse error (an option diagnostic is not one, #2929), and every
    /// other diagnostic a validate-phase one.
    fn assert_counts(case: &CheckParityCase, surface: &str, result: &out::ValidateResult) {
        assert!(!result.valid, "{} via {surface}", case.name);
        assert_eq!(
            (result.parse_error_count, result.validate_error_count),
            case.counts(),
            "{} via {surface}",
            case.name
        );
    }

    #[test]
    fn test_file_surfaces_report_what_check_reports() {
        for case in CHECK_PARITY_CASES {
            let (dir, entry) = write_case(case);
            let want = expected(case, case.entry);

            let loaded = super::load_file(&entry, false, &[], false);
            assert_eq!(
                rows(&loaded.errors, Some(dir.path())),
                want,
                "{} via load-file",
                case.name
            );

            let validated = super::validate_file(&entry);
            assert_eq!(
                rows(&validated.errors, Some(dir.path())),
                want,
                "{} via validate-file",
                case.name
            );
            assert_counts(case, "validate-file", &validated);
        }
    }

    #[test]
    fn test_source_surfaces_report_what_check_reports() {
        for case in CHECK_PARITY_CASES.iter().filter(|c| c.is_single_file()) {
            let source = case.entry_text();

            // `load` names the source as the embedder does.
            let loaded = super::load(source, "main.beancount", false);
            assert_eq!(
                rows(&loaded.errors, None),
                expected(case, "main.beancount"),
                "{} via load",
                case.name
            );

            // `validate` has no name for it but the loader's.
            let validated = super::validate(source);
            assert_eq!(
                rows(&validated.errors, None),
                expected(case, super::SOURCE_NAME),
                "{} via validate",
                case.name
            );
            assert_counts(case, "validate", &validated);
        }
    }

    /// `check_commodity`'s finding for a currency the fixture never declares:
    /// the evidence a host plugin ran. Nothing else reports it, where a bare
    /// `HOOL` was also in the fixture's E2005 message.
    const HOOL_UNDECLARED: &str = "Missing Commodity directive for 'HOOL'";

    /// The host's plugins still run when the ledger has option diagnostics
    /// (and validation findings): neither is among the errors they are gated
    /// on (#2929).
    #[test]
    fn test_host_plugins_run_over_option_diagnostics() {
        let case = &CHECK_PARITY_CASES[0];
        let (_dir, entry) = write_case(case);
        let plugins = ["check_commodity".to_string()];
        let ran = |errors: &[wit::Error]| {
            errors
                .iter()
                .filter(|e| e.message.starts_with(HOOL_UNDECLARED))
                .count()
                == 1
        };

        let loaded = super::load_file(&entry, false, &plugins, false);
        assert!(ran(&loaded.errors), "load-file: {:?}", loaded.errors);
        let session = super::SessionState::from_file(&entry, false, &plugins);
        let info = session.info();
        assert!(ran(&info.errors), "session.from-file: {:?}", info.errors);
        // The option diagnostics are listed after them, once.
        assert_eq!(
            info.errors
                .iter()
                .filter(|e| e.message.starts_with("Invalid value \"fifo\""))
                .count(),
            1,
            "{:?}",
            info.errors
        );
    }

    /// A ledger plugin's warning no longer stops the host's plugins (#2929):
    /// the gate counted any entry, so a `rename_accounts` notice skipped
    /// every plugin the host asked for.
    #[test]
    fn test_host_plugins_run_over_a_ledger_plugins_warning() {
        const USD_UNDECLARED: &str = "Missing Commodity directive for 'USD'";
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("main.beancount");
        std::fs::write(
            &path,
            "plugin \"rename_accounts\" \"{'Expenses:Nothing': 'Expenses:$1'}\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Income:Salary\n\
             2024-01-02 * \"pay\"\n  Assets:Cash  100 USD\n  Income:Salary\n",
        )
        .expect("write");
        let entry = path.to_str().expect("utf-8");
        let plugins = ["check_commodity".to_string()];
        let ran =
            |errors: &[wit::Error]| errors.iter().any(|e| e.message.starts_with(USD_UNDECLARED));

        let loaded = super::load_file(entry, false, &plugins, false);
        assert!(
            loaded
                .errors
                .iter()
                .any(|e| e.severity == "warning" && e.message.contains("rename_accounts")),
            "the fixture's ledger plugin must warn: {:?}",
            loaded.errors
        );
        assert!(
            ran(&loaded.errors),
            "the host's plugin must run over a warning: {:?}",
            loaded.errors
        );
        let session = super::SessionState::from_file(entry, false, &plugins);
        assert!(ran(&session.info().errors), "{:?}", session.info().errors);
        // And a warning alone does not make the ledger invalid.
        let validated = super::validate_file(entry);
        assert!(validated.valid, "{:?}", validated.errors);
    }

    /// A finding on a directive a plugin made carries a span in the plugin's
    /// placeholder location, not in the source text, so it maps to no line
    /// of the text, as WASM reads it (#2935). The span used to be mapped to
    /// whatever line of the source its offset fell on.
    #[test]
    fn test_a_plugin_directives_finding_maps_to_no_source_line() {
        const SOURCE: &str = "plugin \"beancount.plugins.check_closing\"\n\
             2024-01-01 open Assets:A\n\
             2024-01-01 open Income:X\n\
             2024-01-02 * \"x\"\n  Assets:A  10 USD\n    closing: TRUE\n  Income:X\n";
        let validated = super::validate(SOURCE);
        let balance = validated
            .errors
            .iter()
            .find(|e| e.message.starts_with("Balance failed for Assets:A"))
            .unwrap_or_else(|| panic!("check_closing's balance fails: {:?}", validated.errors));
        assert_eq!(
            (balance.line, balance.filename.as_deref()),
            (None, None),
            "{balance:?}"
        );
    }

    /// Every query surface lists a rejected `booking_method` as the refusal
    /// that says why it does not answer, once, and not its plain E7002
    /// (#2911, #2929); `load` and `info()` list the plain E7002 and no
    /// refusal.
    #[test]
    fn test_query_surfaces_list_the_booking_method_refusal() {
        const SOURCE: &str = "option \"booking_method\" \"fifo\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Income:Salary\n\
             2024-01-02 * \"pay\"\n  Assets:Cash  100 USD\n  Income:Salary\n";
        const QUERY: &str = "SELECT narration";
        let listed = |errors: &[wit::Error]| {
            (
                errors
                    .iter()
                    .filter(|e| e.message.starts_with("Invalid value \"fifo\""))
                    .count(),
                errors
                    .iter()
                    .filter(|e| e.message.contains("\"fifo\" is not a booking method"))
                    .count(),
            )
        };
        let refused = |surface: &str, result: &out::QueryResult| {
            assert!(result.rows.is_empty(), "{surface}: {result:?}");
            assert_eq!(listed(&result.errors), (0, 1), "{surface}: {result:?}");
            let refusal = result
                .errors
                .iter()
                .find(|e| e.message.contains("is not a booking method"))
                .expect("the refusal");
            assert_eq!(refusal.line, Some(1), "at the option's line: {refusal:?}");
            // As `query_refusal_error` gives it: not "parse", which would
            // read as a parse error of a ledger that parsed.
            assert_eq!(refusal.phase, "validate", "{refusal:?}");
            assert_eq!(refusal.code.as_deref(), Some("E7002"), "{refusal:?}");
        };

        refused("query", &super::query(SOURCE, QUERY));
        let session = super::SessionState::from_source(SOURCE);
        refused("session.query (source)", &session.query(QUERY));
        assert_eq!(listed(&session.info().errors), (1, 0), "info()");
        let batch = super::batch(SOURCE, &[QUERY.to_string()]);
        refused("batch", &batch.queries[0]);
        assert_eq!(batch.queries[0].errors[0].message, super::BATCH_REFUSED);
        // In the file a batch names its entries and load errors, `<stdin>`,
        // not the loader's `<string>`.
        let named = |result: &out::QueryResult| {
            result
                .errors
                .iter()
                .filter_map(|e| e.filename.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            named(&batch.queries[0]),
            vec![super::STDIN_NAME.to_string()],
            "batch: {:?}",
            batch.queries[0]
        );
        assert_eq!(
            named(&session.query(QUERY)),
            vec![super::STDIN_NAME.to_string()],
            "session.query (source)"
        );
        assert_eq!(listed(&batch.load.errors), (1, 0), "batch load");
        assert_eq!(
            listed(&super::load(SOURCE, "x", false).errors),
            (1, 0),
            "load"
        );

        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, SOURCE).expect("write");
        let path = path.to_str().expect("utf-8");
        refused("query-file", &super::query_file(path, QUERY));
        let session = super::SessionState::from_file(path, false, &[]);
        refused("session.query (file)", &session.query(QUERY));
        assert_eq!(listed(&session.info().errors), (1, 0), "info() (file)");
        let batch = super::batch_file(path, &[QUERY.to_string()]);
        refused("batch-file", &batch.queries[0]);
        assert_eq!(listed(&batch.load.errors), (1, 0), "batch-file load");
    }

    /// A Python plugin the component does not run (E8005 in a build without
    /// the runtime, E8004 when named by module): the findings stay, the E1001
    /// for each account the plugin might have opened among them, as
    /// `rledger check` reports them beside its plugin error. Neither skips
    /// nor demotes validation over an unrun plugin, so the FFI does not
    /// either (review of #2946).
    #[test]
    fn test_an_unrun_python_plugin_keeps_the_findings_as_check_does() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("main.beancount");
        std::fs::write(
            &path,
            "plugin \"my_plugins.opener\"\n\n2024-01-02 * \"x\"\n  Assets:A  10 USD\n  Income:X\n",
        )
        .expect("write");
        let entry = path.to_str().expect("utf-8");
        for (surface, errors) in [
            (
                "load-file",
                super::load_file(entry, false, &[], false).errors,
            ),
            ("validate-file", super::validate_file(entry).errors),
        ] {
            let codes: Vec<(Option<&str>, Option<u32>)> =
                errors.iter().map(|e| (e.code.as_deref(), e.line)).collect();
            assert!(
                codes.contains(&(Some("E8005"), None)) || codes.contains(&(Some("E8004"), None)),
                "{surface}: the plugin error: {errors:?}"
            );
            assert_eq!(
                codes
                    .iter()
                    .filter(|c| **c == (Some("E1001"), Some(3)))
                    .count(),
                2,
                "{surface}: both findings, at their line: {errors:?}"
            );
        }
    }

    /// A plugin the host asks for reports its errors as the same plugin
    /// declared in the ledger does, so as `rledger check` does: code
    /// `PLUGIN`, its severity, at the file and line it named (review of
    /// #2946). They came back as a bare message with no code, file, line or
    /// severity.
    ///
    /// Each file name holds a tab, which the escaping of a name a plugin
    /// claims would rewrite: the error names the file as the load's source
    /// map holds it, so `apply_plugins` must be handed that map, not an empty
    /// one.
    #[test]
    fn test_host_requested_plugin_errors_match_ledger_declared_ones() {
        // Line 1 is the `plugin` line in one, a comment in the other, so the
        // posting is on the same line in both.
        const BODY: &str = "2024-01-01 open Assets:A\n\
             2024-01-01 open Assets:A:B\n\
             2024-01-01 open Income:X\n\
             2024-01-02 * \"x\"\n  Assets:A  10 USD\n  Income:X\n";
        let dir = tempfile::tempdir().expect("tempdir");
        let declared = dir.path().join("declared\tledger.beancount");
        std::fs::write(
            &declared,
            format!("plugin \"beancount.plugins.leafonly\"\n{BODY}"),
        )
        .expect("write");
        let requested = dir.path().join("requested\tledger.beancount");
        std::fs::write(&requested, format!("; the host asks for leafonly\n{BODY}")).expect("write");
        let plugin_rows = |errors: Vec<wit::Error>, file: &std::path::Path| -> Vec<Row> {
            errors
                .into_iter()
                .filter(|e| e.code.as_deref() == Some("PLUGIN"))
                .map(|e| {
                    assert_eq!(
                        e.filename.as_deref(),
                        file.to_str(),
                        "the plugin error names its file: {e:?}"
                    );
                    (e.code, e.severity, None, e.line, e.column, e.message)
                })
                .collect()
        };

        let by_ledger = plugin_rows(
            super::load_file(declared.to_str().expect("utf-8"), false, &[], false).errors,
            &declared,
        );
        assert!(
            !by_ledger.is_empty(),
            "leafonly reports the non-leaf posting"
        );
        assert_eq!(
            by_ledger[0].3,
            Some(2),
            "at the non-leaf account's open, as check: {by_ledger:?}"
        );
        let host = ["leafonly".to_string()];
        let by_host = plugin_rows(
            super::load_file(requested.to_str().expect("utf-8"), false, &host, false).errors,
            &requested,
        );
        assert_eq!(by_host, by_ledger, "load-file");
        let session =
            super::SessionState::from_file(requested.to_str().expect("utf-8"), false, &host);
        assert_eq!(
            plugin_rows(session.info().errors, &requested),
            by_ledger,
            "session.from-file"
        );
    }
}

/// The FFI side of the drift guard for what a query lists about the ledger's
/// options (#2911, #2929): `query`, `session.query`, `query-file` and a file
/// session's `query` list exactly the errors of
/// `rustledger-loader/tests/query_option_errors/cases.rs`, as the canonical
/// `Ledger::query_option_errors` and every WASM query surface do.
#[cfg(test)]
mod query_option_parity {
    include!("../../rustledger-loader/tests/query_option_errors/cases.rs");

    use super::{out, wit};

    /// Code, message, file, line.
    type Row = (String, String, Option<String>, Option<u32>);

    /// `result`'s errors as rows, `dir` (and its separator) taken off the
    /// front of each file and out of each message.
    fn rows(result: &out::QueryResult, dir: Option<&std::path::Path>) -> Vec<Row> {
        let prefix = dir.map(|d| format!("{}/", d.display()));
        let strip = |text: &str| match &prefix {
            Some(prefix) => text.replace(prefix.as_str(), ""),
            None => text.to_string(),
        };
        result
            .errors
            .iter()
            .map(|e: &wit::Error| {
                (
                    e.code.clone().unwrap_or_default(),
                    strip(&e.message),
                    e.filename.as_deref().map(strip),
                    e.line,
                )
            })
            .collect()
    }

    /// `result` lists exactly `want`, in order, and answers or refuses as
    /// `case` says.
    fn check(
        case: &QueryOptionCase,
        surface: &str,
        result: &out::QueryResult,
        dir: Option<&std::path::Path>,
        want: &[Row],
    ) {
        assert_eq!(rows(result, dir), want, "{} via {surface}", case.name);
        assert_eq!(
            !result.rows.is_empty(),
            case.answers,
            "{} via {surface}: {result:?}",
            case.name
        );
    }

    #[test]
    fn test_query_surfaces_list_the_shared_option_errors() {
        for case in QUERY_OPTION_CASES {
            if case.is_single_file() {
                let text = case.entry_text();
                let result = super::query(text, QUERY);
                let want = case.expected(Some(super::SOURCE_NAME), super::SOURCE_NAME);
                check(case, "query", &result, None, &want);
                let result = super::SessionState::from_source(text).query(QUERY);
                let want = case.expected(Some(super::STDIN_NAME), super::SOURCE_NAME);
                check(case, "session.query (source)", &result, None, &want);
            }

            let dir = tempfile::tempdir().expect("tempdir");
            for (path, text) in case.files {
                std::fs::write(dir.path().join(path), text).expect("write");
            }
            let entry = dir.path().join(MAIN);
            let entry = entry.to_str().expect("utf-8");
            let want = case.expected(Some(MAIN), MAIN);
            let result = super::query_file(entry, QUERY);
            check(case, "query-file", &result, Some(dir.path()), &want);
            let result = super::SessionState::from_file(entry, false, &[]).query(QUERY);
            check(
                case,
                "session.query (file)",
                &result,
                Some(dir.path()),
                &want,
            );
        }
    }
}

/// The FFI side of the drift guard for which findings every diagnostic
/// surface reports (#2937): `validate`, `load`, `validate-file` and
/// `load-file` report exactly what `rledger check`, WASM and the LSP report on
/// the same ledgers, matched on code, line and message.
#[cfg(test)]
mod surface_agreement {
    include!("../../rustledger-loader/tests/surface_agreement/cases.rs");

    use super::wit;

    fn check(case: &SurfaceCase, surface: &str, errors: &[wit::Error]) {
        let mut got: Vec<(u32, Option<&str>, &str)> = errors
            .iter()
            .map(|e| {
                (
                    e.line.unwrap_or_default(),
                    e.code.as_deref(),
                    e.message.as_str(),
                )
            })
            .collect();
        got.sort_unstable();
        let mut want: Vec<&Finding> = case.findings.iter().collect();
        want.sort_by_key(|f| f.line);
        let context = format!("{} via {surface}: {got:?}", case.name);
        assert_eq!(got.len(), want.len(), "{context}");
        for ((line, code, message), finding) in got.iter().zip(&want) {
            assert_eq!(*line, finding.line, "{context}");
            assert_eq!(*code, Some(finding.code), "{context}");
            assert!(message.starts_with(finding.message), "{context}");
        }
    }

    #[test]
    fn validate_and_load_report_the_shared_findings() {
        for case in SURFACE_CASES {
            let validated = super::validate(case.source);
            check(case, "validate", &validated.errors);
            assert_eq!(validated.valid, case.findings.is_empty(), "{}", case.name);
            for expand_pads in [false, true] {
                let loaded = super::load(case.source, "ledger.beancount", expand_pads);
                check(case, "load", &loaded.errors);
            }
        }
    }

    /// The file surfaces validate through the canonical pipeline (#2935), so
    /// they too must leave out the advisory-only `E1004` and set a refused
    /// transaction aside (#2937).
    #[test]
    fn validate_file_and_load_file_report_the_shared_findings() {
        for case in SURFACE_CASES {
            let dir = tempfile::tempdir().expect("tempdir");
            let path = dir.path().join("ledger.beancount");
            std::fs::write(&path, case.source).expect("write");
            let path = path.to_str().expect("utf-8 path");
            let validated = super::validate_file(path);
            check(case, "validate-file", &validated.errors);
            assert_eq!(validated.valid, case.findings.is_empty(), "{}", case.name);
            let loaded = super::load_file(path, false, &[], false);
            check(case, "load-file", &loaded.errors);
        }
    }

    /// An interval cell crosses as `relativedelta`'s three fields (WIT
    /// 6.0.0, #3602), typed and in the `json` projection alike, so months
    /// and days together are one value: `interval('1 month') +
    /// interval('1 day')` is bean-query's `relativedelta(months=+1, days=+1)`.
    #[test]
    fn interval_cell_carries_years_months_and_days() {
        let value = rustledger_query::Value::Interval(
            rustledger_query::Interval::new(1, 13, -2).expect("a small interval"),
        );
        match super::query_value(&value) {
            wit::QueryValue::Interval(iv) => {
                assert_eq!((iv.years, iv.months, iv.days), (2, 1, -2));
            }
            other => panic!("an interval must cross as query-value::interval, got {other:?}"),
        }
        assert_eq!(
            super::value_to_json(&value),
            serde_json::json!({"years": 2, "months": 1, "days": -2})
        );
    }
}
