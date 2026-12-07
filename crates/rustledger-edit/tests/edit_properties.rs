//! The edit API's two promises, on random ledgers and random edits:
//!
//! * **Every untouched byte survives.** Outside the range `apply` reports,
//!   the edited file is the source byte for byte, and that range lies inside
//!   the target entry's own text (or is an empty insertion point between
//!   entries). So comments, blank lines, tabs, odd indentation, CRLF, a BOM
//!   and a missing final newline elsewhere in the file are kept.
//! * **The result means what was asked.** The edited file re-parses cleanly
//!   to the original directives with exactly the requested change.
//!
//! The ledgers come from the formatter's generator (every directive kind,
//! comments in every slot, sloppy spacing, CRLF, BOM, no final newline).

#[path = "../../rustledger-parser/tests/format_roundtrip_common/ledger_gen.rs"]
#[allow(dead_code)]
mod ledger_gen;

use std::sync::atomic::{AtomicUsize, Ordering};

use proptest::prelude::*;
use rustledger_core::{Amount, Directive, IncompleteAmount, MetaValue, NaiveDate};
use rustledger_edit::beancount::BeancountEdit;
use rustledger_edit::{
    At, Beancount, ByteOffset, Document, Edit, EditError, Grammar, Line, Side, SpanStart, apply,
};
use rustledger_parser::format::same_directive;

/// The first directive of `text`.
fn directive(text: &str) -> Directive {
    let parsed = rustledger_parser::parse(text);
    assert!(parsed.errors.is_empty(), "{text}: {:?}", parsed.errors);
    parsed.directives[0].value.clone()
}

/// Whole entries to insert or replace with.
fn entry(pick: u8) -> Directive {
    match pick % 5 {
        0 => directive(
            "2024-05-05 * \"Shop\" \"Lunch\" #food\n  import-id: \"abc\"\n  Assets:Bank:Checking  -12.50 USD\n  Expenses:Food\n",
        ),
        1 => directive("2023-01-01 open Assets:New USD,EUR \"FIFO\"\n"),
        2 => directive("2024-02-29 price HOOL 1234.5678 USD\n"),
        3 => directive("2024-03-01 note Assets:Bank:Checking \"two\nlines\"\n"),
        _ => directive(
            "2022-12-31 ! \"Broker\"\n  Assets:Broker  10 HOOL {500.00 USD, 2022-12-30}\n  Assets:Bank:Checking  -5000.00 USD\n",
        ),
    }
}

fn meta_value(pick: u8) -> MetaValue {
    match pick % 7 {
        0 => MetaValue::String("plain".into()),
        1 => MetaValue::String("quote \" back \\ new\nline".into()),
        2 => MetaValue::Number(rust_decimal::Decimal::new(-12345, 3)),
        3 => MetaValue::Bool(true),
        4 => MetaValue::Date(NaiveDate::new(2024, 7, 4).expect("date")),
        5 => MetaValue::Account("Assets:Bank:Checking".into()),
        _ => MetaValue::Amount(Amount::new(rust_decimal::Decimal::new(1050, 2), "EUR")),
    }
}

fn amount(pick: u8) -> Amount {
    match pick % 3 {
        0 => Amount::new(rust_decimal::Decimal::new(-4200, 2), "USD"),
        1 => Amount::new(rust_decimal::Decimal::new(7, 0), "HOOL"),
        _ => Amount::new(rust_decimal::Decimal::new(123_456_789, 4), "BTC.X"),
    }
}

/// The random parts of one edit.
#[derive(Debug, Clone)]
struct Choice {
    op: u8,
    target: usize,
    pick: u8,
    side: bool,
    address: u8,
}

fn choice() -> impl Strategy<Value = Choice> {
    (0u8..7, any::<usize>(), any::<u8>(), any::<bool>(), 0u8..3).prop_map(
        |(op, target, pick, side, address)| Choice {
            op,
            target,
            pick,
            side,
            address,
        },
    )
}

/// The edit `c` asks for on `directives[t]`, and the directives the edited
/// file must parse to (the test's own oracle, computed on values).
fn plan(
    c: &Choice,
    directives: &[Directive],
    t: Option<usize>,
) -> Option<(BeancountEdit, Vec<Directive>)> {
    let mut expected = directives.to_vec();
    let side = if c.side { Side::After } else { Side::Before };
    let Some(t) = t else {
        let e = entry(c.pick);
        expected.push(e.clone());
        return Some((Edit::Insert { entry: e, side }, expected));
    };
    let target = &directives[t];
    Some(match c.op {
        0 => {
            let e = entry(c.pick);
            expected.insert(if c.side { t + 1 } else { t }, e.clone());
            (Edit::Insert { entry: e, side }, expected)
        }
        1 => {
            let e = entry(c.pick);
            expected[t] = e.clone();
            (Edit::Replace { entry: e }, expected)
        }
        2 => {
            expected.remove(t);
            (Edit::Delete, expected)
        }
        3 | 4 => {
            // An existing key (rewritten in place) or a new one.
            let keys: Vec<String> = target.meta().keys().map(ToString::to_string).collect();
            let key = if c.op == 3 && !keys.is_empty() {
                keys[c.pick as usize % keys.len()].clone()
            } else {
                ["note", "import-id", "x_1"][c.pick as usize % 3].to_owned()
            };
            let value = meta_value(c.pick / 3);
            set_meta(&mut expected[t], &key, value.clone());
            (Edit::SetMeta { key, value }, expected)
        }
        5 => {
            let keys: Vec<String> = target.meta().keys().map(ToString::to_string).collect();
            if keys.is_empty() {
                return None;
            }
            let key = keys[c.pick as usize % keys.len()].clone();
            remove_meta(&mut expected[t], &key);
            (Edit::RemoveMeta { key }, expected)
        }
        _ => {
            let Directive::Transaction(txn) = &mut expected[t] else {
                return None;
            };
            if txn.postings.is_empty() {
                return None;
            }
            let posting = c.pick as usize % txn.postings.len();
            let a = amount(c.pick / 7);
            txn.postings[posting].units = Some(IncompleteAmount::Complete(a.clone()));
            (Edit::SetPostingAmount { posting, amount: a }, expected)
        }
    })
}

fn set_meta(d: &mut Directive, key: &str, value: MetaValue) {
    with_meta(d, |m| {
        m.insert(key, value);
    });
}

fn remove_meta(d: &mut Directive, key: &str) {
    with_meta(d, |m| {
        m.remove(key);
    });
}

fn with_meta(d: &mut Directive, f: impl FnOnce(&mut rustledger_core::MetaMap)) {
    match d {
        Directive::Transaction(x) => f(&mut x.meta),
        Directive::Balance(x) => f(&mut x.meta),
        Directive::Open(x) => f(&mut x.meta),
        Directive::Close(x) => f(&mut x.meta),
        Directive::Commodity(x) => f(&mut x.meta),
        Directive::Pad(x) => f(&mut x.meta),
        Directive::Event(x) => f(&mut x.meta),
        Directive::Query(x) => f(&mut x.meta),
        Directive::Note(x) => f(&mut x.meta),
        Directive::Document(x) => f(&mut x.meta),
        Directive::Price(x) => f(&mut x.meta),
        Directive::Custom(x) => f(&mut x.meta),
    }
}

/// Whether the target sits where a `pushtag`/`pushmeta` adds to what it
/// reads as: an entry rendered from a value cannot carry that context, so
/// certification may refuse there, and only there.
fn under_push(source: &str) -> bool {
    source.contains("pushtag") || source.contains("pushmeta")
}

/// How many cases drew an edit that should apply, and how many of them
/// applied (the rest were refused under a push block), so the property cannot
/// pass by refusing everything. A replace of an entry with comments inside it
/// is an expected refusal and is counted on its own, as are the replaces of
/// comment-free entries, so replace cannot pass by always refusing either.
static CASES: AtomicUsize = AtomicUsize::new(0);
static APPLIED: AtomicUsize = AtomicUsize::new(0);
static REPLACE_REFUSED: AtomicUsize = AtomicUsize::new(0);
static REPLACE_TRIED: AtomicUsize = AtomicUsize::new(0);
static REPLACE_APPLIED: AtomicUsize = AtomicUsize::new(0);

/// The lines (1-based, ascending, each once) of the comments in `span`, read
/// off the syntax tree's tokens: the comments inside an entry.
fn comment_lines_in(src: &str, span: &std::ops::Range<usize>) -> Vec<usize> {
    let tree = rustledger_parser::parse_structured(src);
    let mut lines: Vec<usize> = tree
        .descendants_with_tokens()
        .filter_map(rustledger_parser::NodeOrToken::into_token)
        .filter(|t| {
            matches!(
                t.kind(),
                rustledger_parser::SyntaxKind::COMMENT
                    | rustledger_parser::SyntaxKind::PERCENT_COMMENT
            )
        })
        .map(|t| u32::from(t.text_range().start()) as usize)
        .filter(|at| span.contains(at))
        .map(|at| src[..at].matches('\n').count() + 1)
        .collect();
    lines.dedup();
    lines
}

fn check(src: &str, c: &Choice) -> Result<(), TestCaseError> {
    let grammar = Beancount::default();
    let doc = grammar
        .parse(src)
        .map_err(|e| TestCaseError::fail(format!("{e}")))?;
    let entries = doc.entries().to_vec();
    let t = (!entries.is_empty()).then(|| c.target % entries.len());
    let Some((edit, expected)) = plan(c, doc.directives(), t) else {
        return Ok(());
    };
    let is_replace = matches!(edit, Edit::Replace { .. });
    let inner = match t {
        Some(t) if is_replace => comment_lines_in(src, &entries[t].span),
        _ => Vec::new(),
    };
    if inner.is_empty() {
        CASES.fetch_add(1, Ordering::Relaxed);
        if is_replace {
            REPLACE_TRIED.fetch_add(1, Ordering::Relaxed);
        }
    }
    let result = match t {
        None => apply::<_, ByteOffset>(&grammar, src, At::End, &edit),
        Some(t) => {
            let span = entries[t].span.clone();
            match c.address {
                0 => apply(&grammar, src, At::Entry(SpanStart(span)), &edit),
                1 => apply(
                    &grammar,
                    src,
                    At::Entry(ByteOffset(
                        span.start + (c.target % (span.end - span.start)),
                    )),
                    &edit,
                ),
                _ => {
                    let line = src[..span.start].matches('\n').count() + 1;
                    apply(&grammar, src, At::Entry(Line(line)), &edit)
                }
            }
        }
    };
    // A replace refuses exactly the entries with comments inside them, and
    // names exactly their lines.
    if !inner.is_empty() {
        prop_assert_eq!(
            result.as_ref().err(),
            Some(&EditError::InnerComments { lines: inner }),
            "{:?} on\n{}",
            edit,
            src
        );
        REPLACE_REFUSED.fetch_add(1, Ordering::Relaxed);
        return Ok(());
    }
    let edited = match result {
        Ok(e) => e,
        Err(EditError::NotCertified(why)) if under_push(src) => {
            let _ = why;
            return Ok(());
        }
        Err(e) => {
            return Err(TestCaseError::fail(format!("{edit:?} refused: {e}")));
        }
    };

    APPLIED.fetch_add(1, Ordering::Relaxed);
    if is_replace {
        REPLACE_APPLIED.fetch_add(1, Ordering::Relaxed);
    }

    // 1. Every byte outside the reported range is the source's.
    let (old, new) = (&edited.old_range, &edited.new_range);
    prop_assert_eq!(&src[..old.start], &edited.text[..new.start]);
    prop_assert_eq!(&src[old.end..], &edited.text[new.end..]);
    prop_assert_eq!(
        edited.text.len() - (new.end - new.start),
        src.len() - (old.end - old.start)
    );
    // 2. The range is the target entry's, or an insertion point between
    //    entries.
    if matches!(edit, Edit::Insert { .. }) {
        prop_assert!(old.is_empty(), "an insert replaced {old:?}");
        prop_assert!(
            !entries
                .iter()
                .any(|e| e.span.start < old.start && old.start < e.span.end),
            "inserted inside an entry at {}",
            old.start
        );
    } else {
        let span = &entries[t.expect("target")].span;
        prop_assert!(
            span.start <= old.start && old.end <= span.end,
            "{old:?} is outside the entry {span:?}"
        );
    }
    // 3. It re-parses to exactly the expected directives.
    let parsed = rustledger_parser::parse(&edited.text);
    prop_assert!(
        parsed.errors.is_empty(),
        "{:?}\n{}",
        parsed.errors,
        edited.text
    );
    prop_assert_eq!(parsed.directives.len(), expected.len());
    for (got, want) in parsed.directives.iter().zip(&expected) {
        prop_assert!(
            same_directive(&got.value, want),
            "{:?}\n!=\n{:?}\n{}",
            got.value,
            want,
            edited.text
        );
    }
    Ok(())
}

/// Random edits of random ledgers keep every byte they do not own and mean
/// exactly what they asked for.
#[test]
fn test_apply_keeps_untouched_bytes_on_generated_ledgers() {
    ledger_gen::run_property(
        rustledger_proptest::config!(256),
        || (ledger_gen::ledger(), choice()),
        |(src, c)| check(&src, &c),
    );
    let load = |n: &AtomicUsize| n.load(Ordering::Relaxed);
    let (cases, applied) = (load(&CASES), load(&APPLIED));
    let (refused, tried, replaced) = (
        load(&REPLACE_REFUSED),
        load(&REPLACE_TRIED),
        load(&REPLACE_APPLIED),
    );
    // The floors need enough cases to be more than noise (a run with
    // `PROPTEST_CASES=5` still checks every case it draws).
    if cases >= 100 {
        assert!(
            applied * 3 >= cases * 2,
            "only {applied} of {cases} cases applied an edit"
        );
        assert!(
            refused > 0 && tried > 0 && replaced * 2 >= tried,
            "replace: {replaced} of {tried} comment-free entries replaced, \
             {refused} entries with inner comments refused"
        );
    }
}
