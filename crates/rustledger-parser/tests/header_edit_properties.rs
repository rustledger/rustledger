//! `header_edit` on generated realistic ledgers (the formatter's generator,
//! `format_roundtrip_common/ledger_gen.rs`: every directive kind, comments in
//! every slot, tags and links on headers and continuation lines, payee-less
//! and string-less headers, every flag form, CRLF, a BOM, no final newline):
//!
//! - `add_links`: the edited ledger parses clean, to the same directives as
//!   before except that each requested transaction gained the link;
//! - `edit_headers` (date, guarded flag, links added and removed): the same,
//!   except for exactly the date, flag and links asked for, and each
//!   replacement covers only the date or flag token, or a removed link with
//!   the blank before it;
//! - every byte outside the replacements is unchanged;
//! - applying an edit twice gives what applying it once gives.

use proptest::prelude::*;
use rustledger_core::Directive;
use rustledger_parser::format::same_directive;
use rustledger_parser::header_edit::{
    FlagChange, FlagOutcome, HeaderEdit, LinkRequest, add_links, edit_headers,
};
use rustledger_parser::parse;

#[path = "format_roundtrip_common/ledger_gen.rs"]
mod ledger_gen;

/// A ledger, and which of its transactions to link (bit `i % 64` of the mask
/// for the `i`th one).
fn ledger_and_mask() -> impl Strategy<Value = (String, u64)> {
    (ledger_gen::ledger(), any::<u64>())
}

/// The requests for `src`: `stmt-x` on the masked transactions, and a
/// second link `stmt-y/2` on every third of those.
fn requests(src: &str, mask: u64) -> Vec<(usize, &'static str)> {
    let parsed = parse(src);
    let mut out = Vec::new();
    for (i, d) in parsed
        .directives
        .iter()
        .filter(|d| matches!(d.value, Directive::Transaction(_)))
        .enumerate()
    {
        if mask & (1 << (i % 64)) != 0 {
            out.push((d.span.start(), "stmt-x"));
            if i % 3 == 0 {
                out.push((d.span.start(), "stmt-y/2"));
            }
        }
    }
    out
}

#[test]
fn test_add_links_on_generated_ledgers() {
    ledger_gen::run_property(
        rustledger_proptest::config!(256),
        ledger_and_mask,
        |(src, mask)| {
            let before = parse(&src);
            prop_assert!(
                before.errors.is_empty(),
                "generator produced a broken ledger: {:?}\n{src:?}",
                before.errors
            );
            let wanted = requests(&src, mask);
            let reqs: Vec<LinkRequest<'_>> = wanted
                .iter()
                .map(|&(at, link)| LinkRequest { at, link })
                .collect();
            let edit = add_links(&src, &reqs)
                .map_err(|e| TestCaseError::fail(format!("add_links refused: {e}\n{src:?}")))?;

            // Every other byte unchanged: the edited text is the original
            // with the insertions spliced in at their offsets, and each
            // insertion is only ` ^link`s.
            for i in &edit.insertions {
                prop_assert!(i.text.starts_with(" ^"), "{:?}", i.text);
            }
            let mut rebuilt = String::new();
            let mut from = 0;
            for i in &edit.insertions {
                rebuilt.push_str(&src[from..i.offset]);
                rebuilt.push_str(&i.text);
                from = i.offset;
            }
            rebuilt.push_str(&src[from..]);
            prop_assert_eq!(&rebuilt, &edit.text);

            // The same directives, each requested transaction with its link.
            let after = parse(&edit.text);
            prop_assert!(
                after.errors.is_empty(),
                "the edit broke the ledger: {:?}\n{:?}",
                after.errors,
                edit.text
            );
            prop_assert_eq!(before.directives.len(), after.directives.len());
            for (b, a) in before.directives.iter().zip(&after.directives) {
                let mut expected = b.value.clone();
                if let Directive::Transaction(t) = &mut expected {
                    for &(at, link) in &wanted {
                        if at == b.span.start() {
                            t.links_mut().insert(link.into());
                        }
                    }
                }
                prop_assert!(
                    same_directive(&expected, &a.value),
                    "directive changed beyond its link:\nexpected {:?}\nactual   {:?}\n{:?}",
                    expected,
                    a.value,
                    edit.text
                );
            }
            prop_assert_eq!(before.options.len(), after.options.len());
            prop_assert_eq!(before.includes.len(), after.includes.len());

            // Twice is once: the same requests, at the transactions' new
            // offsets, change nothing.
            let again = requests(&edit.text, mask);
            let reqs: Vec<LinkRequest<'_>> = again
                .iter()
                .map(|&(at, link)| LinkRequest { at, link })
                .collect();
            let twice = add_links(&edit.text, &reqs)
                .map_err(|e| TestCaseError::fail(format!("second add_links refused: {e}")))?;
            prop_assert_eq!(&twice.text, &edit.text);
            prop_assert!(!twice.changed());
            Ok(())
        },
    );
}

/// The header edits for `src`: on the masked transactions, a date moved
/// forward by 0 to 7 days, a guarded flag change (`!` → `*` on even ones,
/// `*` → `!` on odd ones) and a link; every third one only gets the link,
/// and every other one also has all its own links removed (those on the
/// header go; those on continuation lines stay).
fn header_edits(src: &str, mask: u64) -> Vec<HeaderEdit<'static>> {
    let parsed = parse(src);
    let mut out = Vec::new();
    for (i, d) in parsed.directives.iter().enumerate() {
        let Directive::Transaction(t) = &d.value else {
            continue;
        };
        if mask & (1 << (i % 64)) == 0 {
            continue;
        }
        let mut edit = HeaderEdit {
            at: d.span.start(),
            links: vec!["simplefin-x/new"],
            ..HeaderEdit::default()
        };
        if i % 2 == 1 {
            // Leaked: the edit borrows its links, and this test outlives
            // every case anyway.
            edit.remove_links = t
                .links()
                .iter()
                .map(|l| &*Box::leak(l.as_str().to_string().into_boxed_str()))
                .collect();
        }
        if i % 3 != 0 {
            let mut date = t.date;
            for _ in 0..(mask >> (i % 61)) % 8 {
                date = date.tomorrow().unwrap_or(date);
            }
            edit.date = Some(date);
            edit.flag = Some(if i % 2 == 0 {
                FlagChange {
                    expect: '!',
                    to: '*',
                }
            } else {
                FlagChange {
                    expect: '*',
                    to: '!',
                }
            });
        }
        out.push(edit);
    }
    out
}

#[test]
fn test_edit_headers_on_generated_ledgers() {
    ledger_gen::run_property(
        rustledger_proptest::config!(256),
        ledger_and_mask,
        |(src, mask)| {
            let before = parse(&src);
            prop_assert!(
                before.errors.is_empty(),
                "generator produced a broken ledger: {:?}\n{src:?}",
                before.errors
            );
            let edits = header_edits(&src, mask);
            let result = edit_headers(&src, &edits)
                .map_err(|e| TestCaseError::fail(format!("edit_headers refused: {e}\n{src:?}")))?;

            // Every other byte unchanged: the edited text is the original
            // with the splices applied, and each splice replaces only a date
            // token, a flag token, or nothing (a ` ^link` insertion).
            let mut rebuilt = String::new();
            let mut from = 0;
            for s in &result.splices {
                prop_assert!(s.offset >= from, "overlapping splices");
                let removed = &src[s.offset..s.offset + s.removed];
                let ok = if s.removed == 0 {
                    s.inserted.starts_with(" ^")
                } else if s.inserted.is_empty() {
                    let link = removed.trim_start_matches([' ', '\t']);
                    link.starts_with('^') && !link.contains(char::is_whitespace)
                } else if s.offset == s.at {
                    rustledger_parser::parse_date(removed).is_ok()
                } else {
                    matches!(removed, "*" | "!" | "txn" | "P" | "#")
                        && matches!(s.inserted.as_str(), "*" | "!")
                };
                prop_assert!(ok, "splice {:?} replaced {:?}", s, removed);
                rebuilt.push_str(&src[from..s.offset]);
                rebuilt.push_str(&s.inserted);
                from = s.offset + s.removed;
            }
            rebuilt.push_str(&src[from..]);
            prop_assert_eq!(&rebuilt, &result.text);

            // The same directives except the date, flag and links asked for.
            let after = parse(&result.text);
            prop_assert!(
                after.errors.is_empty(),
                "the edit broke the ledger: {:?}\n{:?}",
                after.errors,
                result.text
            );
            prop_assert_eq!(before.directives.len(), after.directives.len());
            for (b, a) in before.directives.iter().zip(&after.directives) {
                let mut expected = b.value.clone();
                if let Directive::Transaction(t) = &mut expected
                    && let Some(e) = edits.iter().find(|e| e.at == b.span.start())
                {
                    let outcome = result
                        .outcomes
                        .iter()
                        .find(|o| o.at == e.at)
                        .ok_or_else(|| TestCaseError::fail("no outcome"))?;
                    if let Some(date) = e.date {
                        t.date = date;
                    }
                    if let (Some(change), Some(FlagOutcome::Changed)) = (e.flag, &outcome.flag) {
                        prop_assert_eq!(t.flag, change.expect);
                        t.flag = change.to;
                    }
                    for link in &e.links {
                        t.links_mut().insert((*link).into());
                    }
                    for link in &outcome.links_removed {
                        if !outcome.links_kept.contains(link) {
                            let kept: rustledger_core::LinkSet = t
                                .links()
                                .iter()
                                .filter(|l| l.as_str() != link)
                                .cloned()
                                .collect();
                            t.set_links(kept);
                        }
                    }
                }
                prop_assert!(
                    same_directive(&expected, &a.value),
                    "directive changed beyond its date, flag and links:\nexpected {:?}\nactual   {:?}\n{:?}",
                    expected,
                    a.value,
                    result.text
                );
            }
            prop_assert_eq!(before.options.len(), after.options.len());
            prop_assert_eq!(before.includes.len(), after.includes.len());

            // Twice is once: the same edits at the transactions' offsets in
            // the edited text change nothing more.
            let offsets: Vec<usize> = before
                .directives
                .iter()
                .zip(&after.directives)
                .filter(|(b, _)| edits.iter().any(|e| e.at == b.span.start()))
                .map(|(_, a)| a.span.start())
                .collect();
            let again: Vec<HeaderEdit<'static>> = edits
                .iter()
                .zip(offsets)
                .map(|(e, at)| HeaderEdit { at, ..e.clone() })
                .collect();
            let twice = edit_headers(&result.text, &again)
                .map_err(|e| TestCaseError::fail(format!("second edit refused: {e}")))?;
            prop_assert_eq!(&twice.text, &result.text);
            Ok(())
        },
    );
}

/// `src` with a `simplefin-pending: TRUE` marker line after the header of
/// each masked transaction where the parser reads it back as that
/// transaction's own metadata, and those transactions' offsets in the
/// result (decision 24).
fn with_markers(src: &str, mask: u64) -> (String, Vec<usize>) {
    let mut text = src.to_string();
    // From the last transaction back, so earlier offsets stay valid.
    let starts: Vec<usize> = parse(src)
        .directives
        .iter()
        .filter(|d| matches!(d.value, Directive::Transaction(_)))
        .enumerate()
        .filter(|(i, _)| mask & (1 << (i % 64)) != 0)
        .map(|(_, d)| d.span.start())
        .collect();
    for &at in starts.iter().rev() {
        let Some(nl) = text[at..].find('\n') else {
            continue;
        };
        let eol = if text[..at + nl].ends_with('\r') {
            "\r\n"
        } else {
            "\n"
        };
        let mut candidate = text.clone();
        candidate.insert_str(at + nl + 1, &format!("  simplefin-pending: TRUE{eol}"));
        let parsed = parse(&candidate);
        let attached = parsed.errors.is_empty()
            && parsed.directives.iter().any(|d| {
                d.span.start() == at
                    && matches!(&d.value, Directive::Transaction(t)
                        if matches!(t.meta.get("simplefin-pending"), Some(rustledger_core::MetaValue::Bool(true))))
            });
        if attached {
            text = candidate;
        }
    }
    let marked: Vec<usize> = parse(&text)
        .directives
        .iter()
        .filter(|d| {
            matches!(&d.value, Directive::Transaction(t)
                if t.meta.get("simplefin-pending").is_some())
        })
        .map(|d| d.span.start())
        .collect();
    (text, marked)
}

#[test]
fn test_remove_marker_on_generated_ledgers() {
    ledger_gen::run_property(
        rustledger_proptest::config!(256),
        ledger_and_mask,
        |(src, mask)| {
            prop_assume!(parse(&src).errors.is_empty());
            let (marked, offsets) = with_markers(&src, mask);
            let edits: Vec<HeaderEdit<'static>> = offsets
                .iter()
                .map(|&at| HeaderEdit {
                    at,
                    remove_meta: vec!["simplefin-pending"],
                    ..HeaderEdit::default()
                })
                .collect();
            let result = edit_headers(&marked, &edits).map_err(|e| {
                TestCaseError::fail(format!("edit_headers refused: {e}\n{marked:?}"))
            })?;
            // Removing the markers gives back exactly the ledger without
            // them: nothing else changed, every other byte is the same.
            prop_assert_eq!(&result.text, &src);
            prop_assert_eq!(
                result
                    .outcomes
                    .iter()
                    .filter(|o| !o.meta_removed.is_empty())
                    .count(),
                offsets.len()
            );
            // Twice is once: at the transactions' offsets in the result, the
            // same edits change nothing.
            let again: Vec<HeaderEdit<'static>> = parse(&result.text)
                .directives
                .iter()
                .filter(|d| matches!(d.value, Directive::Transaction(_)))
                .map(|d| HeaderEdit {
                    at: d.span.start(),
                    remove_meta: vec!["simplefin-pending"],
                    ..HeaderEdit::default()
                })
                .collect();
            let twice = edit_headers(&result.text, &again)
                .map_err(|e| TestCaseError::fail(format!("second edit refused: {e}")))?;
            prop_assert!(!twice.changed());
            prop_assert_eq!(&twice.text, &result.text);
            Ok(())
        },
    );
}
