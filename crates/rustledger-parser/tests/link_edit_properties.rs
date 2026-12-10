//! `link_edit::add_links` on generated realistic ledgers (the formatter's
//! generator, `format_roundtrip_common/ledger_gen.rs`: every directive kind,
//! comments in every slot, tags and links on headers and continuation lines,
//! payee-less and string-less headers, CRLF, a BOM, no final newline):
//!
//! - the edited ledger parses clean, to the same directives as before except
//!   that each requested transaction gained the link;
//! - every byte outside the insertions is unchanged;
//! - applying the edit twice gives what applying it once gives.

use proptest::prelude::*;
use rustledger_core::Directive;
use rustledger_parser::format::same_directive;
use rustledger_parser::link_edit::{LinkRequest, add_links};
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
