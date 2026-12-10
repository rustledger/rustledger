//! Adding links to transaction headers, preserving every other byte of the
//! source (#3399: settling a statement period adds the statement's link to
//! the entries it settles).
//!
//! This is deliberately narrow: it is not a general edit API. Given a
//! source and the transactions to link (each named by where its directive
//! starts, the `Spanned` span start a parse or a load reports), it inserts
//! ` ^link` on each one's header line and changes nothing else. The
//! position comes from the concrete syntax tree
//! ([`ast::Transaction::link_insertion_offset`]): after the header's last token
//! (the narration, the last tag or link, or the flag when nothing follows
//! it), so before any trailing `;` comment and the line end, whatever the
//! line ending (`\n` or `\r\n`).
//!
//! It is idempotent: a link the transaction already carries (on its header
//! or on a tag-and-link continuation line) is not added again.
//!
//! File handling (which file a directive came from, refusing a file that
//! changed since it was loaded, writing atomically) is the loader's
//! `source_edit`, which calls this for each file.

use std::collections::BTreeMap;

use crate::cst::ast::{self, AstToken as _};

/// One link to add, to the transaction whose directive starts at byte
/// `at` of the source (its date).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinkRequest<'a> {
    /// Byte offset of the transaction's date in the source.
    pub at: usize,
    /// The link to add, without its `^`.
    pub link: &'a str,
}

/// One insertion made by [`add_links`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Insertion {
    /// Byte offset in the ORIGINAL source the text was inserted at.
    pub offset: usize,
    /// Byte offset of the transaction's date in the original source.
    pub at: usize,
    /// The inserted text: ` ^link`, one per link added to this transaction.
    pub text: String,
}

/// The result of [`add_links`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkEdit {
    /// The edited source. Equal to the input when nothing was added.
    pub text: String,
    /// What was inserted where, in source order. Empty when every link was
    /// already present.
    pub insertions: Vec<Insertion>,
    /// Requests skipped because the transaction already carries the link.
    pub already_present: usize,
}

impl LinkEdit {
    /// Whether the edit changes the source.
    #[must_use]
    pub const fn changed(&self) -> bool {
        !self.insertions.is_empty()
    }
}

/// Why [`add_links`] refused. It refuses the whole edit: nothing is
/// changed when any request cannot be honored.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkEditError {
    /// The link is not one the parser reads back as a single link token
    /// ([`crate::is_valid_link`]).
    InvalidLink {
        /// The rejected link.
        link: String,
    },
    /// No transaction starts at the offset.
    NoTransaction {
        /// The requested offset.
        at: usize,
    },
    /// The transaction's header is not well formed, so there is no position
    /// where an added link is sure to read back as one of its links.
    MalformedHeader {
        /// The transaction's offset.
        at: usize,
    },
}

impl std::fmt::Display for LinkEditError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidLink { link } => write!(f, "`^{link}` is not a valid link"),
            Self::NoTransaction { at } => write!(f, "no transaction starts at byte {at}"),
            Self::MalformedHeader { at } => write!(
                f,
                "the transaction at byte {at} has a malformed header; not adding a link to it"
            ),
        }
    }
}

impl std::error::Error for LinkEditError {}

/// One transaction's part of an edit: where its links go, the links it
/// has, and the links to add.
struct Pending<'r> {
    offset: usize,
    present: Vec<String>,
    adding: Vec<&'r str>,
}

/// Add each request's link to its transaction's header line in `source`.
///
/// Every byte outside the insertions is kept. Several links for one
/// transaction are inserted together, in request order. A request whose
/// link the transaction already has, or that an earlier request already
/// added, is counted in [`LinkEdit::already_present`] and changes nothing.
///
/// # Errors
///
/// [`LinkEditError`] when a link is invalid, no transaction starts at a
/// requested offset, or a transaction's header is malformed. Nothing is
/// edited then.
pub fn add_links(source: &str, requests: &[LinkRequest<'_>]) -> Result<LinkEdit, LinkEditError> {
    for r in requests {
        if !crate::is_valid_link(r.link) {
            return Err(LinkEditError::InvalidLink {
                link: r.link.to_string(),
            });
        }
    }
    if requests.is_empty() {
        return Ok(LinkEdit {
            text: source.to_string(),
            insertions: Vec::new(),
            already_present: 0,
        });
    }
    let file = ast::SourceFile::parse(source);
    // Each transaction by where its date starts.
    let transactions: BTreeMap<usize, ast::Transaction> = file
        .directives()
        .filter_map(|d| match d {
            ast::Directive::Transaction(t) => {
                let at = usize::from(t.date()?.syntax().text_range().start());
                Some((at, t))
            }
            _ => None,
        })
        .collect();

    let mut pending: BTreeMap<usize, Pending<'_>> = BTreeMap::new();
    let mut already_present = 0;
    for r in requests {
        let entry = match pending.entry(r.at) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => {
                let txn = transactions
                    .get(&r.at)
                    .ok_or(LinkEditError::NoTransaction { at: r.at })?;
                let offset = txn
                    .link_insertion_offset()
                    .ok_or(LinkEditError::MalformedHeader { at: r.at })?;
                let present = txn
                    .all_links()
                    .map(|l| l.syntax().text().trim_start_matches('^').to_string())
                    .collect();
                e.insert(Pending {
                    offset: usize::from(offset),
                    present,
                    adding: Vec::new(),
                })
            }
        };
        if entry.present.iter().any(|l| l == r.link) || entry.adding.contains(&r.link) {
            already_present += 1;
        } else {
            entry.adding.push(r.link);
        }
    }

    let mut insertions: Vec<Insertion> = pending
        .into_iter()
        .filter(|(_, p)| !p.adding.is_empty())
        .map(|(at, p)| Insertion {
            offset: p.offset,
            at,
            text: p.adding.iter().fold(String::new(), |mut text, l| {
                text.push_str(" ^");
                text.push_str(l);
                text
            }),
        })
        .collect();
    insertions.sort_by_key(|i| i.offset);

    let added: usize = insertions.iter().map(|i| i.text.len()).sum();
    let mut text = String::with_capacity(source.len() + added);
    let mut from = 0;
    for i in &insertions {
        text.push_str(&source[from..i.offset]);
        text.push_str(&i.text);
        from = i.offset;
    }
    text.push_str(&source[from..]);
    Ok(LinkEdit {
        text,
        insertions,
        already_present,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `add_links` on the transaction starting at the first `date` in `src`.
    fn add(src: &str, date: &str, link: &str) -> String {
        let at = src.find(date).expect("date in source");
        add_links(src, &[LinkRequest { at, link }])
            .expect("edit")
            .text
    }

    /// The links of each transaction of `src`, as the parser reads them.
    fn parsed_links(src: &str) -> Vec<Vec<String>> {
        let parsed = crate::parse(src);
        assert!(parsed.errors.is_empty(), "{:?}\n{src}", parsed.errors);
        parsed
            .directives
            .iter()
            .filter_map(|d| match &d.value {
                rustledger_core::Directive::Transaction(t) => Some(
                    t.links()
                        .iter()
                        .map(|l| l.as_str().to_string())
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn test_add_links_plain_header() {
        let src = "2026-11-14 * \"Grocer\" \"Food\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        assert_eq!(
            add(src, "2026-11-14", "stmt-a"),
            "2026-11-14 * \"Grocer\" \"Food\" ^stmt-a\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
        );
    }

    #[test]
    fn test_add_links_after_tags_and_links() {
        let src =
            "2026-11-14 * \"Grocer\" #food ^feed/1  #x\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let out = add(src, "2026-11-14", "stmt-a");
        assert_eq!(
            out,
            "2026-11-14 * \"Grocer\" #food ^feed/1  #x ^stmt-a\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
        );
        assert_eq!(parsed_links(&out), vec![vec!["feed/1", "stmt-a"]]);
    }

    #[test]
    fn test_add_links_before_inline_comment() {
        let src = "2026-11-14 * \"Grocer\"   ; bought \"milk\" ^not-a-link\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let out = add(src, "2026-11-14", "stmt-a");
        assert_eq!(
            out,
            "2026-11-14 * \"Grocer\" ^stmt-a   ; bought \"milk\" ^not-a-link\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
        );
        assert_eq!(parsed_links(&out), vec![vec!["stmt-a"]]);
    }

    #[test]
    fn test_add_links_glued_comment() {
        let src = "2026-11-14 * \"Grocer\";c\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let out = add(src, "2026-11-14", "stmt-a");
        assert_eq!(
            out,
            "2026-11-14 * \"Grocer\" ^stmt-a;c\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
        );
        assert_eq!(parsed_links(&out), vec![vec!["stmt-a"]]);
    }

    #[test]
    fn test_add_links_crlf() {
        let src = "2026-11-14 * \"Grocer\" ; c\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n";
        let out = add(src, "2026-11-14", "stmt-a");
        assert_eq!(
            out,
            "2026-11-14 * \"Grocer\" ^stmt-a ; c\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n"
        );
        assert_eq!(parsed_links(&out), vec![vec!["stmt-a"]]);
    }

    #[test]
    fn test_add_links_header_without_narration() {
        for (src, want) in [
            (
                "2026-11-14 *\n  Assets:Cash  -1 USD\n  Expenses:Food\n",
                "2026-11-14 * ^stmt-a\n  Assets:Cash  -1 USD\n  Expenses:Food\n",
            ),
            (
                "2026-11-14 txn ; c\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n",
                "2026-11-14 txn ^stmt-a ; c\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n",
            ),
            (
                "2026-11-14 ! #t\n  Assets:Cash  -1 USD\n  Expenses:Food\n",
                "2026-11-14 ! #t ^stmt-a\n  Assets:Cash  -1 USD\n  Expenses:Food\n",
            ),
        ] {
            let out = add(src, "2026-11-14", "stmt-a");
            assert_eq!(out, want);
            assert_eq!(parsed_links(&out), vec![vec!["stmt-a"]]);
        }
    }

    #[test]
    fn test_add_links_idempotent() {
        let src = "2026-11-14 * \"Grocer\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let once = add(src, "2026-11-14", "stmt-a");
        let twice = add_links(
            &once,
            &[LinkRequest {
                at: 0,
                link: "stmt-a",
            }],
        )
        .expect("edit");
        assert_eq!(twice.text, once);
        assert!(!twice.changed());
        assert_eq!(twice.already_present, 1);
    }

    #[test]
    fn test_add_links_present_on_continuation_line_is_kept() {
        let src = "2026-11-14 * \"Grocer\"\n  ^stmt-a #t\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let edit = add_links(
            src,
            &[LinkRequest {
                at: 0,
                link: "stmt-a",
            }],
        )
        .expect("edit");
        assert_eq!(edit.text, src);
        assert_eq!(edit.already_present, 1);
    }

    #[test]
    fn test_add_links_link_valued_metadata_is_not_a_link() {
        let src =
            "2026-11-14 * \"Grocer\"\n  ref: ^stmt-a\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let out = add(src, "2026-11-14", "stmt-a");
        assert!(
            out.starts_with("2026-11-14 * \"Grocer\" ^stmt-a\n"),
            "{out}"
        );
    }

    #[test]
    fn test_add_links_two_links_one_transaction_and_other_bytes_unchanged() {
        let src = "; head\n\n2026-11-14 * \"A\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n\n2026-11-15 * \"B\" ; keep\n  Assets:Cash  -2 USD\n  Expenses:Food\n; tail";
        let a = src.find("2026-11-14").expect("a");
        let b = src.find("2026-11-15").expect("b");
        let edit = add_links(
            src,
            &[
                LinkRequest { at: b, link: "s1" },
                LinkRequest { at: a, link: "s1" },
                LinkRequest { at: b, link: "s2" },
                LinkRequest { at: b, link: "s1" },
            ],
        )
        .expect("edit");
        assert_eq!(edit.already_present, 1);
        assert_eq!(edit.insertions.len(), 2);
        assert_eq!(
            edit.text,
            "; head\n\n2026-11-14 * \"A\" ^s1\n  Assets:Cash  -1 USD\n  Expenses:Food\n\n2026-11-15 * \"B\" ^s1 ^s2 ; keep\n  Assets:Cash  -2 USD\n  Expenses:Food\n; tail"
        );
        // Removing the inserted text gives back the original, byte for byte.
        let mut restored = edit.text.clone();
        for i in edit.insertions.iter().rev() {
            let shift: usize = edit
                .insertions
                .iter()
                .take_while(|j| j.offset < i.offset)
                .map(|j| j.text.len())
                .sum();
            restored.replace_range(i.offset + shift..i.offset + shift + i.text.len(), "");
        }
        assert_eq!(restored, src);
    }

    #[test]
    fn test_add_links_refuses_bad_requests() {
        let src = "2026-11-14 open Assets:Cash\n2026-11-14 * \"A\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        assert_eq!(
            add_links(src, &[LinkRequest { at: 0, link: "x" }]),
            Err(LinkEditError::NoTransaction { at: 0 })
        );
        let at = src.find("2026-11-14 *").expect("txn");
        assert_eq!(
            add_links(src, &[LinkRequest { at, link: "a b" }]),
            Err(LinkEditError::InvalidLink { link: "a b".into() })
        );
        let bad = "2026-11-14 * \"A\" #t \"B\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        assert_eq!(
            add_links(bad, &[LinkRequest { at: 0, link: "x" }]),
            Err(LinkEditError::MalformedHeader { at: 0 })
        );
    }

    #[test]
    fn test_is_valid_link() {
        assert!(crate::is_valid_link("stmt-card-2026-11"));
        assert!(crate::is_valid_link("simplefin-card/tx.7_9"));
        assert!(!crate::is_valid_link(""));
        assert!(!crate::is_valid_link("a b"));
        assert!(!crate::is_valid_link("^a"));
        assert!(!crate::is_valid_link("a;b"));
    }
}
