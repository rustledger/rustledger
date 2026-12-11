//! Narrow, byte-preserving edits of transaction headers (#3399, ingestion
//! decisions 4 and 18).
//!
//! Not a general edit API: an edit touches only the header line's own
//! tokens, and one importer-owned metadata line, in only these ways:
//!
//! - **replace the date** token (a feed entry moves to its posting date);
//! - **replace the flag** token, guarded by the flag it must currently be
//!   (`!` to `*` when a pending charge posts, and only while it is still
//!   the importer's `!`);
//! - **add links** (` ^link` after the header's last token: the narration,
//!   the last tag or link, or the flag when nothing follows it; so before
//!   any trailing `;` comment and the line end, `\n` or `\r\n`).
//! - **remove links** from the header line, each with the blank run before
//!   it (feed links once a statement settles the entry, decision 55).
//! - **remove a marker line**: the transaction-level metadata line of a
//!   given key whose value is `TRUE` (`simplefin-pending: TRUE`, which the
//!   importer writes on a pending charge and removes when it posts,
//!   decision 24). The whole line goes, its indentation and line end
//!   included. Only a line that is exactly `<indent><key>: TRUE` is removed;
//!   a trailing comment, another value form or the key twice is refused,
//!   and a `FALSE` value is left alone.
//!
//! Every other byte of the source is kept: postings, payee and narration,
//! tags, other links, metadata, comments, spacing. Each transaction is named
//! by where its date starts (the `Spanned` span start a parse or a load
//! reports), and its tokens are found in the concrete syntax tree. A
//! transaction whose header is not well formed
//! ([`ast::Transaction::has_well_formed_header`]) is refused, never guessed
//! at.
//!
//! Edits are idempotent: a link the transaction already carries (on its
//! header or on a tag-and-link continuation line) is not added again, a date
//! already right is not rewritten, and a flag already at its target is left,
//! and a marker already gone is not looked for again.
//!
//! [`add_links`] is the links-only form `rledger settle` uses. File handling
//! (which file a directive came from, the content-hash check, the
//! all-or-nothing write) is the loader's `source_edit` and the CLI's swap.

use std::collections::BTreeMap;

use rustledger_core::NaiveDate;

use crate::cst::ast::{self, AstNode as _, AstToken as _};

/// A guarded flag change: replace the flag with `to` only while it is
/// `expect`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FlagChange {
    /// The flag the transaction must have now (`txn` counts as `*`).
    pub expect: char,
    /// The flag to write: `*` or `!`.
    pub to: char,
}

/// The edit of one transaction's header.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HeaderEdit<'a> {
    /// Byte offset of the transaction's date in the source.
    pub at: usize,
    /// The new date, if it changes.
    pub date: Option<NaiveDate>,
    /// The guarded flag change, if any.
    pub flag: Option<FlagChange>,
    /// Links to add, without their `^`.
    pub links: Vec<&'a str>,
    /// Links to remove from the header line, without their `^`. A link
    /// only on a tag-and-link continuation line is kept (and reported in
    /// [`HeaderOutcome::links_kept`]): removing it could leave a blank
    /// line, which ends the transaction.
    pub remove_links: Vec<&'a str>,
    /// Metadata keys whose `<key>: TRUE` line to remove (importer-owned
    /// markers, e.g. `simplefin-pending`).
    pub remove_meta: Vec<&'a str>,
}

/// One replacement made in the source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Splice {
    /// Byte offset in the ORIGINAL source.
    pub offset: usize,
    /// How many original bytes were replaced (0 for an insertion).
    pub removed: usize,
    /// The text written there.
    pub inserted: String,
    /// The transaction's offset (its date) in the original source.
    pub at: usize,
}

/// What happened to a guarded flag change.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlagOutcome {
    /// The flag was `expect` and is now `to`.
    Changed,
    /// The flag already was `to`; nothing written.
    AlreadySet,
    /// The flag was neither: it is the user's, and was kept.
    Kept {
        /// The flag found.
        found: String,
    },
}

/// What an edit did to one transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeaderOutcome {
    /// The transaction's offset (its date) in the original source.
    pub at: usize,
    /// Whether the date was rewritten (false when it already was the date).
    pub date_changed: bool,
    /// The flag change's outcome, when one was asked for.
    pub flag: Option<FlagOutcome>,
    /// Links added, in order.
    pub links_added: Vec<String>,
    /// Links asked for that the transaction already had (or that were asked
    /// for twice).
    pub links_present: usize,
    /// Links removed from the header line, in order.
    pub links_removed: Vec<String>,
    /// Links asked to be removed that are on a tag-and-link continuation
    /// line, and so stay links of the transaction.
    pub links_kept: Vec<String>,
    /// Marker keys whose line was removed.
    pub meta_removed: Vec<String>,
}

/// The result of [`edit_headers`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeaderEditResult {
    /// The edited source; equal to the input when nothing changed.
    pub text: String,
    /// The replacements, in source order, non-overlapping.
    pub splices: Vec<Splice>,
    /// Per transaction edited, in source order.
    pub outcomes: Vec<HeaderOutcome>,
}

impl HeaderEditResult {
    /// Whether the edit changes the source.
    #[must_use]
    pub const fn changed(&self) -> bool {
        !self.splices.is_empty()
    }
}

/// Why an edit was refused. The whole edit is refused: nothing changes when
/// any part of it cannot be honored.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeaderEditError {
    /// The link is not one the parser reads back as a single link token
    /// ([`crate::is_valid_link`]).
    InvalidLink {
        /// The rejected link.
        link: String,
    },
    /// A flag change writes something other than `*` or `!`.
    InvalidFlag {
        /// The rejected flag.
        flag: char,
    },
    /// No transaction starts at the offset.
    NoTransaction {
        /// The requested offset.
        at: usize,
    },
    /// The transaction's header is not well formed.
    MalformedHeader {
        /// The transaction's offset.
        at: usize,
    },
    /// Two edits of one transaction ask for different dates or flags, or to
    /// add and remove the same link.
    Conflicting {
        /// The transaction's offset.
        at: usize,
    },
    /// A marker line to remove is not exactly `<key>: TRUE`.
    MalformedMeta {
        /// The transaction's offset.
        at: usize,
        /// The key.
        key: String,
    },
}

impl std::fmt::Display for HeaderEditError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidLink { link } => write!(f, "`^{link}` is not a valid link"),
            Self::InvalidFlag { flag } => {
                write!(
                    f,
                    "`{flag}` is not a flag a header edit writes (`*` or `!`)"
                )
            }
            Self::NoTransaction { at } => write!(f, "no transaction starts at byte {at}"),
            Self::MalformedHeader { at } => write!(
                f,
                "the transaction at byte {at} has a malformed header; not editing it"
            ),
            Self::Conflicting { at } => write!(
                f,
                "conflicting edits of the transaction at byte {at} (two dates, two flags, or one link both added and removed)"
            ),
            Self::MalformedMeta { at, key } => write!(
                f,
                "the transaction at byte {at} has a `{key}:` line that is not exactly `{key}: TRUE`; not removing it"
            ),
        }
    }
}

impl std::error::Error for HeaderEditError {}

/// One transaction's merged edit.
#[derive(Default)]
struct Merged<'r> {
    date: Option<NaiveDate>,
    flag: Option<FlagChange>,
    links: Vec<&'r str>,
    remove_links: Vec<&'r str>,
    remove_meta: Vec<&'r str>,
}

/// The date written in the style of `old` (`-` or `/` separators).
fn date_text(date: NaiveDate, old: &str) -> String {
    let sep = if old.contains('/') { '/' } else { '-' };
    format!(
        "{:04}{sep}{:02}{sep}{:02}",
        date.year(),
        date.month(),
        date.day()
    )
}

/// The flag `token` stands for: `txn` is `*`.
fn flag_char(flag: &ast::TransactionFlag) -> Option<char> {
    let text = flag.text();
    if text == "txn" {
        return Some('*');
    }
    let mut chars = text.chars();
    let c = chars.next()?;
    chars.next().is_none().then_some(c)
}

/// Apply `edits` to `source`.
///
/// Edits of one transaction (several with the same `at`) are merged: their
/// links are added together, in order; their dates and flags must agree.
///
/// # Errors
///
/// [`HeaderEditError`] when a link or flag is invalid, no transaction starts
/// at an edit's offset, a header is malformed, or edits conflict. Nothing is
/// edited then.
pub fn edit_headers(
    source: &str,
    edits: &[HeaderEdit<'_>],
) -> Result<HeaderEditResult, HeaderEditError> {
    let mut merged: BTreeMap<usize, Merged<'_>> = BTreeMap::new();
    for e in edits {
        for link in e.links.iter().chain(&e.remove_links) {
            if !crate::is_valid_link(link) {
                return Err(HeaderEditError::InvalidLink {
                    link: (*link).to_string(),
                });
            }
        }
        if let Some(f) = e.flag
            && !matches!(f.to, '*' | '!')
        {
            return Err(HeaderEditError::InvalidFlag { flag: f.to });
        }
        let m = merged.entry(e.at).or_default();
        let date_conflict = m.date.zip(e.date).is_some_and(|(a, b)| a != b);
        let flag_conflict = m.flag.zip(e.flag).is_some_and(|(a, b)| a != b);
        if date_conflict || flag_conflict {
            return Err(HeaderEditError::Conflicting { at: e.at });
        }
        m.date = m.date.or(e.date);
        m.flag = m.flag.or(e.flag);
        m.links.extend(e.links.iter().copied());
        m.remove_links.extend(e.remove_links.iter().copied());
        if m.links.iter().any(|l| m.remove_links.contains(l)) {
            return Err(HeaderEditError::Conflicting { at: e.at });
        }
        m.remove_meta.extend(e.remove_meta.iter().copied());
    }
    if merged.is_empty() {
        return Ok(HeaderEditResult {
            text: source.to_string(),
            splices: Vec::new(),
            outcomes: Vec::new(),
        });
    }

    let file = ast::SourceFile::parse(source);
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

    let mut splices = Vec::new();
    let mut outcomes = Vec::new();
    for (at, m) in merged {
        let txn = transactions
            .get(&at)
            .ok_or(HeaderEditError::NoTransaction { at })?;
        if !txn.has_well_formed_header() {
            return Err(HeaderEditError::MalformedHeader { at });
        }
        let malformed = HeaderEditError::MalformedHeader { at };
        let mut outcome = HeaderOutcome {
            at,
            date_changed: false,
            flag: None,
            links_added: Vec::new(),
            links_present: 0,
            links_removed: Vec::new(),
            links_kept: Vec::new(),
            meta_removed: Vec::new(),
        };

        if let Some(date) = m.date {
            let token = txn.date().ok_or_else(|| malformed.clone())?;
            let old = token.syntax().text();
            let new = date_text(date, old);
            if new != old {
                let range = token.syntax().text_range();
                splices.push(Splice {
                    offset: usize::from(range.start()),
                    removed: usize::from(range.len()),
                    inserted: new,
                    at,
                });
                outcome.date_changed = true;
            }
        }

        if let Some(change) = m.flag {
            let flag = txn.flag().ok_or_else(|| malformed.clone())?;
            let current = flag_char(&flag);
            outcome.flag = Some(if current == Some(change.to) && flag.text() != "txn" {
                FlagOutcome::AlreadySet
            } else if current == Some(change.expect) {
                let range = flag.syntax().text_range();
                splices.push(Splice {
                    offset: usize::from(range.start()),
                    removed: usize::from(range.len()),
                    inserted: change.to.to_string(),
                    at,
                });
                FlagOutcome::Changed
            } else {
                FlagOutcome::Kept {
                    found: flag.text().to_string(),
                }
            });
        }

        if !m.remove_links.is_empty() {
            let mut seen: Vec<&str> = Vec::new();
            for link in m.remove_links {
                if seen.contains(&link) {
                    continue;
                }
                seen.push(link);
                let ranges = txn.header_link_ranges(link);
                for range in &ranges {
                    splices.push(Splice {
                        offset: usize::from(range.start()),
                        removed: usize::from(range.len()),
                        inserted: String::new(),
                        at,
                    });
                }
                if !ranges.is_empty() {
                    outcome.links_removed.push(link.to_string());
                }
                // Still a link of the transaction (on a continuation line).
                let on_header = ranges.len();
                let total = txn
                    .all_links()
                    .filter(|l| l.syntax().text().strip_prefix('^') == Some(link))
                    .count();
                if total > on_header {
                    outcome.links_kept.push(link.to_string());
                }
            }
        }

        if !m.links.is_empty() {
            let present: Vec<String> = txn
                .all_links()
                .map(|l| l.syntax().text().trim_start_matches('^').to_string())
                .collect();
            let mut inserted = String::new();
            for link in m.links {
                if present.iter().any(|l| l == link)
                    || outcome.links_added.iter().any(|l| l == link)
                {
                    outcome.links_present += 1;
                } else {
                    inserted.push_str(" ^");
                    inserted.push_str(link);
                    outcome.links_added.push(link.to_string());
                }
            }
            if !inserted.is_empty() {
                let offset = txn.link_insertion_offset().ok_or(malformed)?;
                splices.push(Splice {
                    offset: usize::from(offset),
                    removed: 0,
                    inserted,
                    at,
                });
            }
        }
        for key in m.remove_meta {
            if outcome.meta_removed.iter().any(|k| k == key) {
                continue;
            }
            if let Some(range) = marker_line(source, txn, key, at)? {
                splices.push(Splice {
                    offset: range.start,
                    removed: range.len(),
                    inserted: String::new(),
                    at,
                });
                outcome.meta_removed.push(key.to_string());
            }
        }
        outcomes.push(outcome);
    }
    // Within a header the date, the flag, the removed links and the
    // insertion point come in that order (a removed link ends at or before
    // the insertion point), and a marker line follows the header, so sorting
    // by offset keeps the splices disjoint.
    splices.sort_by_key(|s| s.offset);

    let delta: isize = splices
        .iter()
        .map(|s| s.inserted.len().cast_signed() - s.removed.cast_signed())
        .sum();
    let mut text = String::with_capacity(source.len().saturating_add_signed(delta));
    let mut from = 0;
    for s in &splices {
        text.push_str(&source[from..s.offset]);
        text.push_str(&s.inserted);
        from = s.offset + s.removed;
    }
    text.push_str(&source[from..]);
    Ok(HeaderEditResult {
        text,
        splices,
        outcomes,
    })
}

/// The byte range of `txn`'s transaction-level `<key>: TRUE` line, its
/// indentation and its line end (`\n` or `\r\n`) included, to remove.
/// `None` when the transaction has no such key, or its value is `FALSE`.
///
/// # Errors
///
/// [`HeaderEditError::MalformedMeta`] when the key is there but its line is
/// not exactly `<indent><key>: TRUE` (a trailing comment, another value
/// form), or the key is there twice: removing it would remove something the
/// user wrote, or guess which line is meant.
fn marker_line(
    source: &str,
    txn: &ast::Transaction,
    key: &str,
    at: usize,
) -> Result<Option<std::ops::Range<usize>>, HeaderEditError> {
    let malformed = || HeaderEditError::MalformedMeta {
        at,
        key: key.to_string(),
    };
    let mut entries = txn
        .meta_entries()
        .filter(|m| m.key().is_some_and(|k| k.text_without_colon() == key));
    let Some(entry) = entries.next() else {
        return Ok(None);
    };
    if entries.next().is_some() {
        return Err(malformed());
    }
    match entry.value_bool() {
        Some(true) => {}
        Some(false) => return Ok(None),
        None => return Err(malformed()),
    }
    let range = entry.syntax().text_range();
    let start = usize::from(range.start());
    let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
    let line_end = source[start..]
        .find('\n')
        .map_or(source.len(), |i| start + i + 1);
    let line = &source[line_start..line_end];
    let content = line.trim_end_matches(['\n', '\r']);
    let indent = content.len() - content.trim_start_matches([' ', '\t']).len();
    let body = &content[indent..];
    let exact = indent > 0
        && body
            .strip_prefix(key)
            .and_then(|rest| rest.strip_prefix(':'))
            .is_some_and(|value| value.trim_matches([' ', '\t']) == "TRUE");
    if !exact {
        return Err(malformed());
    }
    Ok(Some(line_start..line_end))
}

/// One link to add, to the transaction whose directive starts at byte
/// `at` of the source (its date).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinkRequest<'a> {
    /// Byte offset of the transaction's date in the source.
    pub at: usize,
    /// The link to add, without its `^`.
    pub link: &'a str,
}

/// Add each request's link to its transaction's header line in `source`:
/// [`edit_headers`] with links only.
///
/// Several links for one transaction are inserted together, in request
/// order. A request whose link the transaction already has, or that an
/// earlier request already added, is counted in
/// [`LinkEdit::already_present`] and changes nothing.
///
/// # Errors
///
/// As [`edit_headers`]: an invalid link, no transaction at an offset, or a
/// malformed header. Nothing is edited then.
pub fn add_links(source: &str, requests: &[LinkRequest<'_>]) -> Result<LinkEdit, HeaderEditError> {
    let edits: Vec<HeaderEdit<'_>> = requests
        .iter()
        .map(|r| HeaderEdit {
            at: r.at,
            links: vec![r.link],
            ..HeaderEdit::default()
        })
        .collect();
    let result = edit_headers(source, &edits)?;
    Ok(LinkEdit {
        already_present: result.outcomes.iter().map(|o| o.links_present).sum(),
        insertions: result
            .splices
            .into_iter()
            .map(|s| Insertion {
                offset: s.offset,
                at: s.at,
                text: s.inserted,
            })
            .collect(),
        text: result.text,
    })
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
            Err(HeaderEditError::NoTransaction { at: 0 })
        );
        let at = src.find("2026-11-14 *").expect("txn");
        assert_eq!(
            add_links(src, &[LinkRequest { at, link: "a b" }]),
            Err(HeaderEditError::InvalidLink { link: "a b".into() })
        );
        let bad = "2026-11-14 * \"A\" #t \"B\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        assert_eq!(
            add_links(bad, &[LinkRequest { at: 0, link: "x" }]),
            Err(HeaderEditError::MalformedHeader { at: 0 })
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

    fn date(s: &str) -> NaiveDate {
        s.parse().expect("date")
    }

    const PENDING: &str = "; before\r\n2026-11-12 ! \"Grocer\" \"\" #food ^simplefin-c/old  ; was pending\r\n  rledger-transacted: 2026-11-12\r\n  Liabilities:Card  -42.10 USD ; card\r\n  Expenses:Food\r\n; after\r\n";

    fn posted_edit(at: usize) -> HeaderEdit<'static> {
        HeaderEdit {
            at,
            date: Some(date("2026-11-14")),
            flag: Some(FlagChange {
                expect: '!',
                to: '*',
            }),
            links: vec!["simplefin-c/new"],
            ..HeaderEdit::default()
        }
    }

    #[test]
    fn test_edit_headers_pending_charge_posts() {
        let at = PENDING.find("2026-11-12 !").expect("txn");
        let r = edit_headers(PENDING, &[posted_edit(at)]).expect("edit");
        assert_eq!(
            r.text,
            "; before\r\n2026-11-14 * \"Grocer\" \"\" #food ^simplefin-c/old ^simplefin-c/new  ; was pending\r\n  rledger-transacted: 2026-11-12\r\n  Liabilities:Card  -42.10 USD ; card\r\n  Expenses:Food\r\n; after\r\n"
        );
        assert_eq!(r.splices.len(), 3);
        assert_eq!(
            r.outcomes,
            vec![HeaderOutcome {
                at,
                date_changed: true,
                flag: Some(FlagOutcome::Changed),
                links_added: vec!["simplefin-c/new".into()],
                links_present: 0,
                links_removed: Vec::new(),
                links_kept: Vec::new(),
                meta_removed: Vec::new(),
            }]
        );
        // Applying it again changes nothing.
        let at = r.text.find("2026-11-14").expect("txn");
        let again = edit_headers(&r.text, &[posted_edit(at)]).expect("edit");
        assert_eq!(again.text, r.text);
        assert!(!again.changed());
        assert_eq!(again.outcomes[0].flag, Some(FlagOutcome::AlreadySet));
        assert_eq!(again.outcomes[0].links_present, 1);
    }

    #[test]
    fn test_edit_headers_flag_guard_keeps_the_users_flag() {
        for (flag, outcome) in [
            ("#", FlagOutcome::Kept { found: "#".into() }),
            ("P", FlagOutcome::Kept { found: "P".into() }),
            ("*", FlagOutcome::AlreadySet),
            (
                "txn",
                FlagOutcome::Kept {
                    found: "txn".into(),
                },
            ),
        ] {
            let src = format!("2026-11-12 {flag} \"A\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n");
            let r = edit_headers(
                &src,
                &[HeaderEdit {
                    at: 0,
                    flag: Some(FlagChange {
                        expect: '!',
                        to: '*',
                    }),
                    ..HeaderEdit::default()
                }],
            )
            .expect("edit");
            assert_eq!(r.text, src, "{flag}");
            assert_eq!(r.outcomes[0].flag, Some(outcome), "{flag}");
        }
        // `txn` is `*`: a guard expecting `*` replaces it.
        let src = "2026-11-12 txn \"A\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let r = edit_headers(
            src,
            &[HeaderEdit {
                at: 0,
                flag: Some(FlagChange {
                    expect: '*',
                    to: '!',
                }),
                ..HeaderEdit::default()
            }],
        )
        .expect("edit");
        assert_eq!(r.text, src.replacen("txn", "!", 1));
    }

    #[test]
    fn test_edit_headers_date_keeps_its_separator_and_skips_no_ops() {
        let src = "2026/11/12 * \"A\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let edit = |d: &str| HeaderEdit {
            at: 0,
            date: Some(date(d)),
            ..HeaderEdit::default()
        };
        let r = edit_headers(src, &[edit("2026-12-01")]).expect("edit");
        assert_eq!(r.text, src.replacen("2026/11/12", "2026/12/01", 1));
        let same = edit_headers(src, &[edit("2026-11-12")]).expect("edit");
        assert!(!same.changed());
        assert!(!same.outcomes[0].date_changed);
    }

    #[test]
    fn test_edit_headers_refusals() {
        let src = "2026-11-12 ! \"A\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        assert_eq!(
            edit_headers(
                src,
                &[HeaderEdit {
                    at: 0,
                    flag: Some(FlagChange {
                        expect: '!',
                        to: 'X',
                    }),
                    ..HeaderEdit::default()
                }],
            ),
            Err(HeaderEditError::InvalidFlag { flag: 'X' })
        );
        let d = |s: &str| HeaderEdit {
            at: 0,
            date: Some(date(s)),
            ..HeaderEdit::default()
        };
        assert_eq!(
            edit_headers(src, &[d("2026-11-13"), d("2026-11-14")]),
            Err(HeaderEditError::Conflicting { at: 0 })
        );
        let bad = "2026-11-12 ! \"A\" #t \"B\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        assert_eq!(
            edit_headers(bad, &[d("2026-11-13")]),
            Err(HeaderEditError::MalformedHeader { at: 0 })
        );
    }

    fn remove(at: usize, links: Vec<&'static str>) -> HeaderEdit<'static> {
        HeaderEdit {
            at,
            remove_links: links,
            ..HeaderEdit::default()
        }
    }

    #[test]
    fn test_edit_headers_remove_links_keeps_every_other_byte() {
        let src = "2026-11-14 * \"Grocer\" #food ^simplefin-c/1\t^stmt-11  ^simplefin-c/2 ; note\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n";
        let r =
            edit_headers(src, &[remove(0, vec!["simplefin-c/1", "simplefin-c/2"])]).expect("edit");
        assert_eq!(
            r.text,
            "2026-11-14 * \"Grocer\" #food\t^stmt-11 ; note\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n"
        );
        assert_eq!(
            r.outcomes[0].links_removed,
            vec!["simplefin-c/1", "simplefin-c/2"]
        );
        assert_eq!(parsed_links(&r.text), vec![vec!["stmt-11"]]);
        // Twice is once.
        let again = edit_headers(
            &r.text,
            &[remove(0, vec!["simplefin-c/1", "simplefin-c/2"])],
        )
        .expect("edit");
        assert!(!again.changed());
        assert!(again.outcomes[0].links_removed.is_empty());
    }

    #[test]
    fn test_edit_headers_remove_and_add_in_one_edit() {
        // The removed link is the header's last token, right where the new
        // one goes.
        let src =
            "2026-11-14 * \"Grocer\" ^simplefin-c/1\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let r = edit_headers(
            src,
            &[HeaderEdit {
                at: 0,
                links: vec!["stmt-11"],
                remove_links: vec!["simplefin-c/1"],
                ..HeaderEdit::default()
            }],
        )
        .expect("edit");
        assert_eq!(
            r.text,
            "2026-11-14 * \"Grocer\" ^stmt-11\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
        );
        // Removing the only token after the flag.
        let src = "2026-11-14 * ^simplefin-c/1\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let r = edit_headers(src, &[remove(0, vec!["simplefin-c/1"])]).expect("edit");
        assert_eq!(
            r.text,
            "2026-11-14 *\n  Assets:Cash  -1 USD\n  Expenses:Food\n"
        );
    }

    #[test]
    fn test_edit_headers_remove_link_on_continuation_line_is_kept() {
        let src = "2026-11-14 * \"Grocer\"\n  ^simplefin-c/1 #t\n  Assets:Cash  -1 USD\n  Expenses:Food\n";
        let r = edit_headers(src, &[remove(0, vec!["simplefin-c/1"])]).expect("edit");
        assert_eq!(r.text, src);
        assert_eq!(r.outcomes[0].links_kept, vec!["simplefin-c/1"]);
        // Adding and removing the same link conflicts.
        assert_eq!(
            edit_headers(
                src,
                &[HeaderEdit {
                    at: 0,
                    links: vec!["x"],
                    remove_links: vec!["x"],
                    ..HeaderEdit::default()
                }]
            ),
            Err(HeaderEditError::Conflicting { at: 0 })
        );
    }

    fn remove_marker(src: &str) -> Result<HeaderEditResult, HeaderEditError> {
        edit_headers(
            src,
            &[HeaderEdit {
                at: 0,
                remove_meta: vec!["simplefin-pending"],
                ..HeaderEdit::default()
            }],
        )
    }

    #[test]
    fn test_edit_headers_removes_a_marker_line_and_nothing_else() {
        let src = "2026-12-07 ! \"Fuel\" ^simplefin-c/p ; note\n  transacted: 2026-12-07\n  \
                   simplefin-pending: TRUE\n  receipt: \"x\"\n  Liabilities:Card  -88.00 USD\n  \
                   Expenses:Fuel\n    simplefin-pending: TRUE\n";
        let r = remove_marker(src).unwrap();
        // Only the transaction-level line goes; the posting's own metadata
        // line of the same key is the user's and stays.
        assert_eq!(
            r.text,
            "2026-12-07 ! \"Fuel\" ^simplefin-c/p ; note\n  transacted: 2026-12-07\n  \
             receipt: \"x\"\n  Liabilities:Card  -88.00 USD\n  Expenses:Fuel\n    \
             simplefin-pending: TRUE\n"
        );
        assert_eq!(r.outcomes[0].meta_removed, ["simplefin-pending"]);
        // Twice is once.
        let again = remove_marker(&r.text).unwrap();
        assert!(!again.changed());
        assert_eq!(again.text, r.text);
    }

    #[test]
    fn test_edit_headers_marker_with_crlf_and_together_with_a_header_edit() {
        let src =
            "2026-12-07 ! \"Fuel\"\r\n  simplefin-pending: TRUE\r\n  A:B  -1 USD\r\n  C:D\r\n";
        let r = edit_headers(
            src,
            &[HeaderEdit {
                at: 0,
                date: Some(date("2026-12-09")),
                flag: Some(FlagChange {
                    expect: '!',
                    to: '*',
                }),
                links: vec!["simplefin-c/q"],
                remove_meta: vec!["simplefin-pending"],
                ..HeaderEdit::default()
            }],
        )
        .unwrap();
        assert_eq!(
            r.text,
            "2026-12-09 * \"Fuel\" ^simplefin-c/q\r\n  A:B  -1 USD\r\n  C:D\r\n"
        );
    }

    #[test]
    fn test_edit_headers_marker_refusals_and_false() {
        // FALSE: not a marker to remove; left as it is.
        let src = "2026-12-07 * \"x\"\n  simplefin-pending: FALSE\n  A:B  -1 USD\n  C:D\n";
        let r = remove_marker(src).unwrap();
        assert_eq!(r.text, src);
        assert!(r.outcomes[0].meta_removed.is_empty());
        // No marker: nothing to do.
        let src = "2026-12-07 * \"x\"\n  A:B  -1 USD\n  C:D\n";
        assert!(!remove_marker(src).unwrap().changed());
        // A trailing comment, a string value, or the key twice: refused.
        for src in [
            "2026-12-07 * \"x\"\n  simplefin-pending: TRUE ; mine\n  A:B  -1 USD\n  C:D\n",
            "2026-12-07 * \"x\"\n  simplefin-pending: \"TRUE\"\n  A:B  -1 USD\n  C:D\n",
            "2026-12-07 * \"x\"\n  simplefin-pending: TRUE\n  simplefin-pending: TRUE\n  A:B  -1 USD\n  C:D\n",
        ] {
            assert!(
                matches!(
                    remove_marker(src),
                    Err(HeaderEditError::MalformedMeta { at: 0, .. })
                ),
                "{src:?}"
            );
        }
    }
}
