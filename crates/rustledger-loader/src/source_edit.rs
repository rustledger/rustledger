//! Planning narrow header edits of a loaded ledger's transactions.
//!
//! The edits are made in the ledger's source files. `rledger settle` adds
//! statement links (#3399); a feed entry whose pending charge posts gets its
//! posting date, `!` → `*` and its new feed link (ingestion decision 18).
//!
//! The text edit itself is the parser's
//! [`rustledger_parser::header_edit::edit_headers`]: the header's date and
//! flag tokens replaced, links added, every other byte kept, all located
//! through the concrete syntax tree. This module is the part that needs the
//! loader:
//!
//! - [`plan_edits`] (and [`plan_links`], its links-only form) maps each
//!   directive to the file it came from (the main file or any `include`d
//!   one, through the [`SourceMap`]) and edits each file's text **as it was
//!   loaded**, so only the files that change are planned. It refuses a
//!   directive a plugin made or replaced, an encrypted file, and a load that
//!   no longer holds the text.
//!   An edit can also remove an importer-owned `<key>: TRUE` marker line
//!   (`rledger-pending`, decision 24).
//! - Each [`FileEdit`] keeps the BLAKE3 hash of the text it was planned
//!   from ([`FileEdit::unchanged_on_disk`]).
//!
//! Writing is not here: the CLI writes every planned file all or nothing
//! (staged, re-checked by content hash, swapped in with a backup, every
//! original restored on any failure) through the swap `rledger split` and
//! `merge` use.

use std::fs;
use std::path::PathBuf;

use rustledger_core::{Directive, NaiveDate, Spanned, is_source_file_id};
use rustledger_parser::header_edit::{
    FlagChange, HeaderEdit, HeaderEditError, HeaderEditResult, edit_headers,
};

use crate::{FileSystem as _, SourceMap};

/// The header edit of one transaction of the ledger.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EntryEdit {
    /// Index of the transaction in the ledger's directives.
    pub index: usize,
    /// The new date, if it changes.
    pub date: Option<NaiveDate>,
    /// The guarded flag change, if any.
    pub flag: Option<FlagChange>,
    /// Links to add, without their `^`.
    pub links: Vec<String>,
    /// Links to remove from the header line, without their `^`.
    pub remove_links: Vec<String>,
    /// Importer-owned marker keys whose `<key>: TRUE` metadata line to
    /// remove ([`HeaderEdit::remove_meta`]).
    pub remove_meta: Vec<String>,
}

/// The planned edit of one source file.
#[derive(Debug, Clone)]
pub struct FileEdit {
    /// The file (its identity path, symlinks resolved: the one to write).
    pub path: PathBuf,
    /// The text as loaded.
    pub original: String,
    /// The edit: the new text, the replacements, and what each did.
    pub edit: HeaderEditResult,
    /// BLAKE3 hash of [`Self::original`].
    hash: blake3::Hash,
}

impl FileEdit {
    /// The lines the edit changes, as `(1-based line number, old line, new
    /// line)`, line ends excluded. A header edit never adds a line; a marker
    /// removal removes its whole line, reported with an empty new line.
    #[must_use]
    pub fn changed_lines(&self) -> Vec<(usize, &str, &str)> {
        // Original byte offsets of the lines a marker removal deleted whole.
        let removed: Vec<usize> = self
            .edit
            .splices
            .iter()
            .filter(|s| s.inserted.is_empty() && s.removed > 0)
            .map(|s| s.offset)
            .collect();
        let mut new = self.edit.text.lines();
        let mut out = Vec::new();
        let mut offset = 0;
        for (i, old) in self.original.split_inclusive('\n').enumerate() {
            let start = offset;
            offset += old.len();
            let old = old.trim_end_matches(['\n', '\r']);
            if removed.contains(&start) {
                out.push((i + 1, old, ""));
                continue;
            }
            let n = new.next().unwrap_or_default();
            if n != old {
                out.push((i + 1, old, n));
            }
        }
        out
    }

    /// Whether the file on disk still holds exactly the text it was loaded
    /// with (by BLAKE3 hash).
    ///
    /// # Errors
    ///
    /// When the file cannot be read.
    pub fn unchanged_on_disk(&self) -> std::io::Result<bool> {
        Ok(blake3::hash(&fs::read(&self.path)?) == self.hash)
    }
}

/// Why a header edit was refused.
#[derive(Debug, thiserror::Error)]
pub enum SourceEditError {
    /// The directive is not in a source file (a plugin made it), so it has
    /// no file and line to name: `what` names it by date and description.
    #[error("{what} was not read from a source file (a plugin made it); cannot edit it")]
    NotInSource {
        /// Index of the directive.
        index: usize,
        /// The directive, as the user knows it: `the transaction of
        /// 2026-11-20 "Gym"` (or `directive <index>` when it is not a
        /// transaction of the ledger).
        what: String,
    },
    /// The directive at that position of its file is not the transaction
    /// the ledger holds there (a plugin replaced or changed it).
    #[error(
        "{path}:{line}: the transaction there is not the one the ledger holds (a plugin changed it); cannot edit it"
    )]
    NotTheTransaction {
        /// The file.
        path: PathBuf,
        /// The 1-based line.
        line: usize,
    },
    /// The file's loaded text is not its content on disk, or was not kept.
    #[error("{path}: {reason}; not editing it")]
    Unsupported {
        /// The file.
        path: PathBuf,
        /// Why.
        reason: &'static str,
    },
    /// The parser refused the edit.
    #[error("{path}: {source}")]
    Edit {
        /// The file.
        path: PathBuf,
        /// What the parser said.
        source: HeaderEditError,
    },
}

/// Plan the header edits `edits` of the ledger's transactions (indices into
/// `directives`).
///
/// Returns one [`FileEdit`] per file that changes, in file order. Edits
/// already in effect (a link present, the date already right, the flag
/// already at its target or not the guarded one) change nothing, so
/// planning the same edits on the edited files gives no edit at all.
///
/// # Errors
///
/// [`SourceEditError`] when a target is not a transaction read from a
/// source file, its file cannot be edited (an encrypted file, or a load
/// that dropped the text), or the parser refuses the edit.
pub fn plan_edits(
    directives: &[Spanned<Directive>],
    source_map: &SourceMap,
    edits: &[EntryEdit],
) -> Result<Vec<FileEdit>, SourceEditError> {
    let mut per_file: std::collections::BTreeMap<usize, Vec<&EntryEdit>> =
        std::collections::BTreeMap::new();
    for e in edits {
        let not_in_source = || SourceEditError::NotInSource {
            index: e.index,
            what: match directives.get(e.index).map(|d| &d.value) {
                Some(Directive::Transaction(t)) => {
                    format!("the transaction of {} \"{}\"", t.date, t.description())
                }
                _ => format!("directive {}", e.index),
            },
        };
        let spanned = directives.get(e.index).ok_or_else(not_in_source)?;
        if !is_source_file_id(spanned.file_id) || source_map.get(spanned.file_id.into()).is_none() {
            return Err(not_in_source());
        }
        per_file.entry(spanned.file_id.into()).or_default().push(e);
    }

    let mut out = Vec::new();
    for (file_id, file_edits) in per_file {
        let Some(file) = source_map.get(file_id) else {
            continue;
        };
        let path = file.path.clone();
        if !file.has_source() {
            return Err(SourceEditError::Unsupported {
                path,
                reason: "the load did not keep the file's text",
            });
        }
        if crate::DiskFileSystem.is_encrypted(&path) {
            return Err(SourceEditError::Unsupported {
                path,
                reason: "the file is encrypted",
            });
        }
        let source: &str = &file.source;
        // The transaction at each span must be the one the ledger holds,
        // not one a plugin put in its place.
        let parsed = rustledger_parser::parse(source);
        for e in &file_edits {
            let spanned = &directives[e.index];
            let at = spanned.span.start();
            let same = match (
                &spanned.value,
                parsed.directives.iter().find(|d| d.span.start() == at),
            ) {
                (Directive::Transaction(held), Some(d)) => match &d.value {
                    Directive::Transaction(read) => {
                        held.date == read.date
                            && held.payee == read.payee
                            && held.narration == read.narration
                    }
                    _ => false,
                },
                _ => false,
            };
            if !same {
                return Err(SourceEditError::NotTheTransaction {
                    path,
                    line: file.line_col(at).0,
                });
            }
        }
        let header_edits: Vec<HeaderEdit<'_>> = file_edits
            .iter()
            .map(|e| HeaderEdit {
                at: directives[e.index].span.start(),
                date: e.date,
                flag: e.flag,
                links: e.links.iter().map(String::as_str).collect(),
                remove_links: e.remove_links.iter().map(String::as_str).collect(),
                remove_meta: e.remove_meta.iter().map(String::as_str).collect(),
            })
            .collect();
        let edit = edit_headers(source, &header_edits).map_err(|source| SourceEditError::Edit {
            path: path.clone(),
            source,
        })?;
        if edit.changed() {
            out.push(FileEdit {
                hash: blake3::hash(source.as_bytes()),
                original: source.to_string(),
                path,
                edit,
            });
        }
    }
    Ok(out)
}

/// [`plan_edits`] adding links only: `targets` are `(directive index, link
/// without ^)`.
///
/// # Errors
///
/// As [`plan_edits`].
pub fn plan_links(
    directives: &[Spanned<Directive>],
    source_map: &SourceMap,
    targets: &[(usize, &str)],
) -> Result<Vec<FileEdit>, SourceEditError> {
    let edits: Vec<EntryEdit> = targets
        .iter()
        .map(|&(index, link)| EntryEdit {
            index,
            links: vec![link.to_string()],
            ..EntryEdit::default()
        })
        .collect();
    plan_edits(directives, source_map, &edits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LoadOptions, load};

    /// A ledger in a temporary directory: `files` as `(name, text)`, the
    /// first the main file.
    fn ledger(files: &[(&str, &str)]) -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::TempDir::new().unwrap();
        for (name, text) in files {
            fs::write(dir.path().join(name), text).unwrap();
        }
        let main = dir.path().join(files[0].0);
        (dir, main)
    }

    fn options() -> LoadOptions {
        LoadOptions {
            validate: false,
            run_plugins: false,
            ..LoadOptions::default()
        }
    }

    /// Index of the transaction dated `date`.
    fn txn(ledger: &crate::Ledger, date: &str) -> usize {
        ledger
            .directives
            .iter()
            .position(
                |d| matches!(&d.value, Directive::Transaction(t) if t.date.to_string() == date),
            )
            .unwrap()
    }

    /// Write each planned file's new text (plainly: the tests of the
    /// all-or-nothing write are the CLI swap's).
    fn write(edits: &[FileEdit]) {
        for e in edits {
            fs::write(&e.path, &e.edit.text).unwrap();
        }
    }

    const MAIN: &str = "; main\r\noption \"title\" \"T\"\r\ninclude \"sub.beancount\"\r\n2026-01-01 open Assets:Cash\r\n2026-01-01 open Expenses:Food\r\n\r\n2026-11-02 * \"Main\" ; here\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n";
    const SUB: &str = "; sub\n2026-11-03 * \"Sub\" #t ^feed-1\n  Assets:Cash  -2 USD\n  Expenses:Food\n\n2026-11-04 ! \"Other\"\n  Assets:Cash  -3 USD\n  Expenses:Food\n";

    #[test]
    fn test_plan_links_edits_only_the_included_file_that_needs_it() {
        let (dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let i = txn(&l, "2026-11-03");
        let edits = plan_links(&l.directives, &l.source_map, &[(i, "stmt-a")]).unwrap();
        assert_eq!(edits.len(), 1);
        assert_eq!(
            edits[0].path,
            fs::canonicalize(dir.path().join("sub.beancount")).unwrap()
        );
        assert_eq!(
            edits[0].changed_lines(),
            vec![(
                2,
                "2026-11-03 * \"Sub\" #t ^feed-1",
                "2026-11-03 * \"Sub\" #t ^feed-1 ^stmt-a"
            )]
        );
        assert!(edits[0].unchanged_on_disk().unwrap());
        write(&edits);
        assert_eq!(fs::read_to_string(&main).unwrap(), MAIN);
        assert!(!edits[0].unchanged_on_disk().unwrap());

        // Idempotent: planning the same link again changes nothing.
        let l = load(&main, &options()).unwrap();
        let i = txn(&l, "2026-11-03");
        assert!(
            plan_links(&l.directives, &l.source_map, &[(i, "stmt-a")])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn test_plan_edits_posts_a_pending_entry_in_an_included_file() {
        let (dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let edit = EntryEdit {
            index: txn(&l, "2026-11-04"),
            date: Some("2026-11-06".parse().unwrap()),
            flag: Some(FlagChange {
                expect: '!',
                to: '*',
            }),
            links: vec!["feed-2".into()],
            ..EntryEdit::default()
        };
        let edits = plan_edits(&l.directives, &l.source_map, std::slice::from_ref(&edit)).unwrap();
        write(&edits);
        assert_eq!(
            fs::read_to_string(dir.path().join("sub.beancount")).unwrap(),
            SUB.replace("2026-11-04 ! \"Other\"", "2026-11-06 * \"Other\" ^feed-2")
        );
        assert_eq!(fs::read_to_string(&main).unwrap(), MAIN);
        // Again, at its new date: nothing left to do.
        let l = load(&main, &options()).unwrap();
        let again = EntryEdit {
            index: txn(&l, "2026-11-06"),
            ..edit
        };
        assert!(
            plan_edits(&l.directives, &l.source_map, &[again])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn test_plan_links_crlf_main_file_and_both_files() {
        let (dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let targets = [
            (txn(&l, "2026-11-02"), "stmt-a"),
            (txn(&l, "2026-11-04"), "stmt-a"),
        ];
        let edits = plan_links(&l.directives, &l.source_map, &targets).unwrap();
        assert_eq!(edits.len(), 2);
        write(&edits);
        assert_eq!(
            fs::read_to_string(&main).unwrap(),
            MAIN.replace("\"Main\" ; here", "\"Main\" ^stmt-a ; here")
        );
        assert_eq!(
            fs::read_to_string(dir.path().join("sub.beancount")).unwrap(),
            SUB.replace("\"Other\"\n", "\"Other\" ^stmt-a\n")
        );
    }

    #[test]
    fn test_plan_links_file_with_bom() {
        let main_text = format!("\u{FEFF}{MAIN}");
        let (_dir, main) = ledger(&[("main.beancount", &main_text), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let edits = plan_links(
            &l.directives,
            &l.source_map,
            &[(txn(&l, "2026-11-02"), "s")],
        )
        .unwrap();
        write(&edits);
        assert_eq!(
            fs::read_to_string(&main).unwrap(),
            main_text.replace("\"Main\" ; here", "\"Main\" ^s ; here")
        );
    }

    #[test]
    fn test_plan_links_refuses_a_non_transaction() {
        let (_dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let open = l
            .directives
            .iter()
            .position(|d| matches!(d.value, Directive::Open(_)))
            .unwrap();
        let err = plan_links(&l.directives, &l.source_map, &[(open, "s")]).unwrap_err();
        assert!(
            matches!(err, SourceEditError::NotTheTransaction { .. }),
            "{err}"
        );
    }

    #[test]
    fn test_plan_edits_removes_the_pending_marker_line() {
        let (_dir, main) = ledger(&[(
            "main.beancount",
            "2026-01-01 open Assets:Card\n2026-01-01 open Expenses:Fuel\n\n\
             2026-11-04 ! \"Fuel\" ^feed-1\n  rledger-transacted: 2026-11-04\n  \
             rledger-pending: TRUE\n  Assets:Card  -5 USD\n  Expenses:Fuel\n",
        )]);
        let l = load(&main, &options()).unwrap();
        let edit = EntryEdit {
            index: txn(&l, "2026-11-04"),
            date: Some("2026-11-06".parse().unwrap()),
            flag: Some(FlagChange {
                expect: '!',
                to: '*',
            }),
            links: vec!["feed-2".into()],
            remove_meta: vec!["rledger-pending".into()],
            ..EntryEdit::default()
        };
        let edits = plan_edits(&l.directives, &l.source_map, &[edit]).unwrap();
        assert_eq!(
            edits[0].changed_lines(),
            vec![
                (
                    4,
                    "2026-11-04 ! \"Fuel\" ^feed-1",
                    "2026-11-06 * \"Fuel\" ^feed-1 ^feed-2"
                ),
                (6, "  rledger-pending: TRUE", ""),
            ]
        );
        write(&edits);
        assert_eq!(
            fs::read_to_string(&main).unwrap(),
            "2026-01-01 open Assets:Card\n2026-01-01 open Expenses:Fuel\n\n\
             2026-11-06 * \"Fuel\" ^feed-1 ^feed-2\n  rledger-transacted: 2026-11-04\n  \
             Assets:Card  -5 USD\n  Expenses:Fuel\n"
        );
    }

    #[test]
    fn test_plan_links_plugin_made_transaction_is_named_by_date_and_description() {
        let (_dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        // As a plugin's transaction: no source file to name.
        let mut directives = l.directives.clone();
        let i = txn(&l, "2026-11-03");
        directives[i].file_id = rustledger_core::SYNTHESIZED_FILE_ID;
        let err = plan_links(&directives, &l.source_map, &[(i, "s")]).unwrap_err();
        assert!(
            matches!(err, SourceEditError::NotInSource { index, .. } if index == i),
            "{err}"
        );
        assert_eq!(
            err.to_string(),
            "the transaction of 2026-11-03 \"Sub\" was not read from a source file (a plugin made it); cannot edit it"
        );
    }
}
