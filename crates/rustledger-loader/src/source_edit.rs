//! Adding links to a loaded ledger's transactions, in its source files
//! (#3399: `rledger settle` links the entries a statement settles).
//!
//! The text edit itself is the parser's
//! [`rustledger_parser::link_edit::add_links`]: ` ^link` on each
//! transaction's header line, located through the concrete syntax tree,
//! every other byte kept. This module is the part that needs the loader:
//!
//! - [`plan_links`] maps each directive to the file it came from (the main
//!   file or any `include`d one, through the [`SourceMap`]) and edits each
//!   file's text **as it was loaded**, so only the files that need a link
//!   change. A file whose loaded text is not its bytes (an encrypted file)
//!   or that the load no longer holds is refused.
//! - [`write_planned`] writes the edited files, refusing every write if any
//!   of them changed on disk since it was loaded (a content hash of the
//!   loaded text against the file's current bytes, checked before anything
//!   is written and again immediately before each file is replaced). Each
//!   file is written to a temporary file in its own directory, given the
//!   original's permissions, flushed, and renamed over the original, so a
//!   reader sees either the old file or the new one.

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};

use rustledger_core::{Directive, Spanned, is_source_file_id};
use rustledger_parser::link_edit::{LinkEdit, LinkEditError, LinkRequest, add_links};

use crate::{FileSystem as _, SourceMap};

/// The planned edit of one source file.
#[derive(Debug, Clone)]
pub struct FileLinkEdit {
    /// The file (its identity path, symlinks resolved: the one written).
    pub path: PathBuf,
    /// The text as loaded.
    pub original: String,
    /// The edit: the new text and what was inserted where.
    pub edit: LinkEdit,
    /// BLAKE3 hash of [`Self::original`]: what the file must still hold
    /// when it is written.
    hash: blake3::Hash,
}

impl FileLinkEdit {
    /// The lines the edit changes, as `(1-based line number, old line, new
    /// line)`, line ends excluded.
    #[must_use]
    pub fn changed_lines(&self) -> Vec<(usize, &str, &str)> {
        let old: Vec<&str> = self.original.lines().collect();
        let new: Vec<&str> = self.edit.text.lines().collect();
        old.iter()
            .zip(&new)
            .enumerate()
            .filter(|(_, (o, n))| o != n)
            .map(|(i, (o, n))| (i + 1, *o, *n))
            .collect()
    }

    /// Whether the file on disk still holds exactly the text it was loaded
    /// with.
    ///
    /// # Errors
    ///
    /// When the file cannot be read.
    pub fn unchanged_on_disk(&self) -> std::io::Result<bool> {
        Ok(blake3::hash(&fs::read(&self.path)?) == self.hash)
    }
}

/// Why a link edit was refused.
#[derive(Debug, thiserror::Error)]
pub enum SourceEditError {
    /// The directive is not in a source file (a plugin made it).
    #[error(
        "directive {index} was not read from a source file (a plugin made it); cannot add ^{link} to it"
    )]
    NotInSource {
        /// Index of the directive.
        index: usize,
        /// The link that was to be added.
        link: String,
    },
    /// The directive at that position of its file is not the transaction
    /// the ledger holds there (a plugin replaced or changed it).
    #[error(
        "{path}:{line}: the transaction there is not the one the ledger holds (a plugin changed it); cannot add ^{link} to it"
    )]
    NotTheTransaction {
        /// The file.
        path: PathBuf,
        /// The 1-based line.
        line: usize,
        /// The link that was to be added.
        link: String,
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
        source: LinkEditError,
    },
    /// The file changed on disk since it was loaded.
    #[error("{path} changed on disk since it was loaded; nothing was written (run again)")]
    Changed {
        /// The file.
        path: PathBuf,
    },
    /// Reading or writing failed.
    #[error("{path}: {source}")]
    Io {
        /// The file.
        path: PathBuf,
        /// The I/O error.
        source: std::io::Error,
    },
}

/// Plan adding `targets` (`(directive index, link without ^)`, indices into
/// `directives`) to the ledger's source files.
///
/// Returns one [`FileLinkEdit`] per file that changes, in file order; a
/// target whose transaction already carries the link changes nothing (see
/// [`LinkEdit::already_present`]), so planning the same targets on the
/// edited files gives no edit at all.
///
/// # Errors
///
/// [`SourceEditError`] when a target is not a transaction read from a
/// source file, its file cannot be edited (an encrypted file, or a load
/// that dropped the text), or the parser refuses the edit.
pub fn plan_links(
    directives: &[Spanned<Directive>],
    source_map: &SourceMap,
    targets: &[(usize, &str)],
) -> Result<Vec<FileLinkEdit>, SourceEditError> {
    let mut per_file: std::collections::BTreeMap<usize, Vec<(usize, &str)>> =
        std::collections::BTreeMap::new();
    for &(index, link) in targets {
        let not_in_source = || SourceEditError::NotInSource {
            index,
            link: link.to_string(),
        };
        let spanned = directives.get(index).ok_or_else(not_in_source)?;
        if !is_source_file_id(spanned.file_id) || source_map.get(spanned.file_id.into()).is_none() {
            return Err(not_in_source());
        }
        per_file
            .entry(spanned.file_id.into())
            .or_default()
            .push((index, link));
    }

    let mut out = Vec::new();
    for (file_id, file_targets) in per_file {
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
        for &(index, link) in &file_targets {
            let spanned = &directives[index];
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
                    link: link.to_string(),
                });
            }
        }
        let requests: Vec<LinkRequest<'_>> = file_targets
            .iter()
            .map(|&(index, link)| LinkRequest {
                at: directives[index].span.start(),
                link,
            })
            .collect();
        let edit = add_links(source, &requests).map_err(|source| SourceEditError::Edit {
            path: path.clone(),
            source,
        })?;
        if edit.changed() {
            out.push(FileLinkEdit {
                hash: blake3::hash(source.as_bytes()),
                original: source.to_string(),
                path,
                edit,
            });
        }
    }
    Ok(out)
}

/// Write the planned edits, all or none.
///
/// Every file is first checked against the text it was loaded with; if any
/// changed, nothing is written. Each file is then written atomically
/// (temporary file in the same directory, the original's permissions,
/// flushed, renamed over it), checked once more immediately before its
/// rename.
///
/// # Errors
///
/// [`SourceEditError::Changed`] when a file changed on disk since it was
/// loaded (files already renamed into place before a late change is seen
/// stay written; the error names the file that was not), and
/// [`SourceEditError::Io`] when reading or writing fails.
pub fn write_planned(edits: &[FileLinkEdit]) -> Result<(), SourceEditError> {
    let io = |path: &Path| {
        let path = path.to_path_buf();
        move |source| SourceEditError::Io { path, source }
    };
    for e in edits {
        if !e.unchanged_on_disk().map_err(io(&e.path))? {
            return Err(SourceEditError::Changed {
                path: e.path.clone(),
            });
        }
    }
    for e in edits {
        write_atomically(e).map_err(|err| match err {
            WriteError::Changed => SourceEditError::Changed {
                path: e.path.clone(),
            },
            WriteError::Io(source) => SourceEditError::Io {
                path: e.path.clone(),
                source,
            },
        })?;
    }
    Ok(())
}

enum WriteError {
    Changed,
    Io(std::io::Error),
}

impl From<std::io::Error> for WriteError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

/// Write `e`'s new text over its file: temporary file beside it, the
/// original's permissions, flushed, then renamed into place.
fn write_atomically(e: &FileLinkEdit) -> Result<(), WriteError> {
    let dir = e.path.parent().unwrap_or_else(|| Path::new("."));
    let name = e
        .path
        .file_name()
        .map_or_else(|| "ledger".into(), |n| n.to_string_lossy().into_owned());
    let permissions = fs::metadata(&e.path)?.permissions();
    let tmp = dir.join(format!(".{name}.rledger-{}.tmp", std::process::id()));
    let result = (|| {
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)?;
        file.write_all(e.edit.text.as_bytes())?;
        file.sync_all()?;
        drop(file);
        fs::set_permissions(&tmp, permissions)?;
        if !e.unchanged_on_disk()? {
            return Err(WriteError::Changed);
        }
        fs::rename(&tmp, &e.path)?;
        Ok(())
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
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

    const MAIN: &str = "; main\r\noption \"title\" \"T\"\r\ninclude \"sub.beancount\"\r\n2026-01-01 open Assets:Cash\r\n2026-01-01 open Expenses:Food\r\n\r\n2026-11-02 * \"Main\" ; here\r\n  Assets:Cash  -1 USD\r\n  Expenses:Food\r\n";
    const SUB: &str = "; sub\n2026-11-03 * \"Sub\" #t ^feed-1\n  Assets:Cash  -2 USD\n  Expenses:Food\n\n2026-11-04 * \"Other\"\n  Assets:Cash  -3 USD\n  Expenses:Food\n";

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
        let main_mtime = fs::metadata(&main).unwrap().modified().unwrap();
        write_planned(&edits).unwrap();
        assert_eq!(fs::read_to_string(&main).unwrap(), MAIN);
        assert_eq!(fs::metadata(&main).unwrap().modified().unwrap(), main_mtime);
        assert_eq!(
            fs::read_to_string(dir.path().join("sub.beancount")).unwrap(),
            SUB.replace("^feed-1\n", "^feed-1 ^stmt-a\n")
        );
        // No temporary file is left behind.
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);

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
    fn test_plan_links_crlf_main_file_and_both_files() {
        let (dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let targets = [
            (txn(&l, "2026-11-02"), "stmt-a"),
            (txn(&l, "2026-11-04"), "stmt-a"),
        ];
        let edits = plan_links(&l.directives, &l.source_map, &targets).unwrap();
        assert_eq!(edits.len(), 2);
        write_planned(&edits).unwrap();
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
        write_planned(&edits).unwrap();
        assert_eq!(
            fs::read_to_string(&main).unwrap(),
            main_text.replace("\"Main\" ; here", "\"Main\" ^s ; here")
        );
    }

    #[test]
    fn test_write_planned_refuses_a_file_changed_since_load() {
        let (dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let l = load(&main, &options()).unwrap();
        let targets = [
            (txn(&l, "2026-11-02"), "stmt-a"),
            (txn(&l, "2026-11-03"), "stmt-a"),
        ];
        let edits = plan_links(&l.directives, &l.source_map, &targets).unwrap();
        let sub = dir.path().join("sub.beancount");
        let changed = format!("{SUB}; edited meanwhile\n");
        fs::write(&sub, &changed).unwrap();
        let err = write_planned(&edits).unwrap_err();
        assert!(matches!(err, SourceEditError::Changed { .. }), "{err}");
        assert!(err.to_string().contains("changed on disk"), "{err}");
        // Nothing was written, not even the unchanged main file.
        assert_eq!(fs::read_to_string(&main).unwrap(), MAIN);
        assert_eq!(fs::read_to_string(&sub).unwrap(), changed);
    }

    #[cfg(unix)]
    #[test]
    fn test_write_planned_keeps_permissions() {
        use std::os::unix::fs::PermissionsExt as _;
        let (dir, main) = ledger(&[("main.beancount", MAIN), ("sub.beancount", SUB)]);
        let sub = dir.path().join("sub.beancount");
        fs::set_permissions(&sub, fs::Permissions::from_mode(0o640)).unwrap();
        let l = load(&main, &options()).unwrap();
        let edits = plan_links(
            &l.directives,
            &l.source_map,
            &[(txn(&l, "2026-11-04"), "s")],
        )
        .unwrap();
        write_planned(&edits).unwrap();
        assert_eq!(
            fs::metadata(&sub).unwrap().permissions().mode() & 0o777,
            0o640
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
}
