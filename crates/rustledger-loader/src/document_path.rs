//! Where a `document` directive's path points: the one resolver (#3482).
//!
//! Beancount's grammar stores a `document` entry's `filename` resolved,
//! `path.abspath(path.join(path.dirname(filename), document_filename))`, so
//! every consumer of the entry (a plugin, `bean-query`'s `#documents`,
//! `bean-report print`, Fava) sees the same absolute path whatever the working directory.
//! The loader does the same, once, as it reads each file
//! ([`resolve_document_path`] in `Loader::load_recursive`), so every surface
//! built on the loader (`check`, BQL, `print`, plugins, the load cache, the
//! WASM and FFI component loads, the LSP's view of unopened files) sees the
//! resolved path. A surface that parses a buffer itself and knows its file
//! (the LSP's open buffers) calls [`resolve_document_paths`] on it so its
//! entries agree with the loaded ones.

use std::path::Path;

use rustledger_core::Directive;
use rustledger_parser::Spanned;

use crate::FileSystem;

/// The path a `document` directive written as `written` in a file whose
/// directory is `dir` points at, as beancount stores it.
///
/// `dir` is [`crate::SourceFile::dir`], the directory the file was OPENED
/// from, symlinks kept (#2635, #2681), the base the validator has resolved
/// against since #2676. The join is lexical, through the filesystem's own
/// [`FileSystem::normalize_lexical`], the spelling the loader gives every file
/// it opens: on disk that is beancount's `abspath` (absolute, `.` and `..`
/// collapsed textually, symlinks NOT resolved); on an in-memory filesystem
/// (WASM's file map or `HostFs`) it is the textual clean-up those apply, with
/// no disk to consult.
///
/// An absolute `written` path is kept exactly as written, `.` and `..`
/// included: beancount joins only a relative one (`if not
/// path.isabs(document_filename)`), and checked with beancount 3.2.3,
/// `"/l/Docs/./x/../r.pdf"` is stored, and reported missing, as written.
///
/// `None` when the path is kept as written: an absolute one, or one whose
/// resolved spelling is not valid UTF-8 (a directory whose name is not):
/// `Document::path` is a `String`, and a lossy conversion would name a file
/// that does not exist. The validator still resolves such a relative path
/// next to its file.
#[must_use]
pub fn resolve_document_path(fs: &dyn FileSystem, dir: &Path, written: &str) -> Option<String> {
    // The rule itself lives in core, shared with the `document_discovery`
    // plugin, which sits below the loader and resolves on disk (#3519).
    rustledger_core::document_path::resolve_document_path_with(dir, written, |p| {
        fs.normalize_lexical(p)
    })
}

/// Resolve the path of every `document` in `directives`, each next to its file.
///
/// Each goes through [`resolve_document_path`] with the directory `dir_of`
/// gives for its `file_id` ([`crate::SourceFile::dir`] for a loaded file). A
/// directive whose file has no directory is left as it is.
///
/// For a caller holding directives the loader did not read: the LSP's open
/// buffers, parsed from their unsaved text, which stand in for their files'
/// loaded directives and must agree with them. On disk, where a resolved
/// path is absolute, resolving a path the loader already resolved changes
/// nothing; on an in-memory filesystem it is relative, and must not be
/// resolved twice.
pub fn resolve_document_paths<'a>(
    directives: &mut [Spanned<Directive>],
    fs: &dyn FileSystem,
    dir_of: impl Fn(u16) -> Option<&'a Path>,
) {
    for directive in directives {
        if let Directive::Document(doc) = &mut directive.value
            && let Some(dir) = dir_of(directive.file_id)
            && let Some(resolved) = resolve_document_path(fs, dir, &doc.path)
        {
            doc.path = resolved;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DiskFileSystem, VirtualFileSystem};

    #[cfg(unix)]
    #[test]
    fn test_resolve_document_path_joins_onto_the_dir_and_collapses_dots() {
        let fs = DiskFileSystem;
        let dir = Path::new("/l/ledger/2026");
        assert_eq!(
            resolve_document_path(&fs, dir, "../../Docs/receipt.pdf").as_deref(),
            Some("/l/Docs/receipt.pdf")
        );
        assert_eq!(
            resolve_document_path(&fs, dir, "./a/./b.pdf").as_deref(),
            Some("/l/ledger/2026/a/b.pdf")
        );
    }

    /// Beancount joins only a relative path; an absolute one is stored as
    /// written, `.` and `..` included (checked with beancount 3.2.3).
    #[cfg(unix)]
    #[test]
    fn test_resolve_document_path_keeps_an_absolute_path_as_written() {
        for fs in [
            &DiskFileSystem as &dyn FileSystem,
            &VirtualFileSystem::new() as &dyn FileSystem,
        ] {
            assert_eq!(
                resolve_document_path(fs, Path::new("/l"), "/docs/./x/../r.pdf"),
                None
            );
        }
    }

    #[test]
    fn test_resolve_document_path_on_a_virtual_filesystem_is_textual() {
        let fs = VirtualFileSystem::new();
        assert_eq!(
            resolve_document_path(&fs, Path::new("ledger/2026"), "../../Docs/r.pdf").as_deref(),
            Some("Docs/r.pdf")
        );
        // A file at the map's root has an empty directory.
        assert_eq!(
            resolve_document_path(&fs, Path::new(""), "./r.pdf").as_deref(),
            Some("r.pdf")
        );
    }

    #[test]
    fn test_resolve_document_paths_resolves_each_next_to_its_file() {
        use rustledger_core::Document;
        let date = rustledger_core::naive_date(2024, 1, 1).expect("date");
        let doc = |file_id: u16, path: &str| {
            let mut d = Spanned::new(
                Directive::Document(Document::new(date, "Assets:Cash", path)),
                rustledger_parser::Span::new(0, 0),
            );
            d.file_id = file_id;
            d
        };
        let mut directives = vec![doc(0, "a.pdf"), doc(1, "../b.pdf"), doc(2, "c.pdf")];
        let fs = VirtualFileSystem::new();
        resolve_document_paths(&mut directives, &fs, |fid| match fid {
            0 => Some(Path::new("l")),
            1 => Some(Path::new("l/sub")),
            _ => None,
        });
        let paths: Vec<&str> = directives
            .iter()
            .map(|d| match &d.value {
                Directive::Document(doc) => doc.path.as_str(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(paths, ["l/a.pdf", "l/b.pdf", "c.pdf"]);
    }

    #[cfg(windows)]
    #[test]
    fn test_resolve_document_path_on_windows() {
        let fs = DiskFileSystem;
        let dir = Path::new(r"C:\l\ledger\2026");
        assert_eq!(
            resolve_document_path(&fs, dir, "../../Docs/receipt.pdf").as_deref(),
            Some(r"C:\l\Docs\receipt.pdf")
        );
        // Rooted without a drive: on the file's drive, as `ntpath.join` puts it.
        assert_eq!(
            resolve_document_path(&fs, dir, r"\Docs\r.pdf").as_deref(),
            Some(r"C:\Docs\r.pdf")
        );
        assert_eq!(resolve_document_path(&fs, dir, r"D:\x\..\r.pdf"), None);
    }
}
