//! The rule for where a relative `document` path points (#3482, #3519).
//!
//! The one place it is written down. `rustledger_loader::resolve_document_path`
//! applies it through a loader `FileSystem` (disk or an in-memory file map);
//! a crate below the loader that resolves on disk (the `document_discovery`
//! plugin, which the loader depends on and so cannot call it) applies it with
//! [`lexical_absolute`], the spelling the loader's `DiskFileSystem` gives the
//! same path. Neither re-derives the join, so the two cannot drift.

use std::path::{Component, Path, PathBuf};

/// The path a `document` written as `written` in a file whose directory is
/// `dir` points at, as beancount stores it, with `normalize_lexical` spelling
/// the joined path; [`resolve_document_path_with`] as a path, for a caller
/// that opens the file and so needs no UTF-8 spelling of it.
///
/// Beancount joins only a relative path
/// (`abspath(join(dirname(filename), path))`): an absolute `written` is kept as
/// written, `.` and `..` included, and gives `None`. A relative one is joined
/// onto `dir` (the directory the file was OPENED from, symlinks kept) and
/// spelled by `normalize_lexical`: [`lexical_absolute`] on disk, an in-memory
/// filesystem's textual clean-up otherwise.
#[must_use]
pub fn join_document_path(
    dir: &Path,
    written: &str,
    normalize_lexical: impl FnOnce(&Path) -> PathBuf,
) -> Option<PathBuf> {
    let written_path = Path::new(written);
    if written_path.is_absolute() {
        return None;
    }
    Some(normalize_lexical(&dir.join(written_path)))
}

/// [`join_document_path`] spelled as the `String` a `Document::path` holds.
///
/// Also `None` when the resolved spelling is not valid UTF-8 (a directory
/// whose name is not): a lossy conversion would name a file that does not
/// exist, so the caller keeps the path as written.
#[must_use]
pub fn resolve_document_path_with(
    dir: &Path,
    written: &str,
    normalize_lexical: impl FnOnce(&Path) -> PathBuf,
) -> Option<String> {
    join_document_path(dir, written, normalize_lexical)?
        .into_os_string()
        .into_string()
        .ok()
}

/// `path` made absolute against the current directory, with `.` dropped and
/// `..` popping the previous component textually: Python's
/// `path.normpath(path.join(os.getcwd(), p))`, which is how beancount spells
/// every file it opens. Symlinks are not consulted.
///
/// The disk spelling of `rustledger_loader::DiskFileSystem::normalize_lexical`.
#[must_use]
pub fn lexical_absolute(path: &Path) -> PathBuf {
    let mut result = if path.is_absolute() {
        PathBuf::new()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd
    } else {
        // Last resort: no working directory to anchor a relative path.
        PathBuf::new()
    };
    for component in path.components() {
        match component {
            Component::ParentDir => {
                result.pop();
            }
            Component::Normal(s) => {
                result.push(s);
            }
            Component::CurDir => {}
            Component::RootDir => {
                result.push(component.as_os_str());
            }
            Component::Prefix(p) => {
                result = PathBuf::from(p.as_os_str());
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn test_resolve_document_path_with_joins_relative_and_keeps_absolute() {
        let dir = Path::new("/l/ledger/2026");
        assert_eq!(
            resolve_document_path_with(dir, "../../Docs/r.pdf", lexical_absolute).as_deref(),
            Some("/l/Docs/r.pdf")
        );
        assert_eq!(
            resolve_document_path_with(dir, "/d/./x/../r.pdf", lexical_absolute),
            None
        );
    }

    #[cfg(unix)]
    #[test]
    fn test_lexical_absolute_collapses_dots_without_symlinks() {
        assert_eq!(
            lexical_absolute(Path::new("/a/./b/../c")),
            PathBuf::from("/a/c")
        );
    }
}
