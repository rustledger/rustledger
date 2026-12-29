//! Virtual filesystem abstraction for platform-agnostic file loading.
//!
//! This module provides a trait for abstracting file system operations,
//! enabling the loader to work with both real filesystems and in-memory
//! file maps (useful for WASM environments).

use crate::LoadError;
use crate::source_map::SourceText;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

/// Abstract file system interface for file loading.
///
/// This trait allows the loader to work with different file system backends:
/// - [`DiskFileSystem`]: Reads from the actual filesystem (default)
/// - [`VirtualFileSystem`]: Reads from an in-memory file map (for WASM)
pub trait FileSystem: Send + Sync + std::fmt::Debug {
    /// Read file content at the given path.
    ///
    /// # Errors
    ///
    /// Returns [`LoadError::Io`] if the file cannot be read.
    fn read(&self, path: &Path) -> Result<SourceText, LoadError>;

    /// Check if a file exists at the given path.
    fn exists(&self, path: &Path) -> bool;

    /// Check if a *directory* exists at the given path.
    ///
    /// Separate from [`FileSystem::exists`] because the two answers genuinely
    /// differ per backend: a virtual filesystem is a flat file map with no
    /// directories in it at all, so `exists` on a directory is always false
    /// there — using it to validate `option "documents"` roots would warn on
    /// every in-memory load. See the per-impl notes.
    fn dir_exists(&self, path: &Path) -> bool;

    /// Check if a path is a GPG-encrypted file.
    ///
    /// For virtual filesystems, this always returns false since
    /// encrypted files should be decrypted before being added.
    fn is_encrypted(&self, path: &Path) -> bool;

    /// Normalize a path for this filesystem.
    ///
    /// For disk filesystems, this makes paths absolute.
    /// For virtual filesystems, this just cleans up the path.
    fn normalize(&self, path: &Path) -> PathBuf;

    /// The path as opened: absolute where this filesystem has a working
    /// directory, `.` and `..` collapsed textually, symlinks NOT resolved.
    ///
    /// Relative paths inside a file resolve against the parent of THIS path,
    /// not of [`Self::normalize`]'s: beancount builds every path with
    /// `abspath`/`normpath` and never `realpath`, so an entry file reached
    /// through a symlink reads its includes next to the link (#2635).
    /// [`Self::normalize`] stays the file's identity (cycle and duplicate
    /// detection, path security).
    ///
    /// The default is [`Self::normalize`], right for a backend without
    /// symlinks.
    fn normalize_lexical(&self, path: &Path) -> PathBuf {
        self.normalize(path)
    }

    /// Whether this filesystem supports parallel file reads.
    ///
    /// Disk filesystems return `true` — multiple files can be read
    /// concurrently from different threads. Virtual filesystems return
    /// `false` since they may use shared mutable state.
    fn supports_parallel_read(&self) -> bool {
        false
    }

    /// Expand a glob pattern and return matching paths.
    ///
    /// # Errors
    ///
    /// Returns an error string if the pattern is invalid.
    fn glob(&self, pattern: &str) -> Result<Vec<PathBuf>, String> {
        let _ = pattern;
        Err("glob is not supported by this filesystem".to_string())
    }

    /// Decrypt an encrypted file at `path`, returning its plaintext.
    ///
    /// The default implementation shells out to `gpg --batch --decrypt` — the
    /// native path, which uses the user's keyring and gpg-agent. Sandboxed
    /// filesystems (the WASI component) override this to delegate to a host
    /// capability, since a WASI guest can neither spawn `gpg` nor reach the
    /// keyring (#1667). Only called when [`is_encrypted`](Self::is_encrypted)
    /// returned `true`.
    ///
    /// # Errors
    ///
    /// Returns [`LoadError::Decryption`] if decryption fails.
    fn decrypt(&self, path: &Path) -> Result<SourceText, LoadError> {
        crate::decrypt_gpg_file(path).map(SourceText::from)
    }
}

/// Default filesystem that reads from disk.
///
/// This is the standard implementation used by the CLI and other
/// filesystem-based tools.
#[derive(Debug, Default, Clone)]
pub struct DiskFileSystem;

impl FileSystem for DiskFileSystem {
    fn dir_exists(&self, path: &Path) -> bool {
        // `is_dir`, not `exists`: a regular file named `docs` is not a
        // document root, and reporting it as one would be a false pass.
        path.is_dir()
    }

    fn read(&self, path: &Path) -> Result<SourceText, LoadError> {
        let bytes = fs::read(path).map_err(|e| LoadError::Io {
            path: path.to_path_buf(),
            error: e,
            include_site: None,
        })?;

        // Zero-copy for UTF-8 (the common case). Otherwise lossy, keeping
        // where the invalid bytes were: the loader reports each one as
        // beancount does (an invalid token, or an undecodable string), and
        // accepts them in comments only. They used to be accepted silently.
        Ok(SourceText::from_utf8_lossy(bytes))
    }

    fn exists(&self, path: &Path) -> bool {
        path.exists()
    }

    fn is_encrypted(&self, path: &Path) -> bool {
        match path.extension().and_then(|e| e.to_str()) {
            Some("gpg") => true,
            Some("asc") => {
                // Check for PGP header in the first 1024 bytes.
                // Only read what we need instead of the entire file.
                use std::io::Read;
                let Ok(file) = std::fs::File::open(path) else {
                    return false;
                };
                let mut buf = [0u8; 1024];
                let n = file.take(1024).read(&mut buf).unwrap_or(0);
                let header = String::from_utf8_lossy(&buf[..n]);
                header.contains("-----BEGIN PGP MESSAGE-----")
            }
            _ => false,
        }
    }

    fn normalize(&self, path: &Path) -> PathBuf {
        // Try canonicalize first (works on most platforms, resolves symlinks)
        if let Ok(canonical) = path.canonicalize() {
            return canonical;
        }
        // Fallback: make absolute without resolving symlinks (WASI-compatible)
        lexical_absolute(path)
    }

    fn normalize_lexical(&self, path: &Path) -> PathBuf {
        lexical_absolute(path)
    }

    fn glob(&self, pattern: &str) -> Result<Vec<PathBuf>, String> {
        let entries = glob::glob(pattern).map_err(|e| e.to_string())?;
        // Skip entries that error (e.g., permission denied) rather than
        // failing the entire glob. The loader will catch missing/unreadable
        // files later when it tries to read them.
        let mut matched: Vec<PathBuf> = entries.filter_map(Result::ok).collect();
        matched.sort();
        Ok(matched)
    }

    fn supports_parallel_read(&self) -> bool {
        true
    }
}

/// `path` made absolute against the current directory, with `.` dropped and
/// `..` popping the previous component textually — Python's
/// `path.normpath(path.join(os.getcwd(), p))`, which is how beancount spells
/// every file it opens. Symlinks are not consulted.
fn lexical_absolute(path: &Path) -> PathBuf {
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
            std::path::Component::ParentDir => {
                result.pop();
            }
            std::path::Component::Normal(s) => {
                result.push(s);
            }
            std::path::Component::CurDir => {}
            std::path::Component::RootDir => {
                result.push(component.as_os_str());
            }
            std::path::Component::Prefix(p) => {
                result = PathBuf::from(p.as_os_str());
            }
        }
    }
    result
}

/// In-memory virtual filesystem for WASM and testing.
///
/// This implementation stores files in a `HashMap`, allowing the loader
/// to resolve includes without actual filesystem access. This is essential
/// for WASM environments where filesystem access is not available.
///
/// # Example
///
/// ```
/// use rustledger_loader::VirtualFileSystem;
/// use std::path::PathBuf;
///
/// let mut vfs = VirtualFileSystem::new();
/// vfs.add_file("main.beancount", "include \"accounts.beancount\"");
/// vfs.add_file("accounts.beancount", "2024-01-01 open Assets:Bank USD");
/// ```
#[derive(Debug, Default, Clone)]
pub struct VirtualFileSystem {
    files: HashMap<PathBuf, SourceText>,
}

impl VirtualFileSystem {
    /// Create a new empty virtual filesystem.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Add a file to the virtual filesystem.
    ///
    /// The path is normalized to handle different path separators
    /// and relative paths consistently.
    pub fn add_file(&mut self, path: impl AsRef<Path>, content: impl Into<String>) {
        let normalized = normalize_vfs_path(path.as_ref());
        self.files.insert(normalized, content.into().into());
    }

    /// Add multiple files from a map.
    ///
    /// This is a convenience method for adding many files at once.
    pub fn add_files(
        &mut self,
        files: impl IntoIterator<Item = (impl AsRef<Path>, impl Into<String>)>,
    ) {
        for (path, content) in files {
            self.add_file(path, content);
        }
    }

    /// Create a virtual filesystem from a map of files.
    #[must_use]
    pub fn from_files(
        files: impl IntoIterator<Item = (impl AsRef<Path>, impl Into<String>)>,
    ) -> Self {
        let mut vfs = Self::new();
        vfs.add_files(files);
        vfs
    }

    /// Get the number of files in the virtual filesystem.
    #[must_use]
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Check if the virtual filesystem is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

impl FileSystem for VirtualFileSystem {
    fn read(&self, path: &Path) -> Result<SourceText, LoadError> {
        let normalized = normalize_vfs_path(path);

        self.files
            .get(&normalized)
            .cloned()
            .ok_or_else(|| LoadError::Io {
                path: path.to_path_buf(),
                error: std::io::Error::new(
                    std::io::ErrorKind::NotFound,
                    format!("file not found in virtual filesystem: {}", path.display()),
                ),
                include_site: None,
            })
    }

    fn exists(&self, path: &Path) -> bool {
        let normalized = normalize_vfs_path(path);
        self.files.contains_key(&normalized)
    }

    fn dir_exists(&self, _path: &Path) -> bool {
        // A virtual filesystem is a flat map of file paths to contents; it has
        // no directory entries, so it can neither confirm nor disprove that a
        // document root exists. Answer "yes" so callers do not manufacture an
        // E7006 for every in-memory load. Routing this through `exists` would
        // always be false and would do exactly that.
        true
    }

    fn is_encrypted(&self, _path: &Path) -> bool {
        // Virtual filesystem doesn't support encrypted files
        // Users should decrypt before adding to VFS
        false
    }

    fn normalize(&self, path: &Path) -> PathBuf {
        // For virtual filesystem, just clean up the path without making it absolute
        normalize_vfs_path(path)
    }

    fn glob(&self, pattern: &str) -> Result<Vec<PathBuf>, String> {
        // Normalize the pattern the same way stored keys are normalized,
        // so that backslashes or leading "./" in the pattern still match.
        let normalized = pattern.replace('\\', "/");
        let normalized = normalized.strip_prefix("./").unwrap_or(&normalized);
        let glob_pattern = glob::Pattern::new(normalized).map_err(|e| e.to_string())?;
        let mut matched: Vec<PathBuf> = self
            .files
            .keys()
            .filter(|path| glob_pattern.matches_path(path))
            .cloned()
            .collect();
        matched.sort();
        Ok(matched)
    }
}

/// Normalize a path for virtual filesystem storage and lookup.
///
/// [`normalize_path_text`] with any root dropped: the virtual filesystem is a
/// flat map with no root, so `/a.beancount` and `a.beancount` are one key
/// (and a `..` at the start of either is kept, as it always was here). The
/// `.` / `..` rule is [`collapse_dot_segments`], the one
/// [`normalize_path_text`] applies, so the two cannot drift.
fn normalize_vfs_path(path: &Path) -> PathBuf {
    let normalized = path.to_string_lossy().replace('\\', "/");
    let components = collapse_dot_segments(&normalized, false);
    if components.is_empty() {
        PathBuf::from(".")
    } else {
        PathBuf::from(components.join("/"))
    }
}

/// A path cleaned up textually, never touching a filesystem: backslashes
/// become `/`, empty and `.` segments are dropped, and `..` removes the
/// segment before it.
///
/// A `..` with no segment before it is kept when the path is relative
/// (`../x/a.beancount` names a file outside the directory it is relative to)
/// and dropped at a root (`/..` is `/`), as Python's `os.path.normpath` does.
/// A root is a leading `/` or a drive (`C:/`, once backslashes are
/// converted). An empty relative result is `.`.
///
/// This is the normalization for a backend whose paths are text its host
/// interprets: the WASM host filesystem's, and (with the root dropped) the
/// [`VirtualFileSystem`]'s. A disk path is made absolute by
/// [`DiskFileSystem`] instead.
///
/// # Example
///
/// ```
/// use rustledger_loader::normalize_path_text;
/// use std::path::{Path, PathBuf};
///
/// assert_eq!(
///     normalize_path_text(Path::new("sub/../../x/a.bean")),
///     PathBuf::from("../x/a.bean")
/// );
/// assert_eq!(
///     normalize_path_text(Path::new("/ledger/../../a.bean")),
///     PathBuf::from("/a.bean")
/// );
/// assert_eq!(
///     normalize_path_text(Path::new(".\\j\\x.bean")),
///     PathBuf::from("j/x.bean")
/// );
/// ```
#[must_use]
pub fn normalize_path_text(path: &Path) -> PathBuf {
    let normalized = path.to_string_lossy().replace('\\', "/");
    let (root, rest) = split_root(&normalized);
    let components = collapse_dot_segments(rest, root.is_some());
    match root {
        Some(root) => PathBuf::from(format!("{root}{}", components.join("/"))),
        None if components.is_empty() => PathBuf::from("."),
        None => PathBuf::from(components.join("/")),
    }
}

/// `path` (separators already `/`) split into its root, `/` or a drive such
/// as `C:/`, and the rest.
fn split_root(path: &str) -> (Option<&str>, &str) {
    if let Some(rest) = path.strip_prefix('/') {
        return (Some("/"), rest);
    }
    let bytes = path.as_bytes();
    if bytes.len() >= 3 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' && bytes[2] == b'/' {
        return (Some(&path[..3]), &path[3..]);
    }
    (None, path)
}

/// The segments of a `/`-separated `path` with empty and `.` segments
/// dropped and each `..` removing the segment before it. A `..` with nothing
/// before it to remove is dropped when the path is `rooted` (nothing is above
/// a root) and kept otherwise.
fn collapse_dot_segments(path: &str, rooted: bool) -> Vec<&str> {
    let mut components: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => match components.last() {
                Some(&last) if last != ".." => {
                    components.pop();
                }
                _ if rooted => {}
                _ => components.push(".."),
            },
            _ => components.push(part),
        }
    }
    components
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_normalize_vfs_path() {
        assert_eq!(
            normalize_vfs_path(Path::new("foo/bar")),
            PathBuf::from("foo/bar")
        );
        assert_eq!(
            normalize_vfs_path(Path::new("./foo/bar")),
            PathBuf::from("foo/bar")
        );
        assert_eq!(
            normalize_vfs_path(Path::new("foo/../bar")),
            PathBuf::from("bar")
        );
        assert_eq!(
            normalize_vfs_path(Path::new("foo/./bar")),
            PathBuf::from("foo/bar")
        );
        assert_eq!(
            normalize_vfs_path(Path::new("foo\\bar")),
            PathBuf::from("foo/bar")
        );
    }

    /// The virtual filesystem's key drops a root and keeps a `..` at the
    /// start, as it always has (`/..` is a `..`: there is no root here).
    #[test]
    fn test_normalize_vfs_path_drops_root_and_keeps_leading_dotdot() {
        for (path, expected) in [
            ("../x/a.bean", "../x/a.bean"),
            ("sub/../../x/a.bean", "../x/a.bean"),
            ("/ledger/a.bean", "ledger/a.bean"),
            ("/../a.bean", "../a.bean"),
            ("", "."),
            ("./", "."),
        ] {
            assert_eq!(
                normalize_vfs_path(Path::new(path)),
                PathBuf::from(expected),
                "{path}"
            );
        }
    }

    /// #3525: `..` above a relative root is kept, `..` above an absolute
    /// root is dropped, `.` and empty segments go, backslashes are `/`.
    #[test]
    fn test_normalize_path_text_shapes() {
        for (path, expected) in [
            // `..` above a relative root names a file outside it.
            ("../x/a.bean", "../x/a.bean"),
            ("./../x/a.bean", "../x/a.bean"),
            ("sub/../../x/a.bean", "../x/a.bean"),
            ("../../x/../a.bean", "../../a.bean"),
            ("..", ".."),
            // Nothing is above a root.
            ("/..", "/"),
            ("/../a.bean", "/a.bean"),
            ("/ledger/../../a.bean", "/a.bean"),
            ("/ledger/./j/../main.beancount", "/ledger/main.beancount"),
            ("//ledger//a.bean", "/ledger/a.bean"),
            // `./` and `.` segments.
            ("./j/x.beancount", "j/x.beancount"),
            ("j/./x.beancount", "j/x.beancount"),
            ("j/", "j"),
            (".", "."),
            ("./", "."),
            ("", "."),
            ("j/..", "."),
            // Windows separators and drives.
            ("j\\x.beancount", "j/x.beancount"),
            ("..\\x\\a.bean", "../x/a.bean"),
            ("C:\\ledger\\..\\a.bean", "C:/a.bean"),
            ("C:\\..\\a.bean", "C:/a.bean"),
            ("C:/", "C:/"),
        ] {
            assert_eq!(
                normalize_path_text(Path::new(path)),
                PathBuf::from(expected),
                "{path}"
            );
        }
    }

    /// A normalized path is a fixed point: normalizing it again changes
    /// nothing, so the loader's "already loaded" set sees one spelling.
    #[test]
    fn test_normalize_path_text_is_idempotent() {
        for path in [
            "../x/a.bean",
            "/ledger/../../a.bean",
            "C:\\..\\a.bean",
            "a/../../..",
            "",
        ] {
            let once = normalize_path_text(Path::new(path));
            assert_eq!(normalize_path_text(&once), once, "{path}");
        }
    }

    #[test]
    fn test_virtual_filesystem_basic() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("test.beancount", "2024-01-01 open Assets:Bank USD");

        assert!(vfs.exists(Path::new("test.beancount")));
        assert!(!vfs.exists(Path::new("nonexistent.beancount")));

        let content = vfs.read(Path::new("test.beancount")).unwrap();
        assert_eq!(&*content, "2024-01-01 open Assets:Bank USD");
    }

    #[test]
    fn test_virtual_filesystem_path_normalization() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("foo/bar.beancount", "content");

        // Should find with normalized path
        assert!(vfs.exists(Path::new("foo/bar.beancount")));
        assert!(vfs.exists(Path::new("./foo/bar.beancount")));

        // Content should be accessible
        let content = vfs.read(Path::new("./foo/bar.beancount")).unwrap();
        assert_eq!(&*content, "content");
    }

    #[test]
    fn test_virtual_filesystem_not_encrypted() {
        let vfs = VirtualFileSystem::new();

        // Virtual filesystem never reports files as encrypted
        assert!(!vfs.is_encrypted(Path::new("test.gpg")));
        assert!(!vfs.is_encrypted(Path::new("test.asc")));
    }

    #[test]
    fn test_virtual_filesystem_from_files() {
        let vfs = VirtualFileSystem::from_files([
            ("a.beancount", "content a"),
            ("b.beancount", "content b"),
        ]);

        assert_eq!(vfs.len(), 2);
        assert!(vfs.exists(Path::new("a.beancount")));
        assert!(vfs.exists(Path::new("b.beancount")));
    }
}
