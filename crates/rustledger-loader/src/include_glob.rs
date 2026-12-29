//! What an `include` glob matches: Python's `glob.glob(pattern,
//! recursive=True)`, which beancount expands an include with (#3518).
//!
//! A pattern is compared with a path name by name:
//!
//! - A part with a wildcard matches one name, and a hidden one, a name that
//!   starts with `.`, only if the part starts with `.` itself: `*.beancount`
//!   leaves out `._a.beancount`, `.*.beancount` matches it. It never matches
//!   `..`.
//! - `**` matches any number of names, none of them hidden.
//! - A part without a wildcard matches that name, hidden or not.
//!
//! Letter case counts, except on disk on Windows ([`GlobCase`], #3526).
//! Python's `fnmatch` puts both a name and the pattern through
//! `os.path.normcase`, which lower-cases them on Windows and leaves them as
//! they are elsewhere, macOS included; a part without a wildcard is looked up
//! by the filesystem (`os.path.lexists`), which on Windows ignores case too.
//! So on Windows `x/*.Beancount` matches `x/a.beancount`, and on macOS it does
//! not. Paths that exist only in memory, and those a WASM host's `glob` answers
//! with, are compared case-sensitively everywhere: no filesystem decides for
//! them, and a wasm target is no Windows target.
//!
//! The `glob` crate's `require_literal_leading_dot` is another rule: on disk
//! `.*.beancount` then finds nothing, and it panics on a name that is not
//! UTF-8. So the crate compares single names only, in [`name_matches`].
//!
//! The MCP server collects a ledger's files with Node's `fs.globSync`, which
//! matches more than this rule, and takes the extra matches back out with a
//! TypeScript port of [`name_matches`] and [`path_matches`]
//! (`includeGlobMatches` in `packages/mcp-server/src/helpers.ts`, #3527). A
//! change to the rule here is a change there; its tests carry this module's
//! table of cases.

use glob::Pattern;
use std::borrow::Cow;
use std::fs::{DirEntry, ReadDir};
use std::io;
use std::path::{Component, Path, PathBuf};

/// Whether an include glob tells upper from lower case (#3526).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobCase {
    /// `A` and `a` differ: Python's glob on POSIX, macOS included.
    Sensitive,
    /// Name and pattern are lower-cased before they are compared: Python's
    /// glob on Windows, where `os.path.normcase` lower-cases both.
    Insensitive,
}

impl GlobCase {
    /// The rule for paths on disk, as beancount's glob applies it on this
    /// platform: insensitive on Windows only.
    pub const DISK: Self = if cfg!(windows) {
        Self::Insensitive
    } else {
        Self::Sensitive
    };

    /// `text` as this rule compares it. Lower-cased one character at a time,
    /// as Windows' `LCMapStringEx(LCMAP_LOWERCASE)` behind `normcase` does,
    /// with no rule that looks at the characters around one.
    fn fold(self, text: &str) -> Cow<'_, str> {
        match self {
            Self::Sensitive => Cow::Borrowed(text),
            Self::Insensitive => Cow::Owned(text.chars().flat_map(char::to_lowercase).collect()),
        }
    }
}

/// One part of a pattern: one name, `**`, or a name with wildcards.
struct Part {
    /// The part as written, which a part without a wildcard adds to a path.
    written: Pattern,
    /// The part as [`GlobCase::fold`] made it, which names are compared with.
    folded: Pattern,
    case: GlobCase,
}

impl Part {
    fn as_str(&self) -> &str {
        self.written.as_str()
    }
}

/// The `candidates` that the include glob `pattern` matches, sorted, for a
/// backend that has a list of files rather than a tree.
///
/// The rule is that of beancount, Python's `glob.glob(pattern,
/// recursive=True)`: a wildcard matches a name that starts with `.` only where
/// that part of the pattern starts with `.` too, and `**` leaves such names
/// out. Pattern and paths are compared as text, both relative or both
/// absolute.
///
/// Candidates are files: a pattern that ends with a separator, which names
/// directories, matches none.
///
/// `case` is [`GlobCase::DISK`] for paths that are, or will be, on disk, and
/// [`GlobCase::Sensitive`] for paths that exist only in memory.
///
/// # Errors
///
/// Returns an error string if the pattern is invalid.
pub fn match_include_glob(
    pattern: &str,
    candidates: impl IntoIterator<Item = PathBuf>,
    case: GlobCase,
) -> Result<Vec<PathBuf>, String> {
    let parts = parse(pattern, case)?;
    if pattern.ends_with(std::path::is_separator) {
        return Ok(Vec::new());
    }
    let mut matched: Vec<PathBuf> = candidates
        .into_iter()
        .filter(|path| path.to_str().is_some_and(|path| path_matches(&parts, path)))
        .collect();
    matched.sort();
    Ok(matched)
}

/// `pattern` with the directory before its first wildcard cleaned up by
/// `resolve_dir`.
///
/// For a backend that compares patterns with stored paths: a `..` in the
/// pattern then names the files it names in an include without a wildcard.
/// What follows that directory stays as written.
///
/// `resolve_dir` must be the function that the stored paths went through, or
/// the two spellings differ and a file is missed:
///
/// - paths that exist only in memory: one that works on the text alone;
/// - paths that are, or will be, on disk: one that follows symlinks, since
///   `link/..` is then not the directory that holds `link`.
pub fn resolve_glob_dir(pattern: &str, resolve_dir: impl Fn(&Path) -> PathBuf) -> String {
    let Some(wildcard) = pattern.find(['*', '?', '[']) else {
        return resolve_dir(Path::new(pattern)).display().to_string();
    };
    let Some(separator) = pattern[..wildcard].rfind(std::path::is_separator) else {
        return pattern.to_string();
    };
    // With its separator, so that the root stays the root.
    let (dir, rest) = pattern.split_at(separator + 1);
    resolve_dir(Path::new(dir)).join(rest).display().to_string()
}

/// The paths on disk that the include glob `pattern` matches, sorted.
///
/// Directories are among them, as in Python: the loader reports one it cannot
/// read as a file, where beancount stops with an `IsADirectoryError`.
///
/// `read_dir` lists a directory. One that cannot be listed is skipped, as is
/// an entry that cannot be read: the loader reports a missing or unreadable
/// file when it reads it.
///
/// `case` decides how a wildcard part compares names; a part without one is
/// looked up as written, so the filesystem decides its case, as in Python.
pub fn expand_include_glob(
    pattern: &str,
    read_dir: &impl Fn(&Path) -> io::Result<ReadDir>,
    case: GlobCase,
) -> Result<Vec<PathBuf>, String> {
    // The root is no part of the pattern: `C:` and a name do not join to a
    // path under the root of `C:`.
    let mut rest = Path::new(pattern).components();
    let mut root = PathBuf::new();
    while let Some(component @ (Component::Prefix(_) | Component::RootDir)) = rest.clone().next() {
        root.push(component);
        rest.next();
    }
    // The whole pattern first, so an error's position counts from its start.
    Pattern::new(pattern).map_err(|e| e.to_string())?;
    let parts = parse(&rest.as_path().to_string_lossy(), case)?;

    let mut found = Vec::new();
    walk(&root, &parts, read_dir, &mut found);
    if pattern.ends_with(std::path::is_separator) {
        found.retain(|path| path.is_dir());
    }
    // `**/a/**` reaches `a/a/b` in two ways.
    found.sort();
    found.dedup();
    Ok(found)
}

/// Add to `found` what `parts` match below `dir`, a directory, or empty for
/// the current one.
///
/// Only a directory that can hold a match is listed: `**` does not enter a
/// hidden one. Symlinks to directories are followed, as Python follows them; a
/// loop of them ends where the system refuses to resolve the path.
fn walk(
    dir: &Path,
    parts: &[Part],
    read_dir: &impl Fn(&Path) -> io::Result<ReadDir>,
    found: &mut Vec<PathBuf>,
) {
    let Some((part, rest)) = parts.split_first() else {
        if !dir.as_os_str().is_empty() {
            found.push(dir.to_path_buf());
        }
        return;
    };
    // Not listed: the name may be in a directory that can be entered but not
    // listed, or spelled in another case than on disk, and `..` is no entry.
    if !crate::is_glob_pattern(part.as_str()) {
        let path = dir.join(part.as_str());
        if path.is_dir() || (rest.is_empty() && path.symlink_metadata().is_ok()) {
            walk(&path, rest, read_dir, found);
        }
        return;
    }
    let recursive = is_recursive(part);
    if recursive {
        walk(dir, rest, read_dir, found);
    }
    let listed = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    let Ok(entries) = read_dir(listed) else {
        return;
    };
    for entry in entries.filter_map(Result::ok) {
        let name = entry.file_name();
        if !name.to_str().is_some_and(|name| name_matches(part, name)) {
            continue;
        }
        let path = dir.join(&name);
        if is_dir(&entry) {
            walk(&path, if recursive { parts } else { rest }, read_dir, found);
        } else if rest.is_empty() {
            found.push(path);
        }
    }
}

/// Whether `entry` is a directory or a symlink to one.
fn is_dir(entry: &DirEntry) -> bool {
    entry
        .file_type()
        .is_ok_and(|t| t.is_dir() || (t.is_symlink() && entry.path().is_dir()))
}

/// The parts of `pattern`, one per name.
fn parse(pattern: &str, case: GlobCase) -> Result<Vec<Part>, String> {
    // The whole pattern first, so an error's position counts from its start.
    Pattern::new(pattern).map_err(|e| e.to_string())?;
    let new = |text: &str| Pattern::new(text).map_err(|e| e.to_string());
    names(pattern)
        .map(|name| {
            Ok(Part {
                written: new(name)?,
                folded: new(&case.fold(name))?,
                case,
            })
        })
        .collect()
}

/// The names between the separators of `path`, without `.` and empty ones,
/// which name no level. A leading empty name stays: it marks an absolute path.
fn names(path: &str) -> impl Iterator<Item = &str> {
    path.split(std::path::is_separator)
        .enumerate()
        .filter(|(i, name)| *name != "." && (*i == 0 || !name.is_empty()))
        .map(|(_, name)| name)
}

/// Whether `parts` match all of `path`.
fn path_matches(parts: &[Part], path: &str) -> bool {
    // `reached[i]`: the names so far can be matched by `parts[..i]`. Tracking
    // every way at once keeps a pattern with many `**` linear per name.
    let mut reached = vec![false; parts.len() + 1];
    reached[0] = true;
    skip_recursive(parts, &mut reached);
    for name in names(path) {
        let mut next = vec![false; parts.len() + 1];
        for (i, part) in parts.iter().enumerate() {
            if reached[i] && name_matches(part, name) {
                next[if is_recursive(part) { i } else { i + 1 }] = true;
            }
        }
        skip_recursive(parts, &mut next);
        reached = next;
    }
    reached[parts.len()]
}

/// `**` also matches no name at all.
fn skip_recursive(parts: &[Part], reached: &mut [bool]) {
    for (i, part) in parts.iter().enumerate() {
        if is_recursive(part) {
            reached[i + 1] |= reached[i];
        }
    }
}

fn is_recursive(part: &Part) -> bool {
    part.as_str() == "**"
}

/// The rule: whether one part of a pattern matches one name. For `**`, whether
/// the name can be one of those it matches.
fn name_matches(part: &Part, name: &str) -> bool {
    let part_text = part.as_str();
    let folded = part.case.fold(name);
    if !crate::is_glob_pattern(part_text) {
        return part.case.fold(part_text) == folded;
    }
    (!name.starts_with('.') || part_text.starts_with('.'))
        && name != ".."
        && part.folded.matches(&folded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    #[test]
    fn test_resolve_glob_dir_resolves_only_before_the_wildcard() {
        for (pattern, expected) in [
            ("a/../x/*.bean", "<a/../x/>/*.bean"),
            ("x/*/../b.bean", "<x/>/*/../b.bean"),
            ("/*.bean", "</>/*.bean"),
            ("*.bean", "*.bean"),
            ("x/../a.bean", "<x/../a.bean>"),
        ] {
            let resolved =
                resolve_glob_dir(pattern, |dir| PathBuf::from(format!("<{}>", dir.display())));
            assert_eq!(Path::new(&resolved), Path::new(expected), "{pattern}");
        }
    }

    /// `**` does not list a hidden directory, which can be as large as
    /// `.git`, nor does a wildcard list one it does not match.
    #[test]
    fn test_expand_include_glob_lists_no_hidden_directory() {
        let dir = tempfile::tempdir().expect("tempdir");
        for name in ["x/sub/deep", "x/.git/refs", "x/sub/.old"] {
            std::fs::create_dir_all(dir.path().join(name)).expect("mkdir");
        }
        let listed = |pattern: &str| {
            let listed = RefCell::new(Vec::new());
            let pattern = dir.path().join(pattern);
            expand_include_glob(
                &pattern.to_string_lossy(),
                &|path: &Path| {
                    listed.borrow_mut().push(path.to_path_buf());
                    std::fs::read_dir(path)
                },
                GlobCase::Sensitive,
            )
            .expect("a valid pattern");
            let mut listed = listed.into_inner();
            listed.sort();
            listed.dedup();
            listed
        };
        let under = |names: &[&str]| -> Vec<PathBuf> {
            names.iter().map(|name| dir.path().join(name)).collect()
        };
        assert_eq!(
            listed("x/**/*.beancount"),
            under(&["x", "x/sub", "x/sub/deep"])
        );
        assert_eq!(listed("x/**"), under(&["x", "x/sub", "x/sub/deep"]));
        assert_eq!(listed("x/*/*.beancount"), under(&["x", "x/sub"]));
        // The pattern names the hidden directory.
        assert_eq!(listed("x/.git/*.beancount"), under(&["x/.git"]));
        assert_eq!(listed("x/.*/*.beancount"), under(&["x", "x/.git"]));
    }
}
