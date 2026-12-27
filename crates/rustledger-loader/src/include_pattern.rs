//! What an `include` glob matches: Python's `glob.glob(pattern,
//! recursive=True)`, which is how beancount expands an include (#3518).
//!
//! The rule that sets it apart from a plain shell-style match is about hidden
//! names (those starting with `.`). Python's `glob` (`_glob1`, `_rlistdir`,
//! `_ishidden`, with `include_hidden` left `False`, as beancount leaves it):
//!
//! - a pattern component with a wildcard (`*`, `?`, `[`) matches a hidden name
//!   only when that component itself starts with `.`: `*.beancount` skips
//!   `.hidden.beancount`, `.*.beancount` matches it, `[.]h*` does not;
//! - `**` (a whole component) matches zero or more directories, never a hidden
//!   one, and as the last component never yields a hidden name;
//! - a component without a wildcard is literal and names what it names, hidden
//!   or not (`.hidden/*.beancount`).
//!
//! The `glob` crate's `require_literal_leading_dot` is a different rule: it
//! wants the dot written literally, so `.*.beancount` is fine but the crate
//! then also refuses hidden directories that a literal component names. So the
//! components are matched here, each wildcard component by [`glob::Pattern`]
//! (case-sensitive, as before), and [`segment_matches`] is the one place the
//! hidden-name rule lives. Disk expansion ([`IncludePattern::expand_on_disk`],
//! behind [`crate::DiskFileSystem`]'s `glob`, which the load cache also uses
//! to re-check its globs) and matching a list of paths
//! ([`IncludePattern::matches_path`], behind [`crate::VirtualFileSystem`],
//! the WASM host filesystem and `rledger`'s restructure overlay) both go
//! through it.

use std::ffi::{OsStr, OsString};
use std::path::{Component, Path, PathBuf};

/// One component of an include pattern.
#[derive(Debug, Clone)]
enum Segment {
    /// No wildcard: names exactly this entry (a root, `..`, a hidden name).
    Literal(OsString),
    /// A wildcard component. `dot` is whether it starts with `.`, which is
    /// what lets it match a hidden name.
    Wild { pattern: glob::Pattern, dot: bool },
    /// `**`: zero or more non-hidden directories.
    Recursive,
}

/// Whether `name` is hidden in Python glob's sense: it starts with `.`
/// (`_ishidden`). `.` and `..` never come out of a directory listing.
fn is_hidden(name: &OsStr) -> bool {
    name.as_encoded_bytes().first() == Some(&b'.')
}

/// THE rule (#3518): whether a non-recursive pattern component matches the
/// directory entry `name`. A wildcard component skips hidden names unless it
/// starts with `.` itself, as Python's `_glob1` does.
fn segment_matches(segment: &Segment, name: &OsStr) -> bool {
    match segment {
        Segment::Literal(literal) => literal.as_os_str() == name,
        Segment::Wild { pattern, dot } => {
            (*dot || !is_hidden(name)) && name.to_str().is_some_and(|s| pattern.matches(s))
        }
        // `**` matches a run of names; see `recursive_may_cross`.
        Segment::Recursive => false,
    }
}

/// Whether `**` may match (or descend through) the entry `name`: any name but
/// a hidden one, as Python's `_rlistdir` filters.
fn recursive_may_cross(name: &OsStr) -> bool {
    !is_hidden(name)
}

/// An include glob, split into components and ready to expand or match.
///
/// It matches what Python's `glob.glob(pattern, recursive=True)` matches, as
/// beancount expands an include (#3518). A wildcard component (`*`, `?`,
/// `[...]`) matches a name starting with `.` only when the component starts
/// with `.` itself; `**` matches zero or more directories, none of them
/// hidden, and as the last component no hidden name; a component without a
/// wildcard names exactly that entry, hidden or not.
///
/// ```
/// use rustledger_loader::IncludePattern;
/// use std::path::Path;
///
/// let star = IncludePattern::new("x/*.beancount").unwrap();
/// assert!(star.matches_path(Path::new("x/a.beancount")));
/// assert!(!star.matches_path(Path::new("x/.hidden.beancount")));
/// let dot = IncludePattern::new("x/.*.beancount").unwrap();
/// assert!(dot.matches_path(Path::new("x/.hidden.beancount")));
/// ```
#[derive(Debug, Clone)]
pub struct IncludePattern {
    segments: Vec<Segment>,
}

impl IncludePattern {
    /// Parse an include pattern.
    ///
    /// # Errors
    ///
    /// Returns the [`glob::Pattern`] error of a wildcard component that is
    /// not a valid pattern (an unclosed `[`, or `**` inside a component).
    pub fn new(pattern: &str) -> Result<Self, String> {
        let mut segments = Vec::new();
        for component in Path::new(pattern).components() {
            let segment = match component {
                // `a/./b` is `a/b`; Python's glob keeps the `.` but a `.`
                // directory entry is the directory itself.
                Component::CurDir => continue,
                Component::Normal(name) => match name.to_str() {
                    Some("**") => Segment::Recursive,
                    Some(text) if crate::is_glob_pattern(text) => Segment::Wild {
                        pattern: glob::Pattern::new(text).map_err(|e| e.to_string())?,
                        dot: text.starts_with('.'),
                    },
                    _ => Segment::Literal(name.to_os_string()),
                },
                other => Segment::Literal(other.as_os_str().to_os_string()),
            };
            segments.push(segment);
        }
        Ok(Self { segments })
    }

    /// Whether `path` is one this pattern matches, judged on its components
    /// alone (the caller vouches that it exists).
    ///
    /// For a filesystem that is a list of paths rather than a tree to walk.
    /// The path must be spelled the way the pattern is (both relative, or
    /// both from the same root); `.` components are ignored on both sides.
    #[must_use]
    pub fn matches_path(&self, path: &Path) -> bool {
        let names: Vec<&OsStr> = path
            .components()
            .filter(|c| !matches!(c, Component::CurDir))
            .map(Component::as_os_str)
            .collect();
        match_from(&self.segments, &names)
    }

    /// The paths on disk this pattern matches, sorted.
    ///
    /// Entries that cannot be listed (a missing or unreadable directory) are
    /// skipped, as Python's glob skips them; the loader reports a matched file
    /// it then cannot read.
    #[must_use]
    pub fn expand_on_disk(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        walk(PathBuf::new(), &self.segments, &mut out);
        out.sort();
        out
    }
}

/// [`IncludePattern::matches_path`] over the remaining segments and names.
fn match_from(segments: &[Segment], names: &[&OsStr]) -> bool {
    let Some((segment, rest)) = segments.split_first() else {
        return names.is_empty();
    };
    if matches!(segment, Segment::Recursive) {
        // Zero or more leading names, none of them hidden.
        for taken in 0..=names.len() {
            if match_from(rest, &names[taken..]) {
                return true;
            }
            if taken < names.len() && !recursive_may_cross(names[taken]) {
                return false;
            }
        }
        return false;
    }
    match names.split_first() {
        Some((name, names)) => segment_matches(segment, name) && match_from(rest, names),
        None => false,
    }
}

/// `dir` as a directory to list: the current directory when it is empty, as
/// a relative pattern starts there.
fn listable(dir: &Path) -> &Path {
    if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    }
}

/// The names in `dir`, each with whether it is a directory (following
/// symlinks, as Python's `entry.is_dir()` does). Unlistable means empty.
fn list_dir(dir: &Path) -> Vec<(OsString, bool)> {
    let Ok(entries) = std::fs::read_dir(listable(dir)) else {
        return Vec::new();
    };
    entries
        .filter_map(Result::ok)
        .map(|entry| {
            let is_dir = dir.join(entry.file_name()).is_dir();
            (entry.file_name(), is_dir)
        })
        .collect()
}

/// [`IncludePattern::expand_on_disk`] from `base` over the remaining segments.
fn walk(base: PathBuf, segments: &[Segment], out: &mut Vec<PathBuf>) {
    let Some((segment, rest)) = segments.split_first() else {
        // What remains was named literally or matched: Python's `_lexists`
        // (a dangling symlink counts).
        if base.as_os_str().is_empty() || std::fs::symlink_metadata(&base).is_ok() {
            out.push(base);
        }
        return;
    };
    match segment {
        Segment::Literal(name) => walk(base.join(name), rest, out),
        Segment::Wild { .. } => {
            // Before another component only a directory can match (Python's
            // `dironly`).
            for (name, is_dir) in list_dir(&base) {
                if (rest.is_empty() || is_dir) && segment_matches(segment, &name) {
                    walk(base.join(&name), rest, out);
                }
            }
        }
        Segment::Recursive => {
            // `**` matches `base` itself (zero directories) when it is one,
            // then every non-hidden entry below it: directories only before
            // another component, everything as the last.
            if !listable(&base).is_dir() {
                return;
            }
            let mut matched = vec![base.clone()];
            descend(&base, !rest.is_empty(), &mut matched);
            for dir in matched {
                if rest.is_empty() {
                    out.push(dir);
                } else {
                    walk(dir, rest, out);
                }
            }
        }
    }
}

/// Every entry below `dir` that `**` crosses: Python's `_rlistdir`.
fn descend(dir: &Path, dirs_only: bool, out: &mut Vec<PathBuf>) {
    for (name, is_dir) in list_dir(dir) {
        if !recursive_may_cross(&name) || (dirs_only && !is_dir) {
            continue;
        }
        let path = dir.join(&name);
        out.push(path.clone());
        if is_dir {
            descend(&path, dirs_only, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wild(text: &str) -> Segment {
        match IncludePattern::new(text).expect("valid").segments.remove(0) {
            segment @ Segment::Wild { .. } => segment,
            other => panic!("{text} is not a wildcard component: {other:?}"),
        }
    }

    fn matches(pattern: &str, path: &str) -> bool {
        IncludePattern::new(pattern)
            .expect("valid pattern")
            .matches_path(Path::new(path))
    }

    #[test]
    fn test_segment_matches_wildcard_skips_hidden_name() {
        let star = wild("*.beancount");
        assert!(segment_matches(&star, OsStr::new("a.beancount")));
        assert!(!segment_matches(&star, OsStr::new(".hidden.beancount")));
        assert!(!segment_matches(&star, OsStr::new("._a.beancount")));
    }

    #[test]
    fn test_segment_matches_dot_pattern_matches_hidden_name() {
        let dot = wild(".*.beancount");
        assert!(segment_matches(&dot, OsStr::new(".hidden.beancount")));
        assert!(segment_matches(&dot, OsStr::new("._a.beancount")));
        assert!(!segment_matches(&dot, OsStr::new("a.beancount")));
    }

    #[test]
    fn test_segment_matches_question_and_class_skip_hidden_name() {
        assert!(!segment_matches(
            &wild("?h.beancount"),
            OsStr::new(".h.beancount")
        ));
        assert!(segment_matches(
            &wild("?h.beancount"),
            OsStr::new("xh.beancount")
        ));
        assert!(!segment_matches(
            &wild("[.]h.beancount"),
            OsStr::new(".h.beancount")
        ));
        assert!(!segment_matches(
            &wild("[!a]h.beancount"),
            OsStr::new(".h.beancount")
        ));
        assert!(segment_matches(&wild(".[h]*"), OsStr::new(".h.beancount")));
    }

    #[test]
    fn test_segment_matches_literal_names_hidden_entry() {
        let literal = Segment::Literal(".hidden".into());
        assert!(segment_matches(&literal, OsStr::new(".hidden")));
        assert!(!segment_matches(&literal, OsStr::new("hidden")));
    }

    #[test]
    fn test_recursive_may_cross_skips_hidden_name() {
        assert!(recursive_may_cross(OsStr::new("sub")));
        assert!(!recursive_may_cross(OsStr::new(".git")));
    }

    #[test]
    fn test_matches_path_wildcard_and_literal_components() {
        assert!(matches("x/*.beancount", "x/a.beancount"));
        assert!(!matches("x/*.beancount", "x/.hidden.beancount"));
        assert!(matches("x/.*.beancount", "x/.hidden.beancount"));
        assert!(matches(".hidden/*.beancount", ".hidden/a.beancount"));
        assert!(!matches(".hidden/*.beancount", ".hidden/.b.beancount"));
        assert!(!matches("*/a.beancount", ".hidden/a.beancount"));
        assert!(matches("./x/*.beancount", "x/a.beancount"));
        assert!(!matches("x/*.beancount", "x/sub/a.beancount"));
    }

    #[test]
    fn test_matches_path_recursive_skips_hidden_directories_and_files() {
        assert!(matches("x/**/*.beancount", "x/a.beancount"));
        assert!(matches("x/**/*.beancount", "x/sub/deep/a.beancount"));
        assert!(!matches("x/**/*.beancount", "x/.git/a.beancount"));
        assert!(!matches("x/**/*.beancount", "x/sub/.git/a.beancount"));
        assert!(!matches("x/**/*.beancount", "x/sub/.a.beancount"));
        assert!(matches("x/**/.*.beancount", "x/sub/.a.beancount"));
        assert!(matches("x/**", "x/sub/a.beancount"));
        assert!(!matches("x/**", "x/.a.beancount"));
        assert!(matches("x/.git/**/*.beancount", "x/.git/sub/a.beancount"));
    }

    #[test]
    fn test_new_rejects_invalid_component() {
        assert!(IncludePattern::new("x/[a.beancount").is_err());
    }
}
