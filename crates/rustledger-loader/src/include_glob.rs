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
//! The `glob` crate's `require_literal_leading_dot` is another rule: on disk
//! `.*.beancount` then finds nothing, and it panics on a name that is not
//! UTF-8. So the crate compares single names only, in [`name_matches`].

use glob::Pattern;
use std::path::PathBuf;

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
/// # Errors
///
/// Returns an error string if the pattern is invalid.
pub fn match_include_glob(
    pattern: &str,
    candidates: impl IntoIterator<Item = PathBuf>,
) -> Result<Vec<PathBuf>, String> {
    let parts = parse(pattern)?;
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

/// The parts of `pattern`, one per name.
fn parse(pattern: &str) -> Result<Vec<Pattern>, String> {
    // The whole pattern first, so an error's position counts from its start.
    Pattern::new(pattern).map_err(|e| e.to_string())?;
    names(pattern)
        .map(|name| Pattern::new(name).map_err(|e| e.to_string()))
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
fn path_matches(parts: &[Pattern], path: &str) -> bool {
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
fn skip_recursive(parts: &[Pattern], reached: &mut [bool]) {
    for (i, part) in parts.iter().enumerate() {
        if is_recursive(part) {
            reached[i + 1] |= reached[i];
        }
    }
}

fn is_recursive(part: &Pattern) -> bool {
    part.as_str() == "**"
}

/// The rule: whether one part of a pattern matches one name. For `**`, whether
/// the name can be one of those it matches.
fn name_matches(part: &Pattern, name: &str) -> bool {
    let part_text = part.as_str();
    if !crate::is_glob_pattern(part_text) {
        return part_text == name;
    }
    (!name.starts_with('.') || part_text.starts_with('.')) && name != ".." && part.matches(name)
}
