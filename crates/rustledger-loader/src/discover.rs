//! Finding a ledger's root journal without being told where it is.
//!
//! Both the language server and `rledger format` need this: neither is
//! handed a root, but both must resolve options (`render_commas`,
//! per-commodity declarations) that only exist there. The list of names
//! lives here so the two cannot disagree about what a root looks like —
//! a file the LSP formats one way and the CLI another is precisely the
//! failure this is meant to prevent.
//!
//! # How far up a search may look
//!
//! Both callers are bounded by [`root_search_ceiling`], so they agree on
//! where a root may be as well as on what it is called. The language server
//! passes the client's workspace folders: the folder that contains the file
//! is the bound. `rledger format` has no workspace, so it gets the rule the
//! server uses for a file outside every workspace folder: the nearest
//! version-control root strictly below `$HOME`, or else only the file's own
//! directory. Opening or formatting `~/notes/x.beancount` must not read
//! whatever ledgers happen to sit in `~` or `/`. A root above the bound is
//! reached only by naming it: `journalFile` in the server, `--ledger` in
//! `format`.

use std::path::{Path, PathBuf};

/// Common root journal filenames, in priority order.
pub const COMMON_ROOT_NAMES: &[&str] = &[
    "main.bean",
    "main.beancount",
    "ledger.bean",
    "ledger.beancount",
    "journal.bean",
    "journal.beancount",
    "index.bean",
    "index.beancount",
];

/// Entries whose presence makes a directory a project root, for
/// [`root_search_ceiling`] when no workspace folder says where the project is.
pub const VCS_MARKERS: &[&str] = &[".git", ".hg", ".jj"];

/// The root journal directly inside `dir`, if one is there.
///
/// Checks [`COMMON_ROOT_NAMES`] in order and returns the first that exists
/// as a file. Does not recurse and does not walk upward — see
/// [`discover_journal_upward_within`] for that.
#[must_use]
pub fn discover_journal_file(dir: &Path) -> Option<PathBuf> {
    for name in COMMON_ROOT_NAMES {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

/// The nearest root journal at or above `start`, looking no higher than
/// `ceiling`.
///
/// Walks toward `ceiling` and returns the first directory that holds one.
/// Nearest wins, so a nested sub-ledger with its own root beats an outer one
/// — the same "most specific enclosing scope" rule an editor or a
/// version-control tool uses. `ceiling` itself is searched. A `start` that is not inside `ceiling`
/// searches nothing, so a caller that computed the ceiling for a different
/// file cannot widen the search by mistake.
///
/// `start` is a DIRECTORY. Callers with a file path should pass its parent.
#[must_use]
pub fn discover_journal_upward_within(start: &Path, ceiling: &Path) -> Option<PathBuf> {
    dirs_within(start, ceiling).find_map(discover_journal_file)
}

/// `start` and its ancestors, up to and including `ceiling`. Empty when
/// `start` is not inside `ceiling`. Lexical, like [`Path::starts_with`]:
/// [`root_search_ceiling`] is what reconciles symlinked spellings.
fn dirs_within<'a>(start: &'a Path, ceiling: &'a Path) -> impl Iterator<Item = &'a Path> {
    let inside = start.starts_with(ceiling);
    start
        .ancestors()
        .take_while(move |d| inside && d.starts_with(ceiling))
}

/// The highest directory the language server's root search may look in, for
/// a file in `dir`.
///
/// 1. **Workspace.** The outermost of `workspace_roots` that contains `dir`.
///    The user chose that folder as the project, so everything in it is fair
///    game and nothing above it is. A workspace folder above `$HOME` (`/`, or
///    `/home`) is clamped to `$HOME` for a file inside it.
/// 2. **No workspace contains the file** (single-file mode, or a file opened
///    from outside the workspace). The nearest ancestor holding a
///    [`VCS_MARKERS`] entry, but only strictly below `$HOME`: a dotfiles
///    repository at `$HOME` is not a ledger project, and a marker above it
///    belongs to someone else.
/// 3. **Otherwise** `dir` itself: only the file's own directory.
///
/// Never returns a directory above `dir`'s `$HOME` for a file inside `$HOME`.
/// `home` is a parameter rather than read here so callers and tests can say
/// what it is; `None` means unknown, which disables the clamp but keeps
/// rules 2 and 3 from walking above the filesystem root's children.
///
/// Workspace paths are compared lexically first and then canonically, so a
/// workspace opened through a symlink still contains files the client names
/// by their real path (and the reverse). The result is always an ancestor of
/// `dir` in `dir`'s own spelling, ready for [`discover_journal_upward_within`]
/// and [`discover_include_roots_within`].
#[must_use]
pub fn root_search_ceiling(
    dir: &Path,
    workspace_roots: &[PathBuf],
    home: Option<&Path>,
) -> PathBuf {
    if let Some(ws) = workspace_ceiling(dir, workspace_roots) {
        if let Some(home) = home
            && dir.starts_with(home)
            && home.starts_with(&ws)
            && home != ws
        {
            return home.to_path_buf();
        }
        return ws;
    }

    for d in dir.ancestors() {
        // Stop BEFORE `$HOME` and before the filesystem root: neither is a
        // project, and both are where unrelated ledgers accumulate.
        if home.is_some_and(|h| d == h) || d.parent().is_none() {
            break;
        }
        if VCS_MARKERS.iter().any(|m| d.join(m).exists()) {
            return d.to_path_buf();
        }
    }
    dir.to_path_buf()
}

/// The outermost workspace root containing `dir`, as an ancestor of `dir` in
/// `dir`'s spelling.
fn workspace_ceiling(dir: &Path, workspace_roots: &[PathBuf]) -> Option<PathBuf> {
    // Lexical first: no syscalls, and the common case.
    let lexical = workspace_roots
        .iter()
        .filter(|ws| dir.starts_with(ws))
        .min_by_key(|ws| ws.components().count());
    if let Some(ws) = lexical {
        return Some(ws.clone());
    }

    // Then through symlinks. The depth of `dir` below the workspace is the
    // same in both spellings, so walking that many levels up `dir` gives the
    // workspace in `dir`'s own spelling.
    let real_dir = dir.canonicalize().ok()?;
    let below = workspace_roots
        .iter()
        .filter_map(|ws| ws.canonicalize().ok())
        .filter(|ws| real_dir.starts_with(ws))
        .map(|ws| real_dir.components().count() - ws.components().count())
        .max()?;
    dir.ancestors().nth(below).map(Path::to_path_buf)
}

/// How far up the tree [`discover_include_roots_within`] looks, even inside
/// its ceiling.
///
/// A ledger's root sits a directory or two above its statements in every
/// layout seen in the wild.
const MAX_LEVELS: usize = 8;

/// How many candidate roots [`discover_include_roots_within`] returns.
///
/// Each one costs the caller a full ledger load to test, so the cap is what
/// keeps a directory holding many ledgers from turning one file-open into a
/// long stall. Nearest first, so the cap drops the least likely candidates.
pub const MAX_CANDIDATES: usize = 16;

/// The default number of files [`discover_include_roots_within`] opens to
/// look for an `include`, across all levels ([`RootScanLimits::max_files`]).
pub const MAX_SCANNED_FILES: usize = 512;

/// The default number of bytes [`discover_include_roots_within`] reads in
/// total, across all the files it scans ([`RootScanLimits::max_bytes`]).
///
/// The scan's answer is usually NO, and a no costs a full read of the file,
/// so a workspace holding a few very large unrelated ledgers would otherwise
/// cost a read of all of them on every open that finds no root.
pub const MAX_SCANNED_BYTES: u64 = 64 * 1024 * 1024;

/// How much [`discover_include_roots_within`] may read: a budget of files and
/// of bytes, shared across every directory it looks in.
///
/// Configurable because the right size depends on the layout: a directory of
/// more statement files than the default next to an unconventionally named
/// root in its parent needs more, and a user who wants the search to read
/// almost nothing can ask for less. Built through [`Self::with_max_files`]
/// and [`Self::with_max_bytes`], which refuse zero and anything above
/// [`Self::FILES_UPPER_BOUND`] / [`Self::BYTES_UPPER_BOUND`]: zero would
/// silently turn the search off (use `journalFile` to name a root instead),
/// and an unbounded value would bring back the reads the caps exist to stop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RootScanLimits {
    /// Files opened at most. Defaults to [`MAX_SCANNED_FILES`].
    max_files: usize,
    /// Bytes read at most. Defaults to [`MAX_SCANNED_BYTES`].
    max_bytes: u64,
}

impl Default for RootScanLimits {
    fn default() -> Self {
        Self {
            max_files: MAX_SCANNED_FILES,
            max_bytes: MAX_SCANNED_BYTES,
        }
    }
}

/// A [`RootScanLimits`] value outside the accepted range.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{name} must be between 1 and {max}, got {value}")]
pub struct RootScanLimitError {
    /// Which limit: `max_files` or `max_bytes`.
    pub name: &'static str,
    /// The value that was refused.
    pub value: u64,
    /// The largest value accepted.
    pub max: u64,
}

impl RootScanLimits {
    /// The largest file budget accepted.
    pub const FILES_UPPER_BOUND: usize = 100_000;
    /// The largest byte budget accepted (1 GiB).
    pub const BYTES_UPPER_BOUND: u64 = 1024 * 1024 * 1024;

    /// Files opened at most.
    #[must_use]
    pub const fn max_files(&self) -> usize {
        self.max_files
    }

    /// Bytes read at most.
    #[must_use]
    pub const fn max_bytes(&self) -> u64 {
        self.max_bytes
    }

    /// These limits with a file budget of `n`.
    ///
    /// # Errors
    ///
    /// [`RootScanLimitError`] when `n` is zero or above
    /// [`Self::FILES_UPPER_BOUND`].
    pub fn with_max_files(self, n: u64) -> Result<Self, RootScanLimitError> {
        let max = Self::FILES_UPPER_BOUND as u64;
        if n == 0 || n > max {
            return Err(RootScanLimitError {
                name: "max_files",
                value: n,
                max,
            });
        }
        // In range, so it fits a usize on every platform (100,000 < 2^32).
        Ok(Self {
            max_files: usize::try_from(n).unwrap_or(Self::FILES_UPPER_BOUND),
            ..self
        })
    }

    /// These limits with a byte budget of `n`.
    ///
    /// # Errors
    ///
    /// [`RootScanLimitError`] when `n` is zero or above
    /// [`Self::BYTES_UPPER_BOUND`].
    pub const fn with_max_bytes(self, n: u64) -> Result<Self, RootScanLimitError> {
        if n == 0 || n > Self::BYTES_UPPER_BOUND {
            return Err(RootScanLimitError {
                name: "max_bytes",
                value: n,
                max: Self::BYTES_UPPER_BOUND,
            });
        }
        Ok(Self {
            max_bytes: n,
            ..self
        })
    }
}

/// What [`discover_include_roots_within`] found.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RootCandidates {
    /// Files that declare an `include`, nearest first.
    pub candidates: Vec<PathBuf>,
    /// Whether a cap ([`MAX_CANDIDATES`], or the [`RootScanLimits`] budget)
    /// cut the search short.
    ///
    /// A truncated search can only end in a wrong answer that looks like an
    /// ordinary one: the file's real root was not looked at and it is
    /// validated alone, reporting accounts as never opened with nothing to
    /// say why. A caller should say so.
    pub truncated: bool,
}

/// Files that might be the root of the ledger containing `target`, nearest
/// first, looking no higher than `ceiling` (see [`root_search_ceiling`]).
///
/// [`discover_journal_upward_within`] only recognizes the names in
/// [`COMMON_ROOT_NAMES`], so a ledger rooted at `m1.beancount` is invisible to
/// it and its sub-files fall back to being validated alone, reporting accounts
/// as unopened that an `include`d file opens (#2285).
///
/// This is the fallback for that: any file near `target` that declares an
/// `include` is a candidate, whatever it is called. Deliberately returns
/// candidates rather than an answer, because "does this root actually reach
/// that file" can only be settled by resolving the includes, which is the
/// caller's business and expensive enough to be worth caching there.
///
/// Cheap on purpose. Directory listings plus a substring check, no parsing: a
/// file with no `include` anywhere in it cannot be the root of anything. And
/// bounded three ways besides the ceiling: `MAX_LEVELS` (8) directories,
/// and the files and bytes `limits` allows.
#[must_use]
pub fn discover_include_roots_within(
    target: &Path,
    ceiling: &Path,
    limits: RootScanLimits,
) -> RootCandidates {
    let mut out = RootCandidates::default();
    let Some(start) = target.parent() else {
        return out;
    };
    let mut files_left = limits.max_files;
    let mut bytes_left = limits.max_bytes;
    for current in dirs_within(start, ceiling).take(MAX_LEVELS) {
        // An unreadable directory holds no candidates, which is not the same
        // as there being none above it. Stopping here would let one directory
        // the user cannot read hide their actual root, so carry on upward.
        let Ok(entries) = std::fs::read_dir(current) else {
            continue;
        };

        // Sorted so the answer does not depend on directory order, which
        // varies by filesystem. Two candidate roots in one directory is
        // already unusual; picking a different one run to run would be worse.
        let mut here: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p != target
                    && p.extension()
                        .is_some_and(|e| e == "beancount" || e == "bean")
            })
            .collect();
        here.sort();

        for candidate in here {
            if files_left == 0 || bytes_left == 0 {
                out.truncated = true;
                return out;
            }
            files_left -= 1;
            if declares_an_include(&candidate, &mut bytes_left) {
                out.candidates.push(candidate);
                if out.candidates.len() >= MAX_CANDIDATES {
                    out.truncated = true;
                    return out;
                }
            } else if bytes_left == 0 {
                // The budget ran out, possibly inside this file, so a "no"
                // here may be an `include` that was never reached.
                out.truncated = true;
                return out;
            }
        }
    }
    out
}

/// Whether `path` contains an `include` directive, reading at most
/// `*budget` bytes and charging what it reads to `budget`.
///
/// Substring rather than a parse: this runs over every nearby file to decide
/// which ones are worth loading properly, and being wrong in the permissive
/// direction only costs one load that the caller then rejects. Being wrong in
/// the other direction would hide the real root.
///
/// Chunked, because the answer is usually NO and a no costs a full read
/// however it is spelled. Reading the file into a `String` allocates the whole
/// of the ledger next door, and reading it a line at a time was measurably
/// worse again: one buffer reused across chunks beats both. The overlap is
/// what keeps a match split across a chunk boundary from being missed.
fn declares_an_include(path: &Path, budget: &mut u64) -> bool {
    use std::io::Read;

    const NEEDLE: &[u8] = b"include";
    const CHUNK: usize = 256 * 1024;

    let Ok(file) = std::fs::File::open(path) else {
        return false;
    };
    let mut file = file.take(*budget);
    let mut buf = vec![0u8; CHUNK + NEEDLE.len()];
    let mut carry = 0usize;
    loop {
        let read = match file.read(&mut buf[carry..]) {
            Ok(0) => return false,
            Ok(n) => n,
            // A read error is not an opinion about the file's contents.
            Err(_) => return false,
        };
        *budget = budget.saturating_sub(read as u64);
        let end = carry + read;
        if contains_needle(&buf[..end], NEEDLE) {
            return true;
        }
        // Keep the tail so `inclu|de` across a boundary still matches.
        let keep = NEEDLE.len() - 1;
        if end > keep {
            buf.copy_within(end - keep..end, 0);
            carry = keep;
        } else {
            carry = end;
        }
    }
}

/// `haystack.windows(n).any(..)` for a fixed needle, without building a slice
/// per position.
///
/// Anchoring on the first byte and only then comparing is what closes the gap
/// with `str::contains`, whose optimized search this is standing in for. The
/// naive form measured at four times the cost over a megabyte of ledger, which
/// is a file this reads in full every time the answer is no.
fn contains_needle(haystack: &[u8], needle: &[u8]) -> bool {
    let Some((&first, _)) = needle.split_first() else {
        return true;
    };
    let mut at = 0;
    while let Some(offset) = haystack[at..].iter().position(|&b| b == first) {
        let start = at + offset;
        if haystack[start..].starts_with(needle) {
            return true;
        }
        at = start + 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use std::fs;

    /// The #2285 shape: a root whose name discovery does not know, above a
    /// sub-file that declares no includes of its own.
    #[test]
    fn finds_a_root_that_is_not_conventionally_named() {
        let dir = tempfile::tempdir().expect("tempdir");
        let sub_dir = dir.path().join("ledger");
        fs::create_dir_all(&sub_dir).expect("mkdir");
        let target = sub_dir.join("2025-01.beancount");
        fs::write(&target, "2026-01-01 balance Assets:Cash 0.00 EUR\n").expect("write target");
        fs::write(
            dir.path().join("accounts.beancount"),
            "2025-01-01 open Assets:Cash\n",
        )
        .expect("write accounts");
        let root = dir.path().join("m1.beancount");
        fs::write(
            &root,
            "include \"accounts.beancount\"\ninclude \"ledger/2025-01.beancount\"\n",
        )
        .expect("write root");

        let found = roots(&target, dir.path());
        assert!(
            found.contains(&root),
            "the include-declaring root must be a candidate; got {found:?}"
        );
        assert!(
            !found.contains(&target),
            "the file itself must never be its own candidate: {found:?}"
        );
    }

    /// A file with no `include` anywhere cannot be a root, and testing it would
    /// cost the caller a full ledger load for nothing.
    #[test]
    fn skips_files_that_declare_no_include() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "2026-01-01 balance Assets:Cash 0.00 EUR\n").expect("write target");
        fs::write(
            dir.path().join("plain.beancount"),
            "2025-01-01 open Assets:Cash\n",
        )
        .expect("write plain");

        assert_eq!(
            roots(&target, dir.path()),
            Vec::<PathBuf>::new(),
            "a file with no include must not be offered as a root"
        );
    }

    /// Nearest first, because the caller takes the first that reaches the file
    /// and a sub-ledger's own root should beat an outer one.
    #[test]
    fn orders_candidates_nearest_first() {
        let dir = tempfile::tempdir().expect("tempdir");
        let inner_dir = dir.path().join("sub");
        fs::create_dir_all(&inner_dir).expect("mkdir");
        let target = inner_dir.join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        let inner = inner_dir.join("inner.beancount");
        fs::write(&inner, "include \"txns.beancount\"\n").expect("write inner");
        let outer = dir.path().join("outer.beancount");
        fs::write(&outer, "include \"sub/txns.beancount\"\n").expect("write outer");

        let found = roots(&target, dir.path());
        assert_eq!(
            found.first(),
            Some(&inner),
            "the nearer root must come first; got {found:?}"
        );
        assert!(found.contains(&outer));
    }

    /// The line-at-a-time scan must not stop before it reaches the include.
    ///
    /// Short-circuiting is the point of reading this way, and a scan that
    /// gave up early would silently drop roots whose includes sit below a
    /// header comment or a block of options, which is where they usually are.
    #[test]
    fn finds_an_include_that_is_not_on_the_first_line() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");

        let mut body = String::new();
        body.push_str(";; a long header comment\n".repeat(500).as_str());
        body.push_str("option \"title\" \"Ledger\"\n");
        body.push_str("include \"txns.beancount\"\n");
        let root = dir.path().join("late.beancount");
        fs::write(&root, body).expect("write root");

        assert!(
            roots(&target, dir.path()).contains(&root),
            "an include below a header must still be found"
        );
    }

    /// An `include` straddling a chunk boundary must still be found.
    ///
    /// The scan reads a fixed chunk at a time and carries the last few bytes
    /// forward for exactly this. Nothing else exercises that carry, and an
    /// off-by-one in it fails silently: the root is simply never offered, and
    /// the user gets #2285's wrong diagnostic back with no clue why.
    ///
    /// Sweeps a window of offsets rather than computing where the boundary
    /// falls. The first draft placed the word at `CHUNK - n`, which is not the
    /// boundary at all (the buffer is a chunk plus the needle), so the word
    /// landed inside the first read every time and the case passed with the
    /// carry removed entirely. A sweep cannot be wrong about the arithmetic
    /// because it does not do any.
    #[test]
    fn finds_an_include_split_across_a_chunk_boundary() {
        const CHUNK: usize = 256 * 1024;
        let dir = tempfile::tempdir().expect("tempdir");

        for offset in (CHUNK - 8)..(CHUNK + 32) {
            let root = dir.path().join("root.beancount");
            let mut body = ";".repeat(offset);
            body.push_str("include \"txns.beancount\"\n");
            fs::write(&root, &body).expect("write root");

            assert!(
                declares_an_include(&root, &mut MAX_SCANNED_BYTES.clone()),
                "`include` starting at byte {offset} was missed; \
                 the chunk carry does not cover this alignment"
            );
        }
    }

    /// Candidates from one directory come out in a defined order.
    ///
    /// The caller takes the first candidate that reaches the file, so an
    /// order that varied by filesystem would mean two machines adopting
    /// different roots for the same tree. `read_dir` makes no ordering
    /// promise and ext4 with `dir_index` really does return hash order.
    ///
    /// Honest about its reach: on a filesystem that happens to enumerate in
    /// order this passes with the sort removed, which is exactly what
    /// happened when the sort was mutated away here. It bites where it
    /// matters and is worth having for that, but it is not proof on this
    /// machine.
    #[test]
    fn candidates_from_one_directory_are_ordered() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        // Created in reverse, so creation order is not the expected order.
        for name in ["zulu", "mike", "alpha"] {
            fs::write(
                dir.path().join(format!("{name}.beancount")),
                "include \"txns.beancount\"\n",
            )
            .expect("write root");
        }

        let found = roots(&target, dir.path());
        let mut expected = found.clone();
        expected.sort();
        assert_eq!(
            found, expected,
            "candidates from one directory must be sorted, whatever `read_dir` returns"
        );
    }

    /// The candidate cap is exact, so a caller can tell saturation from a
    /// directory that simply holds that many ledgers.
    ///
    /// Nothing else pins the number, and a cap that quietly returned one more
    /// or one fewer would make the caller's "did we truncate" check wrong in
    /// the direction that stays silent.
    #[test]
    fn returns_at_most_max_candidates() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        for i in 0..(MAX_CANDIDATES + 5) {
            fs::write(
                dir.path().join(format!("root{i:03}.beancount")),
                "include \"txns.beancount\"\n",
            )
            .expect("write root");
        }

        assert_eq!(
            roots(&target, dir.path()).len(),
            MAX_CANDIDATES,
            "the cap must be exact for the caller's saturation check to mean anything"
        );
    }

    /// Bytes that are not UTF-8 must not panic or be reported as a root.
    #[test]
    fn a_non_utf8_file_is_not_a_candidate() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        fs::write(
            dir.path().join("binary.beancount"),
            [0xff, 0xfe, 0x00, 0x01],
        )
        .expect("write binary");

        assert_eq!(
            roots(&target, dir.path()),
            Vec::<PathBuf>::new(),
            "unreadable bytes are not an include"
        );
    }

    /// The walk is bounded. Without a cap, opening a scratch file would read
    /// every beancount file between it and the filesystem root.
    ///
    /// Tests that a bound EXISTS, not that it is eight: the fixture is built
    /// from `MAX_LEVELS`, so it moves with the constant and passes at any
    /// value. Removing the bound altogether does fail it. Nothing depends on
    /// the exact number, unlike `MAX_CANDIDATES`, which a caller compares
    /// against and which is pinned separately.
    #[test]
    fn stops_walking_up_after_max_levels() {
        let dir = tempfile::tempdir().expect("tempdir");
        let mut deep = dir.path().to_path_buf();
        for i in 0..(MAX_LEVELS + 3) {
            deep = deep.join(format!("d{i}"));
        }
        fs::create_dir_all(&deep).expect("mkdir");
        let target = deep.join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        // A root far enough up to be outside the walk.
        fs::write(
            dir.path().join("root.beancount"),
            "include \"x.beancount\"\n",
        )
        .expect("write root");

        assert_eq!(
            roots(&target, dir.path()),
            Vec::<PathBuf>::new(),
            "a root beyond MAX_LEVELS must not be reached"
        );
    }

    use super::*;

    #[test]
    fn finds_a_root_beside_the_file_and_prefers_the_nearest() {
        let dir = tempfile::tempdir().expect("tempdir");
        let outer = dir.path();
        let inner = outer.join("sub/deeper");
        std::fs::create_dir_all(&inner).expect("mkdir");

        std::fs::write(outer.join("main.beancount"), "").expect("write outer");
        assert_eq!(
            discover_journal_upward_within(&inner, outer),
            Some(outer.join("main.beancount")),
            "walks up when nothing is nearer"
        );

        let nested = outer.join("sub").join("ledger.beancount");
        std::fs::write(&nested, "").expect("write inner");
        assert_eq!(
            discover_journal_upward_within(&inner, outer),
            Some(nested),
            "a nearer root wins over an outer one"
        );
    }

    #[test]
    fn name_priority_is_stable_and_directories_do_not_count() {
        let dir = tempfile::tempdir().expect("tempdir");
        // A DIRECTORY named like a root must not be mistaken for one.
        std::fs::create_dir(dir.path().join("main.bean")).expect("mkdir");
        assert_eq!(discover_journal_file(dir.path()), None);

        std::fs::write(dir.path().join("journal.beancount"), "").expect("write");
        std::fs::write(dir.path().join("main.beancount"), "").expect("write");
        assert_eq!(
            discover_journal_file(dir.path()),
            Some(dir.path().join("main.beancount")),
            "`main.beancount` outranks `journal.beancount`"
        );
    }

    /// Candidates for `target` under `ceiling`, the shape most tests assert on.
    fn roots(target: &Path, ceiling: &Path) -> Vec<PathBuf> {
        discover_include_roots_within(target, ceiling, RootScanLimits::default()).candidates
    }

    /// A ledger that WOULD be a candidate if the search reached it: it
    /// declares an include, and of the target itself, so a search that read
    /// it would offer it.
    fn plant_stray(dir: &Path, name: &str, target: &Path) -> PathBuf {
        let stray = dir.join(name);
        fs::write(&stray, format!("include \"{}\"\n", target.display())).expect("write stray");
        stray
    }

    /// The tempdir layout these share: `<tmp>/above/ws/sub/txns.beancount`,
    /// with strays planted in `<tmp>` and `<tmp>/above`, i.e. in the parent
    /// directories of the workspace `ws`. Hermetic whatever else is in TMPDIR:
    /// every search below is bounded by `ws`, so nothing above `<tmp>` can be
    /// reached either.
    struct Layout {
        _tmp: tempfile::TempDir,
        ws: PathBuf,
        sub: PathBuf,
        target: PathBuf,
        strays: Vec<PathBuf>,
    }

    fn layout() -> Layout {
        let tmp = tempfile::tempdir().expect("tempdir");
        let above = tmp.path().join("above");
        let ws = above.join("ws");
        let sub = ws.join("sub");
        fs::create_dir_all(&sub).expect("mkdir");
        let target = sub.join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        let strays = vec![
            plant_stray(tmp.path(), "main.beancount", &target),
            plant_stray(tmp.path(), "stray.beancount", &target),
            plant_stray(&above, "ledger.bean", &target),
            plant_stray(&above, "other.beancount", &target),
        ];
        Layout {
            _tmp: tmp,
            ws,
            sub,
            target,
            strays,
        }
    }

    /// A root inside the workspace is still found, by name and by include.
    #[test]
    fn test_discover_within_finds_a_root_inside_the_workspace() {
        let l = layout();
        let main = l.ws.join("main.beancount");
        fs::write(&main, "include \"sub/txns.beancount\"\n").expect("write main");
        let m1 = l.ws.join("m1.beancount");
        fs::write(&m1, "include \"sub/txns.beancount\"\n").expect("write m1");

        assert_eq!(
            discover_journal_upward_within(&l.sub, &l.ws),
            Some(main.clone())
        );
        let found = roots(&l.target, &l.ws);
        assert_eq!(found, vec![m1, main], "both in-workspace roots, sorted");
    }

    /// Ledgers above the workspace are not reached, by name or by include,
    /// even though each of them includes the target.
    #[test]
    fn test_discover_within_does_not_read_above_the_ceiling() {
        let l = layout();
        assert_eq!(discover_journal_upward_within(&l.sub, &l.ws), None);
        let found = discover_include_roots_within(&l.target, &l.ws, RootScanLimits::default());
        assert_eq!(found, RootCandidates::default(), "strays: {:?}", l.strays);

        // A ceiling above them does see them, which is what proves the strays
        // are real candidates and the bound is what excluded them.
        let tmp = l.ws.parent().and_then(Path::parent).expect("tmp");
        assert_eq!(
            discover_journal_upward_within(&l.sub, tmp),
            Some(l.ws.parent().expect("above").join("ledger.bean"))
        );
    }

    /// A start outside the ceiling searches nothing, rather than everything.
    #[test]
    fn test_discover_within_start_outside_ceiling_searches_nothing() {
        let l = layout();
        let elsewhere = l.ws.join("elsewhere");
        fs::create_dir_all(&elsewhere).expect("mkdir");
        assert_eq!(discover_journal_upward_within(&l.sub, &elsewhere), None);
        assert!(roots(&l.target, &elsewhere).is_empty());
    }

    /// Rule 1: the outermost workspace folder containing the file.
    #[test]
    fn test_root_search_ceiling_uses_the_containing_workspace() {
        let l = layout();
        let unrelated = l.ws.parent().expect("above").join("unrelated");
        let ws = vec![unrelated, l.sub.clone(), l.ws.clone()];
        assert_eq!(root_search_ceiling(&l.sub, &ws, None), l.ws);
    }

    /// A workspace above `$HOME` is clamped to `$HOME`.
    #[test]
    fn test_root_search_ceiling_never_passes_home() {
        let l = layout();
        let home = l.ws.parent().expect("above").to_path_buf();
        let top = home.parent().expect("tmp").to_path_buf();
        assert_eq!(
            root_search_ceiling(&l.sub, std::slice::from_ref(&top), Some(&home)),
            home
        );
        assert_eq!(
            root_search_ceiling(&l.sub, std::slice::from_ref(&l.ws), Some(&home)),
            l.ws,
            "a workspace below home is left alone"
        );
    }

    /// Rule 3: single-file mode with no VCS root searches only the file's own
    /// directory, so the in-workspace root one level up is not reached either.
    #[test]
    fn test_root_search_ceiling_single_file_mode_is_the_files_directory() {
        let l = layout();
        // `home` is the tempdir, so the VCS search ends inside it whatever
        // the machine's TMPDIR sits under.
        let home = l.ws.parent().and_then(Path::parent).expect("tmp");
        let ceiling = root_search_ceiling(&l.sub, &[], Some(home));
        assert_eq!(ceiling, l.sub);
        fs::write(
            l.ws.join("main.beancount"),
            "include \"sub/txns.beancount\"\n",
        )
        .expect("write main");
        assert_eq!(discover_journal_upward_within(&l.sub, &ceiling), None);
        assert!(roots(&l.target, &ceiling).is_empty());
    }

    /// Rule 2: single-file mode stops at the nearest VCS root below `$HOME`,
    /// and a VCS root AT `$HOME` (a dotfiles repository) does not count.
    #[test]
    fn test_root_search_ceiling_single_file_mode_stops_at_vcs_root() {
        let l = layout();
        let above = l.ws.parent().expect("above").to_path_buf();
        fs::create_dir(l.ws.join(".git")).expect("mkdir .git");
        assert_eq!(root_search_ceiling(&l.sub, &[], Some(&above)), l.ws);

        // `.git` as a FILE is a worktree or submodule, and counts the same.
        fs::remove_dir(l.ws.join(".git")).expect("rm .git");
        fs::write(l.ws.join(".git"), "gitdir: elsewhere\n").expect("write .git");
        assert_eq!(root_search_ceiling(&l.sub, &[], Some(&above)), l.ws);

        // A marker at home is a dotfiles repo, not a project.
        fs::remove_file(l.ws.join(".git")).expect("rm .git");
        fs::create_dir(above.join(".git")).expect("mkdir .git at home");
        assert_eq!(root_search_ceiling(&l.sub, &[], Some(&above)), l.sub);
    }

    /// A file outside every workspace folder gets single-file rules, not the
    /// workspace's.
    #[test]
    fn test_root_search_ceiling_file_outside_workspace_is_single_file() {
        let l = layout();
        let other_ws = l.ws.parent().expect("above").join("other-ws");
        fs::create_dir_all(&other_ws).expect("mkdir");
        let home = l.ws.parent().and_then(Path::parent).expect("tmp");
        assert_eq!(root_search_ceiling(&l.sub, &[other_ws], Some(home)), l.sub);
    }

    /// A workspace opened through a symlink contains files named by their
    /// real path, and the ceiling comes back in the file's own spelling.
    #[cfg(unix)]
    #[test]
    fn test_root_search_ceiling_sees_through_symlinked_workspace() {
        let l = layout();
        let link = l.ws.parent().expect("above").join("ws-link");
        std::os::unix::fs::symlink(&l.ws, &link).expect("symlink");
        assert_eq!(
            root_search_ceiling(&l.sub, std::slice::from_ref(&link), None),
            l.ws
        );
        // And the reverse: the workspace is real, the file is via the link.
        let sub_via_link = link.join("sub");
        assert_eq!(
            root_search_ceiling(&sub_via_link, std::slice::from_ref(&l.ws), None),
            link
        );
    }

    /// The file cap is exact and reported, so the caller can warn.
    #[test]
    fn test_discover_include_roots_within_caps_files_scanned() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        for i in 0..=MAX_SCANNED_FILES {
            fs::write(dir.path().join(format!("f{i:04}.beancount")), "\n").expect("write");
        }
        // Sorts after every `f…` file, so only a search that ignored the cap
        // would reach it.
        fs::write(
            dir.path().join("z.beancount"),
            "include \"txns.beancount\"\n",
        )
        .expect("write root");
        let found = discover_include_roots_within(&target, dir.path(), RootScanLimits::default());
        assert!(found.candidates.is_empty(), "{:?}", found.candidates);
        assert!(found.truncated, "a capped search must say so");
    }

    /// A custom file budget is respected exactly: with room for the root it
    /// is found, one file short it is not, and the search says so.
    #[test]
    fn test_discover_include_roots_within_respects_a_custom_file_cap() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        for name in ["a", "b"] {
            fs::write(dir.path().join(format!("{name}.beancount")), "\n").expect("write");
        }
        let root = dir.path().join("c.beancount");
        fs::write(&root, "include \"txns.beancount\"\n").expect("write root");

        let three = RootScanLimits::default().with_max_files(3).expect("valid");
        let found = discover_include_roots_within(&target, dir.path(), three);
        assert_eq!(found.candidates, vec![root]);
        assert!(!found.truncated);

        let two = RootScanLimits::default().with_max_files(2).expect("valid");
        let found = discover_include_roots_within(&target, dir.path(), two);
        assert!(found.candidates.is_empty(), "{:?}", found.candidates);
        assert!(found.truncated, "a capped search must say so");
    }

    /// A custom byte budget is respected: a root whose `include` lies past
    /// the budget is not found.
    #[test]
    fn test_discover_include_roots_within_respects_a_custom_byte_cap() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("txns.beancount");
        fs::write(&target, "\n").expect("write target");
        let root = dir.path().join("root.beancount");
        let mut body = ";".repeat(4096);
        body.push_str("include \"txns.beancount\"\n");
        fs::write(&root, &body).expect("write root");

        let small = RootScanLimits::default()
            .with_max_bytes(1024)
            .expect("valid");
        let found = discover_include_roots_within(&target, dir.path(), small);
        assert!(found.candidates.is_empty() && found.truncated, "{found:?}");

        let enough = RootScanLimits::default()
            .with_max_bytes(8192)
            .expect("valid");
        let found = discover_include_roots_within(&target, dir.path(), enough);
        assert_eq!(found.candidates, vec![root]);
    }

    /// Zero and values above the upper bounds are refused; the bounds
    /// themselves are accepted.
    #[test]
    fn test_root_scan_limits_validate_their_range() {
        let d = RootScanLimits::default();
        assert_eq!(d.max_files(), MAX_SCANNED_FILES);
        assert_eq!(d.max_bytes(), MAX_SCANNED_BYTES);
        assert!(d.with_max_files(0).is_err());
        assert!(d.with_max_bytes(0).is_err());
        let files_max = RootScanLimits::FILES_UPPER_BOUND as u64;
        assert!(d.with_max_files(files_max).is_ok());
        assert!(d.with_max_files(files_max + 1).is_err());
        assert!(d.with_max_bytes(RootScanLimits::BYTES_UPPER_BOUND).is_ok());
        let err = d
            .with_max_bytes(RootScanLimits::BYTES_UPPER_BOUND + 1)
            .expect_err("above the bound");
        assert_eq!(err.name, "max_bytes");
    }

    /// The byte budget stops a scan inside a file and is reported.
    #[test]
    fn test_declares_an_include_respects_the_byte_budget() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path().join("root.beancount");
        let mut body = ";".repeat(1000);
        body.push_str("include \"x.beancount\"\n");
        fs::write(&root, &body).expect("write root");

        let mut budget = 500;
        assert!(
            !declares_an_include(&root, &mut budget),
            "read past the budget"
        );
        assert_eq!(budget, 0);
        let mut budget = MAX_SCANNED_BYTES;
        assert!(declares_an_include(&root, &mut budget));
        assert!(
            budget < MAX_SCANNED_BYTES,
            "reads are charged to the budget"
        );
    }
}
