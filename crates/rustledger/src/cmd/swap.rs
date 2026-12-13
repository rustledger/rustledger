//! Writing a verified plan: new files alongside the originals, a backup, and
//! one commit point. Shared by `rledger split` / `merge` (`restructure`) and
//! `rledger settle`, which replaces existing files only (every write is one
//! of the plan's originals): a rename that fails part way restores the
//! originals already replaced, so no run leaves a ledger half
//! written.
//!
//! Backups only when git cannot restore the originals (decision 60): when
//! every original's bytes are exactly its blob in `HEAD` and in the index
//! (compared by content with read-only plumbing, never `git status`; see
//! `git_undo`), no backup is written and [`Applied::git_undo`] says how to
//! undo with `git -C <repository> checkout`; otherwise the originals are
//! copied into the self-ignoring `.rledger-backup/` first. Either way the
//! write's own rollback restores the originals from the plan's bytes.
//!
//! The originals that will change are copied into a backup directory first.
//! Then every new file is written to a temporary name next to its target.
//! Then the new files are renamed into place, the file that COMMITS the change
//! last: for `split` that is the root, which is the only file that names the
//! new period files, so until it is swapped the old root is still the whole
//! ledger and the new files are inert. For `merge` it is the merged root, which
//! stops naming the included files the moment it lands; only then are those
//! removed. At no point is the ledger on disk half old and half new.
//!
//! After the swap the ledger is loaded again from disk and compared with the
//! original once more. If that fails, the backup is restored. A failure
//! before the commit point changes nothing on disk except the backup, which
//! stays behind (the error says where).
//!
//! The ledger is also loaded once right after the backup is written, before
//! anything else is touched: the backup sits in FILE's directory, and an
//! include pattern that matches it (`years/*` when FILE is in `years/`) would
//! make the backup itself part of the ledger. That is refused, and the fresh
//! backup removed, while the originals are still untouched.
//!
//! Every original is compared with the bytes the plan was made from twice:
//! before the backup is written, and again after the new files are staged,
//! immediately before the first rename, so an edit made while the backup and
//! the temporaries were being written and flushed is not overwritten.

use super::restructure::{Refusal, code};
use anyhow::{Context, Result};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};

/// What to write.
#[derive(Debug)]
pub struct Plan {
    /// Files to write, with their new content. The commit file may replace an
    /// existing file; every other write must create a new one.
    pub writes: Vec<(PathBuf, String)>,
    /// The write that makes the new layout live. Renamed into place last.
    pub commit: PathBuf,
    /// Files to delete once the commit is in place (backed up first).
    pub removes: Vec<PathBuf>,
    /// Directory the backup goes under (`<dir>/.rledger-backup/...`).
    pub backup_base: PathBuf,
    /// Original contents of every file this plan replaces or removes, as read
    /// when the plan was made. The swap refuses to proceed if any has changed
    /// on disk since.
    pub originals: Vec<(PathBuf, Vec<u8>)>,
    /// `split` or `merge`, used in the backup directory's name.
    pub operation: &'static str,
    /// Whose permissions new files get (the file being restructured).
    pub template: PathBuf,
    /// Unix permission bits the commit file may have at most (`merge`: the
    /// bits every merged file allows).
    pub mode_mask: Option<u32>,
    /// What failed when the check after the swap ([`Phase::Swapped`])
    /// fails, for the rollback's message: [`RELOAD_DIFFERS`] for `split`
    /// and `merge`.
    pub check: &'static str,
}

/// [`Plan::check`] of `split` and `merge`, whose check reloads the ledger
/// and compares it with the original.
pub const RELOAD_DIFFERS: &str = "the ledger written to disk did not load the same as before";

/// When `apply` asks for the ledger to be verified.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// The backup exists and nothing else has been touched.
    BackedUp,
    /// The new layout is in place.
    Swapped,
}

/// Whether anything (a file, a directory, or a symlink, dangling or not)
/// occupies `path`. `Path::exists` follows symlinks, so a dangling one reads
/// as free and `rename` would silently replace it.
pub fn occupied(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok()
}

/// Where the backup went.
#[derive(Debug)]
pub struct Applied {
    /// Where the originals were backed up: `None` when the plan replaced and
    /// removed nothing, or when git can restore every original.
    pub backup_dir: Option<PathBuf>,
    /// When git can restore every original (so no backup was written): how
    /// to undo the write, from any directory: `originals are in git (HEAD
    /// <sha>); undo with: git -C <repository> checkout -- <files>`.
    pub git_undo: Option<String>,
    /// Files the plan should have removed and could not, with why.
    pub not_removed: Vec<(PathBuf, std::io::Error)>,
}

/// What [`apply_recording`] did to disk, kept as it goes so a caller can say
/// how far a failing write got (#2721): what it renamed or removed before it
/// stopped — a rollback may have restored them afterwards, which the
/// refusal's code says — and where the originals are.
#[derive(Debug, Default)]
pub struct Touched {
    /// The backup directory from the moment it exists, `None` again if it
    /// was removed.
    pub backup_dir: Option<PathBuf>,
    /// Files renamed into place.
    pub written: Vec<PathBuf>,
    /// Files removed.
    pub removed: Vec<PathBuf>,
    /// Files the plan should have removed and could not, with why.
    pub not_removed: Vec<(PathBuf, std::io::Error)>,
}

/// Return a [`Refusal`] with a stable code (as `restructure`'s `refuse!`).
macro_rules! refuse {
    ($code:expr, $($arg:tt)+) => {
        return Err(anyhow::Error::new(Refusal::new($code, format!($($arg)+))))
    };
}

/// Refuse a plan whose preconditions no longer hold, before touching anything.
///
/// A write may replace an existing file only when it is the commit file or
/// one of the [`Plan::originals`] (whose bytes are backed up first); any
/// other write must create a new file.
pub fn preflight(plan: &Plan) -> Result<()> {
    for (path, _) in &plan.writes {
        if path != &plan.commit && !is_original(plan, path) && occupied(path) {
            refuse!(
                code::TARGET_EXISTS,
                "{} already exists; refusing to overwrite it (move it away or choose another --dir)",
                path.display()
            );
        }
    }
    unchanged(plan)
}

/// Whether `path` is one of the plan's originals.
fn is_original(plan: &Plan, path: &Path) -> bool {
    plan.originals.iter().any(|(p, _)| p == path)
}

/// Refuse if any original no longer has the content the plan was made from:
/// the BLAKE3 hash of the file on disk against that of the plan's bytes.
fn unchanged(plan: &Plan) -> Result<()> {
    for (path, original) in &plan.originals {
        let now = fs::read(path).with_context(|| format!("failed to read {}", path.display()))?;
        if blake3::hash(&now) != blake3::hash(original) {
            refuse!(
                code::CHANGED_ON_DISK,
                "{} changed on disk while the plan was being checked; nothing was written",
                path.display()
            );
        }
    }
    Ok(())
}

/// Apply `plan`. `verify` reloads the ledger from disk and fails if it no
/// longer matches the original: once with the backup written and nothing else
/// touched ([`Phase::BackedUp`]; a failure removes the backup and changes
/// nothing), and once after the swap ([`Phase::Swapped`]; a failure restores
/// the backup).
#[cfg(test)]
pub fn apply(plan: &Plan, verify: impl FnMut(Phase) -> Result<()>) -> Result<Applied> {
    apply_recording(plan, &mut Touched::default(), verify)
}

/// Replace existing files, all or nothing: each `(path, bytes it must still
/// hold, new text)`. Every original is backed up under `backup_base`, every
/// new text staged beside its file, every original re-checked by content
/// hash, then all are renamed into place; a failing rename, or a failing
/// `verify` (called as for [`apply_recording`]), restores every original
/// already replaced. Used by `rledger settle`; `check` says what failed
/// when `verify` fails after the swap ([`Plan::check`]).
///
/// # Errors
///
/// When a file changed since it was read, a write fails (nothing is changed
/// then), or `verify` fails (the originals are restored then).
pub fn replace_files(
    files: Vec<(PathBuf, Vec<u8>, String)>,
    backup_base: PathBuf,
    operation: &'static str,
    check: &'static str,
    verify: impl FnMut(Phase) -> Result<()>,
) -> Result<Applied> {
    let Some(commit) = files.last().map(|(p, _, _)| p.clone()) else {
        return Ok(Applied {
            backup_dir: None,
            git_undo: None,
            not_removed: Vec::new(),
        });
    };
    let mut writes = Vec::with_capacity(files.len());
    let mut originals = Vec::with_capacity(files.len());
    for (path, original, new) in files {
        writes.push((path.clone(), new));
        originals.push((path, original));
    }
    let plan = Plan {
        writes,
        template: commit.clone(),
        commit,
        removes: Vec::new(),
        backup_base,
        originals,
        operation,
        mode_mask: None,
        check,
    };
    apply_recording(&plan, &mut Touched::default(), verify)
}

/// `apply`, also recording what the run did in `touched` as it goes — where
/// the backup is and which files it renamed or removed — so a caller can say
/// how far a failing write got even when `apply` rolls it back (#2721).
pub fn apply_recording(
    plan: &Plan,
    touched: &mut Touched,
    mut verify: impl FnMut(Phase) -> Result<()>,
) -> Result<Applied> {
    preflight(plan)?;
    // Each original's permissions, for a rollback with or without a backup.
    let metas: Metas = plan
        .originals
        .iter()
        .filter_map(|(p, _)| fs::metadata(p).ok().map(|m| (p.clone(), m)))
        .collect();
    // Decision 60: no backup when git can restore every original.
    let git_undo = if plan.originals.is_empty() {
        None
    } else {
        git_undo(plan)
    };
    let backup_dir = if plan.originals.is_empty() || git_undo.is_some() {
        None
    } else {
        Some(make_backup(plan).context("nothing was changed")?)
    };
    touched.backup_dir.clone_from(&backup_dir);
    let backup_note = backup_dir.as_ref().map_or_else(String::new, |d| {
        format!("; a backup copy is in {}", d.display())
    });
    if let Some(dir) = &backup_dir
        && let Err(e) = verify(Phase::BackedUp)
    {
        let removed = if remove_backup(dir) {
            touched.backup_dir = None;
            "was removed".to_string()
        } else {
            format!("could not be removed; delete {} by hand", dir.display())
        };
        return Err(e.context(Refusal::new(
            code::BACKUP_INCLUDED,
            format!(
                "nothing was changed: with the backup in {} the ledger no longer loads as \
                 before (an include pattern that matches the backup is the usual cause), \
                 so the backup {removed}",
                dir.display()
            ),
        )));
    }

    let mut created_dirs: Vec<PathBuf> = Vec::new();
    let mut temps: Vec<(PathBuf, PathBuf)> = Vec::new();
    let staged = stage(plan, &mut created_dirs, &mut temps).and_then(|()| {
        // Last look before the first rename: an original edited while the
        // backup and temporaries were written must not be overwritten.
        fault(&Fault::BeforeRename)?;
        unchanged(plan)
    });
    if let Err(e) = staged {
        cleanup(&temps, &[], &created_dirs);
        return Err(e.context(format!("nothing was changed{backup_note}")));
    }

    // Rename: new files first, the commit file last.
    let mut placed: Vec<PathBuf> = Vec::new();
    let mut order: Vec<&(PathBuf, PathBuf)> =
        temps.iter().filter(|(_, t)| t != &plan.commit).collect();
    order.extend(temps.iter().filter(|(_, t)| t == &plan.commit));
    for (tmp, target) in order {
        let renamed = fault(&Fault::Rename(target))
            .and_then(|()| fs::rename(tmp, target).map_err(anyhow::Error::new));
        if let Err(e) = renamed {
            let committed = placed.contains(&plan.commit);
            if !committed {
                // Undo the renames already done: an original that was
                // replaced comes back from the backup, a new file goes.
                let undone = undo_placed(plan, &metas, &placed);
                cleanup(&temps, &[], &created_dirs);
                touched.written.clear();
                let e = e.context(format!(
                    "failed to move {} into place; nothing was changed",
                    target.display()
                ));
                return Err(match undone {
                    Ok(()) => e,
                    Err(r) => e.context(Refusal::new(
                        code::RESTORE_FAILED,
                        format!(
                            "failed to move {} into place, and restoring the files already replaced failed too ({r:#}){backup_note}",
                            target.display()
                        ),
                    )),
                });
            }
            // Unreachable in practice: the commit is renamed last.
            return Err(e.context(format!("failed to move {} into place", target.display())));
        }
        placed.push(target.clone());
        touched.written.push(target.clone());
    }

    for path in &plan.removes {
        match fs::remove_file(path) {
            Ok(()) => touched.removed.push(path.clone()),
            Err(e) => touched.not_removed.push((path.clone(), e)),
        }
    }

    if let Err(e) = verify(Phase::Swapped) {
        let restored = restore(plan, &metas, &placed, &created_dirs);
        let (code, how) = match restored {
            Ok(()) => (
                code::WRITE_ROLLED_BACK,
                if plan.originals.is_empty() {
                    "nothing original was replaced and the output file was removed".to_string()
                } else {
                    "the original files were restored".to_string()
                },
            ),
            Err(r) => (
                code::RESTORE_FAILED,
                format!("restoring failed too ({r:#}){backup_note}"),
            ),
        };
        return Err(e.context(Refusal::new(code, format!("{}; {how}", plan.check))));
    }

    if !touched.not_removed.is_empty() {
        // A notice, not a write to stderr: `ag-rledger` captures it into its
        // envelope (#2566, #2633); `rledger` prints it as before.
        let listed: Vec<String> = touched
            .not_removed
            .iter()
            .map(|(path, e)| format!("{}: {e}", path.display()))
            .collect();
        rustledger_plugin::notice::emit_warning(
            code::FILES_NOT_REMOVED,
            &format!(
                "could not remove {} file(s) that are no longer included:\n  {}",
                listed.len(),
                listed.join("\n  ")
            ),
        );
    }
    Ok(Applied {
        backup_dir,
        git_undo,
        not_removed: std::mem::take(&mut touched.not_removed),
    })
}

fn stage(
    plan: &Plan,
    created_dirs: &mut Vec<PathBuf>,
    temps: &mut Vec<(PathBuf, PathBuf)>,
) -> Result<()> {
    for (target, content) in &plan.writes {
        let parent = target
            .parent()
            .with_context(|| format!("{} has no parent directory", target.display()))?;
        create_dirs(parent, created_dirs)?;
        let name = target
            .file_name()
            .with_context(|| format!("{} has no file name", target.display()))?
            .to_string_lossy();
        let tmp = parent.join(format!(".{name}.rledger-tmp-{}", unique_suffix()));
        let mut f = create_private(&tmp)?;
        temps.push((tmp.clone(), target.clone()));
        fault(&Fault::Write(&tmp))?;
        f.write_all(content.as_bytes())
            .with_context(|| format!("failed to write {}", tmp.display()))?;
        // Keep the permissions of the file being replaced, and give new files
        // those of the file being restructured: a ledger kept at 0600 must not reappear as
        // world-readable period files.
        let template = if target.exists() {
            target
        } else {
            &plan.template
        };
        if let Ok(meta) = fs::metadata(template) {
            let mask = if target == &plan.commit {
                plan.mode_mask
            } else {
                None
            };
            copy_access(&tmp, &meta, mask)?;
        }
        f.sync_all()
            .with_context(|| format!("failed to flush {}", tmp.display()))?;
    }
    Ok(())
}

fn create_dirs(dir: &Path, created: &mut Vec<PathBuf>) -> Result<()> {
    let mut missing = Vec::new();
    let mut cur = Some(dir);
    while let Some(d) = cur {
        if d.as_os_str().is_empty() || d.exists() {
            break;
        }
        missing.push(d.to_path_buf());
        cur = d.parent();
    }
    for d in missing.into_iter().rev() {
        fs::create_dir(&d).with_context(|| format!("failed to create {}", d.display()))?;
        created.push(d);
    }
    Ok(())
}

/// Remove temporaries, files already placed (new ones only — the commit file
/// is never placed before everything else succeeded), and directories created.
fn cleanup(temps: &[(PathBuf, PathBuf)], placed: &[PathBuf], created_dirs: &[PathBuf]) {
    for (tmp, _) in temps {
        let _ = fs::remove_file(tmp);
    }
    for p in placed {
        let _ = fs::remove_file(p);
    }
    for d in created_dirs.iter().rev() {
        let _ = fs::remove_dir(d);
    }
}

/// Each original's metadata as it was before anything was written, so a
/// rollback restores its permissions whether or not there is a backup.
type Metas = Vec<(PathBuf, fs::Metadata)>;

fn restore(plan: &Plan, metas: &Metas, placed: &[PathBuf], created: &[PathBuf]) -> Result<()> {
    for (path, _) in &plan.originals {
        restore_one(plan, metas, path)?;
    }
    let originals: Vec<&PathBuf> = plan.originals.iter().map(|(p, _)| p).collect();
    for p in placed {
        if !originals.contains(&p) {
            let _ = fs::remove_file(p);
        }
    }
    for d in created.iter().rev() {
        let _ = fs::remove_dir(d);
    }
    Ok(())
}

/// Undo the renames done before one failed: each placed original is
/// restored, each placed new file removed. Created directories are left to
/// `cleanup`.
fn undo_placed(plan: &Plan, metas: &Metas, placed: &[PathBuf]) -> Result<()> {
    let mut first_error = None;
    for p in placed.iter().rev() {
        if is_original(plan, p) {
            if let Err(e) = restore_one(plan, metas, p) {
                first_error.get_or_insert(e);
            }
        } else {
            let _ = fs::remove_file(p);
        }
    }
    first_error.map_or(Ok(()), Err)
}

/// Put original `path` back in place, atomically, with its permissions: its
/// bytes from the plan (the ones every original was checked against, and
/// the ones any backup holds), its metadata from before the write.
fn restore_one(plan: &Plan, metas: &Metas, path: &Path) -> Result<()> {
    let bytes = plan
        .originals
        .iter()
        .find(|(p, _)| p == path)
        .map(|(_, b)| b)
        .with_context(|| format!("failed to restore {}: not an original", path.display()))?;
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let tmp = path.with_file_name(format!(".{name}.rledger-restore-{}", unique_suffix()));
    let mut f = create_private(&tmp)?;
    f.write_all(bytes)
        .and_then(|()| f.sync_all())
        .with_context(|| format!("failed to restore {}", path.display()))?;
    // The original's group and mode; a plain copy would take the process's
    // group.
    if let Some((_, meta)) = metas.iter().find(|(p, _)| p == path) {
        copy_access(&tmp, meta, None)?;
    }
    fault(&Fault::Restore(path))?;
    fs::rename(&tmp, path).with_context(|| format!("failed to restore {}", path.display()))
}

/// The git program [`git_undo`] runs: `git`, or what a test installed.
fn git_program() -> std::ffi::OsString {
    #[cfg(test)]
    if let Some(program) = GIT_PROGRAM.with(|g| g.borrow().clone()) {
        return program;
    }
    "git".into()
}

#[cfg(test)]
thread_local! {
    static GIT_PROGRAM: std::cell::RefCell<Option<std::ffi::OsString>> =
        const { std::cell::RefCell::new(None) };
}

/// Run the swaps on this thread with `program` as git (a path that does not
/// exist stands for git missing from `PATH`) until the guard drops.
#[cfg(test)]
pub(crate) fn use_git(program: impl Into<std::ffi::OsString>) -> impl Drop {
    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            GIT_PROGRAM.with(|g| g.borrow_mut().take());
        }
    }
    GIT_PROGRAM.with(|g| *g.borrow_mut() = Some(program.into()));
    Guard
}

/// A path as a shell word: quoted when it holds anything but plain path
/// characters.
fn shell_word(path: &Path) -> String {
    let s = path.to_string_lossy();
    if !s.is_empty()
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || "/._-+:@,".contains(c))
        && !s.starts_with('-')
    {
        s.into_owned()
    } else {
        format!("'{}'", s.replace('\'', r"'\''"))
    }
}

/// When git can restore every original (decision 60): each one is tracked
/// in one repository, with no index flag, and its bytes are exactly its blob
/// in `HEAD`, which is also its blob in the index. Returns the line telling
/// how to undo the write, or `None` when any original is untracked, flagged,
/// staged or different, there is no repository, or git cannot run; a backup
/// is needed then.
///
/// Decided by content, never by `git status`: `status` trusts the
/// `assume-unchanged` and `skip-worktree` index flags, which hide a local
/// edit (git then cannot restore it), and it runs programs the repository's
/// config names (`core.fsmonitor`, clean filters), so a ledger directory
/// someone else made could run them. Only plumbing that reads the index and
/// objects runs here, with `core.fsmonitor` off and pathspecs literal:
/// `rev-parse --show-toplevel`; per original `ls-files -s -v` (its index
/// entry: tag `H`, stage 0), `rev-parse HEAD:<path>` (the same object) and
/// `cat-file blob HEAD:<path>` (no filters), compared byte for byte with the
/// plan's original.
///
/// The undo names the repository and paths relative to its root (`git -C
/// <root> checkout -- <paths>`), and files the plan creates by absolute
/// path, so it works pasted from any directory.
fn git_undo(plan: &Plan) -> Option<String> {
    use std::ffi::{OsStr, OsString};
    let program = git_program();
    let run = |dir: &Path, args: &[&OsStr]| -> Option<Vec<u8>> {
        std::process::Command::new(&program)
            .arg("--literal-pathspecs")
            .arg("-C")
            .arg(dir)
            .args(["-c", "core.fsmonitor=false"])
            .args(args)
            .stdin(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| o.stdout)
    };
    let text = |out: Vec<u8>| {
        String::from_utf8(out)
            .ok()
            .map(|s| s.trim_end_matches(['\n', '\r']).to_string())
    };
    let os = OsStr::new;
    let toplevel = text(run(
        &plan.backup_base,
        &[os("rev-parse"), os("--show-toplevel")],
    )?)?;
    let root = fs::canonicalize(&toplevel).ok()?;
    let mut rels = Vec::with_capacity(plan.originals.len());
    for (path, original) in &plan.originals {
        let rel = fs::canonicalize(path)
            .ok()?
            .strip_prefix(&root)
            .ok()?
            .to_path_buf();
        // Its index entry: `<tag> <mode> <object> <stage>\t<path>`, one
        // line. Tag `H` is a plain tracked file; `S` (skip-worktree), a
        // lowercase tag (assume-unchanged) or a conflict stage fail.
        let entry = text(run(
            &root,
            &[
                os("ls-files"),
                os("-s"),
                os("-v"),
                os("--"),
                rel.as_os_str(),
            ],
        )?)?;
        let mut lines = entry.lines();
        let (line, None) = (lines.next()?, lines.next()) else {
            return None;
        };
        let (fields, _) = line.split_once('\t')?;
        let ["H", _mode, index_object, "0"] = fields.split(' ').collect::<Vec<_>>()[..] else {
            return None;
        };
        // `HEAD:<path>` takes the path from the root, with `/`.
        let mut spec = OsString::from("HEAD:");
        spec.push(rel.to_string_lossy().replace('\\', "/"));
        let head_object = text(run(
            &root,
            &[os("rev-parse"), os("--verify"), os("--quiet"), &spec],
        )?)?;
        if head_object != index_object {
            return None;
        }
        if run(&root, &[os("cat-file"), os("blob"), &spec])? != *original {
            return None;
        }
        rels.push(rel);
    }
    let head = text(run(&root, &[os("rev-parse"), os("--short"), os("HEAD")])?)?;
    let files: Vec<String> = rels.iter().map(|r| shell_word(r)).collect();
    // `git checkout` reads its paths as pathspecs: literal when a name
    // holds a pattern character.
    let literal = rels.iter().any(|r| {
        let s = r.to_string_lossy();
        s.starts_with(':') || s.contains(['*', '?', '[', '\\'])
    });
    let created: Vec<String> = plan
        .writes
        .iter()
        .map(|(p, _)| p)
        .filter(|p| !is_original(plan, p))
        .map(|p| shell_word(&std::path::absolute(p).unwrap_or_else(|_| p.clone())))
        .collect();
    let mut undo = format!(
        "originals are in git (HEAD {head}); undo with: git{} -C {} checkout -- {}",
        if literal { " --literal-pathspecs" } else { "" },
        shell_word(&root),
        files.join(" ")
    );
    if !created.is_empty() {
        undo.push_str(&format!(" && rm -- {}", created.join(" ")));
    }
    Some(undo)
}

/// Copy every file the plan replaces or removes into a fresh backup
/// directory, with a manifest saying where each came from and which files the
/// plan creates.
fn make_backup(plan: &Plan) -> Result<PathBuf> {
    let stamp = jiff::Timestamp::now()
        .strftime("%Y%m%dT%H%M%SZ")
        .to_string();
    let root = plan.backup_base.join(BACKUP_ROOT);
    create_private_dirs(&root)?;
    ignore_itself(&root)?;
    // Claim a directory no other run is using. Creating it is the claim: a
    // check-then-create would let two runs started in the same second share
    // one directory, and the second's manifest would replace the first's.
    let mut n = 0;
    let dir = loop {
        let dir = root.join(if n == 0 {
            format!("{stamp}-{}", plan.operation)
        } else {
            format!("{stamp}-{}-{n}", plan.operation)
        });
        n += 1;
        fault(&Fault::ClaimBackup(&dir))?;
        match create_private_dir(&dir) {
            Ok(()) => break dir,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => {
                return Err(
                    anyhow::Error::new(e).context(format!("failed to create {}", dir.display()))
                );
            }
        }
    };
    // From here the directory is this run's alone; a failure removes it so a
    // half-written backup without a manifest is not left behind.
    match fill_backup(plan, &dir, &stamp) {
        Ok(()) => Ok(dir),
        Err(e) => {
            remove_backup(&dir);
            Err(e)
        }
    }
}

fn fill_backup(plan: &Plan, dir: &Path, stamp: &str) -> Result<()> {
    let mut manifest = format!(
        "# rledger {} backup, {stamp}\n# To undo: copy each file below back to its original path,\n# and delete the files listed as created.\n",
        plan.operation
    );
    for (path, original) in &plan.originals {
        let rel = backup_rel(&plan.backup_base, path);
        let dest = dir.join(&rel);
        if let Some(parent) = dest.parent() {
            create_private_dirs(parent)?;
        }
        let mut f = create_private(&dest)?;
        fault(&Fault::Backup(&dest))?;
        f.write_all(original)
            .with_context(|| format!("failed to back up {}", path.display()))?;
        // The copy is as private as the original: a ledger kept at 0600 must
        // not sit world-readable in the backup (and `restore` copies these
        // permissions back).
        if let Ok(meta) = fs::metadata(path) {
            copy_access(&dest, &meta, None)?;
        }
        f.sync_all()
            .with_context(|| format!("failed to back up {}", path.display()))?;
        manifest.push_str(&format!("saved\t{}\t{}\n", path.display(), rel.display()));
    }
    for (path, _) in &plan.writes {
        if !plan.originals.iter().any(|(p, _)| p == path) {
            manifest.push_str(&format!("created\t{}\n", path.display()));
        }
    }
    fs::write(dir.join("manifest.txt"), manifest)
        .with_context(|| format!("failed to write the backup manifest in {}", dir.display()))?;
    Ok(())
}

/// The directory backups go in, under the ledger's directory.
pub const BACKUP_ROOT: &str = ".rledger-backup";

/// What the backup root's own `.gitignore` holds: everything, itself
/// included, so the backups never show up in the ledger's git repository
/// as untracked files.
pub const BACKUP_GITIGNORE: &str = "*\n";

/// Make the backup root ignore itself in git: a `.gitignore` holding `*`,
/// written only when the root has none (one the user wrote is kept).
fn ignore_itself(root: &Path) -> Result<()> {
    let path = root.join(".gitignore");
    match fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
    {
        Ok(mut f) => f
            .write_all(BACKUP_GITIGNORE.as_bytes())
            .with_context(|| format!("failed to write {}", path.display())),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(()),
        Err(e) => {
            Err(anyhow::Error::new(e).context(format!("failed to create {}", path.display())))
        }
    }
}

/// Remove a backup directory this run created, and the backup root too if
/// that leaves nothing in it but its own `.gitignore`. Returns whether the
/// backup directory is gone.
fn remove_backup(dir: &Path) -> bool {
    let gone = fs::remove_dir_all(dir).is_ok();
    if let Some(root) = dir.parent() {
        let ignore = root.join(".gitignore");
        let only_ignore = fs::read_dir(root).is_ok_and(|entries| {
            entries
                .map(|e| e.map(|e| e.file_name()))
                .collect::<Result<Vec<_>, _>>()
                .is_ok_and(|names| names == [std::ffi::OsString::from(".gitignore")])
        });
        if only_ignore && fs::read(&ignore).is_ok_and(|b| b == BACKUP_GITIGNORE.as_bytes()) {
            let _ = fs::remove_file(&ignore);
        }
        let _ = fs::remove_dir(root);
    }
    gone
}

/// Where `path` is kept inside a backup: its path relative to `base`, or,
/// for a file outside `base`, its absolute path under `_outside/`, with
/// `.bak` appended. The suffix matters: the backup sits inside the ledger's
/// directory, and a root that includes a glob such as `*/*.beancount` must not
/// pick the backup copies up as part of the ledger.
fn backup_rel(base: &Path, path: &Path) -> PathBuf {
    let mut out = if let Ok(rel) = path.strip_prefix(base) {
        rel.to_path_buf()
    } else {
        let mut out = PathBuf::from("_outside");
        for c in path.components() {
            if let std::path::Component::Normal(s) = c {
                out.push(s);
            }
        }
        out
    };
    let mut name = out.file_name().unwrap_or_default().to_os_string();
    name.push(".bak");
    out.set_file_name(name);
    out
}

/// Create a file only its owner can read; its final permissions are set once
/// written. A file created with the default umask would expose a private
/// ledger for as long as it takes to write it.
fn create_private(path: &Path) -> Result<fs::File> {
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    opts.open(path)
        .with_context(|| format!("failed to create {}", path.display()))
}

/// `create_dir_all`, owner-only for the directories it creates.
fn create_private_dirs(dir: &Path) -> Result<()> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(dir)
        .with_context(|| format!("failed to create {}", dir.display()))
}

/// Create one directory, owner-only; fails if it exists.
fn create_private_dir(dir: &Path) -> std::io::Result<()> {
    #[cfg_attr(not(unix), allow(unused_mut))] // only Unix sets a mode
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(dir)
}

/// Points where tests inject a failure (an I/O error, or a panic standing in
/// for the process being killed) or a concurrent change.
#[derive(Debug)]
#[cfg_attr(not(test), allow(dead_code))] // read only by the tests' hooks
pub enum Fault<'a> {
    /// About to create this backup directory.
    ClaimBackup(&'a Path),
    /// About to write this backup copy.
    Backup(&'a Path),
    /// About to write the content of this temporary.
    Write(&'a Path),
    /// Everything staged; about to rename the first file into place.
    BeforeRename,
    /// About to rename the staged file for this target into place.
    Rename(&'a Path),
    /// About to rename this restored original into place.
    Restore(&'a Path),
}

#[cfg(test)]
type FaultHook = Box<dyn FnMut(&Fault<'_>) -> Result<()>>;

#[cfg(test)]
thread_local! {
    static FAULT: std::cell::RefCell<Option<FaultHook>> = std::cell::RefCell::new(None);
}

/// Install `hook` for the swaps run on this thread until the guard drops.
#[cfg(test)]
pub(crate) fn inject(hook: impl FnMut(&Fault<'_>) -> Result<()> + 'static) -> impl Drop {
    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            FAULT.with(|f| f.borrow_mut().take());
        }
    }
    FAULT.with(|f| *f.borrow_mut() = Some(Box::new(hook)));
    Guard
}

#[cfg(test)]
fn fault(point: &Fault<'_>) -> Result<()> {
    FAULT.with(|f| match f.borrow_mut().as_mut() {
        Some(hook) => hook(point),
        None => Ok(()),
    })
}

#[cfg(not(test))]
#[allow(clippy::unnecessary_wraps)]
#[inline]
const fn fault(_: &Fault<'_>) -> Result<()> {
    Ok(())
}

/// A suffix no other run (and no earlier crashed run with a reused pid) is
/// using: the pid, the time, and a per-process counter.
fn unique_suffix() -> String {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let n = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    format!("{}-{nanos}-{n}", std::process::id())
}

/// Give `path` the group and permission bits of `template`, narrowed by
/// `mask`. A new file belongs to the process's group, which may be shared
/// more widely than the original's: the group is copied where the user may
/// set it, and where not, group access is dropped rather than handed to a
/// different group.
fn copy_access(path: &Path, template: &fs::Metadata, mask: Option<u32>) -> Result<()> {
    #[cfg_attr(not(unix), allow(unused_mut))] // only Unix narrows the mode
    let mut perms = template.permissions();
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let mut mode = perms.mode() & mask.unwrap_or(0o7777);
        let regrouped = std::os::unix::fs::chown(path, None, Some(template.gid())).is_ok()
            || fs::metadata(path).is_ok_and(|m| m.gid() == template.gid());
        if !regrouped {
            mode &= !0o070;
        }
        perms.set_mode(mode);
    }
    #[cfg(not(unix))]
    let _ = mask;
    fs::set_permissions(path, perms)
        .with_context(|| format!("failed to set permissions on {}", path.display()))
}
