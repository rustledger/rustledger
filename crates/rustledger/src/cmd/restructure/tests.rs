use super::equivalence::{self, Fingerprint};
use super::overlay::OverlayFs;
use super::segment::segment;
use super::split::{Period, plan};
use super::{merge, split, swap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn tmp() -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix("rl-restructure-")
        .tempdir()
        .expect("tempdir")
}

fn write(dir: &Path, name: &str, text: &str) -> PathBuf {
    let p = dir.join(name);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(&p, text).unwrap();
    p.canonicalize().unwrap()
}

fn fingerprint(root: &Path) -> Fingerprint {
    equivalence::load(root, OverlayFs::disk()).unwrap().0
}

fn split_args(file: &Path, by: Period) -> split::Args {
    split::Args {
        file: Some(file.to_path_buf()),
        by,
        dir: None,
        ledger: None,
        dry_run: false,
    }
}

fn merge_args(file: &Path) -> merge::Args {
    merge::Args {
        file: Some(file.to_path_buf()),
        output: None,
        keep_included: false,
        ledger: None,
        dry_run: false,
    }
}

/// Run split; returns (exit code, stdout, stderr).
fn run_split(args: &split::Args) -> (ExitCode, String, String) {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = split::run_with_writer(args, &mut out, &mut err).unwrap();
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn run_merge(args: &merge::Args) -> (ExitCode, String, String) {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = merge::run_with_writer(args, &mut out, &mut err).unwrap();
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

/// Every file under `dir` (recursively) with its bytes, excluding backups.
fn snapshot(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else {
                out.push((p.clone(), fs::read(&p).unwrap()));
            }
        }
    }
    out.sort();
    out
}

const LEDGER: &str = r#"; My ledger
; kept as the file header

option "title" "Test"
option "operating_currency" "USD"
plugin "beancount.plugins.auto_accounts"

2023-01-01 open Assets:Bank USD
2023-01-01 open Assets:Broker USD,STOCK "FIFO"
2023-01-01 open Income:Salary USD
2023-01-01 open Expenses:Food USD

; January pay
2023-01-31 * "Employer" "Pay"
  Assets:Bank      1000 USD
  Income:Salary   -1000 USD

2023-06-01 * "Buy" #invest
  Assets:Broker    10 STOCK {10 USD}
  Assets:Bank    -100 USD

2023-12-31 balance Assets:Bank  900 USD

; ---- 2024 ----
; The first lunch of the year
2024-01-02 * "Lunch"  ; trailing note
  Expenses:Food     12 USD
  Assets:Bank      -12 USD

2024-03-01 * "Sell"
  Assets:Broker    -5 STOCK {} @ 20 USD
  Assets:Bank     100 USD
  Income:Salary  -50 USD

; end of file
"#;

#[test]
fn split_by_year_round_trips_through_merge() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let original = fingerprint(&file);

    let (code, out, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "stdout: {out}\nstderr: {err}");
    assert!(out.contains("Equivalence check passed"), "{out}");

    let y2023 = fs::read_to_string(dir.path().join("ledger/2023.beancount")).unwrap();
    let y2024 = fs::read_to_string(dir.path().join("ledger/2024.beancount")).unwrap();
    let root = fs::read_to_string(&file).unwrap();
    assert!(
        y2023.starts_with("2023-01-01 open Assets:Bank USD\n"),
        "{y2023}"
    );
    assert!(!y2023.contains("2024-"), "{y2023}");
    assert!(!y2024.contains("2023-"), "{y2024}");
    assert_eq!(
        root,
        "; My ledger\n; kept as the file header\n\noption \"title\" \"Test\"\n\
         option \"operating_currency\" \"USD\"\n\
         plugin \"beancount.plugins.auto_accounts\"\n\n\
         include \"ledger/2023.beancount\"\ninclude \"ledger/2024.beancount\"\n\n\
         ; end of file\n"
    );
    assert_eq!(fingerprint(&file), original, "split changed the ledger");

    let (code, out, err) = run_merge(&merge_args(&file));
    assert_eq!(code, ExitCode::SUCCESS, "stdout: {out}\nstderr: {err}");
    assert_eq!(fingerprint(&file), original, "merge changed the ledger");
    assert!(!dir.path().join("ledger/2023.beancount").exists());
    assert!(!dir.path().join("ledger/2024.beancount").exists());
    let merged = fs::read_to_string(&file).unwrap();
    assert!(!merged.contains("include"), "{merged}");
    // Every line of the original survives, verbatim, somewhere in the merge.
    for line in LEDGER.lines() {
        assert!(merged.contains(line), "lost line {line:?}:\n{merged}");
    }
}

#[test]
fn split_by_month_names_files_by_month() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let original = fingerprint(&file);
    let (code, out, err) = run_split(&split_args(&file, Period::Month));
    assert_eq!(code, ExitCode::SUCCESS, "stdout: {out}\nstderr: {err}");
    for m in ["2023-01", "2023-06", "2023-12", "2024-01", "2024-03"] {
        assert!(
            dir.path().join(format!("ledger/{m}.beancount")).exists(),
            "missing {m}"
        );
    }
    assert_eq!(fingerprint(&file), original);
}

/// Comments move with the directive they precede, verbatim; the file header
/// and the trailer stay in the root.
#[test]
fn comments_move_with_the_directive_they_precede() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let (code, _, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{err}");
    let y2023 = fs::read_to_string(dir.path().join("ledger/2023.beancount")).unwrap();
    let y2024 = fs::read_to_string(dir.path().join("ledger/2024.beancount")).unwrap();
    assert!(y2023.contains("\n; January pay\n2023-01-31 * \"Employer\" \"Pay\"\n"));
    assert!(y2024.starts_with(
        "; ---- 2024 ----\n; The first lunch of the year\n2024-01-02 * \"Lunch\"  ; trailing note\n"
    ));
    let root = fs::read_to_string(&file).unwrap();
    assert!(root.starts_with("; My ledger\n; kept as the file header\n"));
    assert!(root.ends_with("; end of file\n"));
}

/// The equivalence check compares comments again (#2628).
///
/// It used to drop them, because the parser put a transaction's header-line
/// comment into its first posting's `comments` only when something preceded
/// the transaction, so moving one to the top of a new file changed the field.
/// The parser now attributes comments the same either way: a split whose
/// first transaction of a year carries a header comment AND body comments
/// still passes, and a ledger whose posting comment differs fingerprints
/// differently.
#[test]
fn the_equivalence_check_compares_comments() {
    let dir = tmp();
    let ledger = "2023-01-01 open Assets:Bank USD\n\
                  2023-01-01 open Expenses:Food USD\n\n\
                  2023-05-01 * \"Lunch\"\n  Expenses:Food  10 USD\n  Assets:Bank\n\n\
                  ; first of the year\n\
                  2024-01-02 * \"Lunch\"  ; header note\n  \
                  ; before food\n  Expenses:Food  12 USD\n  \
                  ; before bank\n  Assets:Bank\n  \
                  ; after bank\n";
    let file = write(dir.path(), "ledger.beancount", ledger);
    let original = fingerprint(&file);
    let (code, _, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{err}");
    let y2024 = fs::read_to_string(dir.path().join("ledger/2024.beancount")).unwrap();
    assert!(
        y2024.starts_with("; first of the year\n2024-01-02 * \"Lunch\"  ; header note\n"),
        "{y2024}"
    );
    assert_eq!(fingerprint(&file), original);

    let other = tmp();
    let changed = write(
        other.path(),
        "ledger.beancount",
        &ledger.replace("; before bank", "; before the bank"),
    );
    assert_ne!(fingerprint(&changed), original);
}

#[test]
fn dry_run_writes_nothing() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let before = snapshot(dir.path());
    let mut args = split_args(&file, Period::Year);
    args.dry_run = true;
    let (code, out, _) = run_split(&args);
    assert_eq!(code, ExitCode::SUCCESS);
    assert!(out.contains("create   ledger/2023.beancount") || out.contains("2023.beancount"));
    assert!(out.contains("Dry run: nothing was written."), "{out}");
    assert_eq!(snapshot(dir.path()), before, "dry run touched the disk");

    // And for merge.
    write(
        dir.path(),
        "part.beancount",
        "2020-01-01 open Assets:Cash\n",
    );
    let inc = write(dir.path(), "main.beancount", "include \"part.beancount\"\n");
    let before = snapshot(dir.path());
    let mut m = merge_args(&inc);
    m.dry_run = true;
    let (code, out, err) = run_merge(&m);
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(
        snapshot(dir.path()),
        before,
        "merge dry run touched the disk"
    );
}

#[test]
fn split_backs_up_the_original_and_writes_a_manifest() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let (code, out, _) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS);
    assert!(out.contains("Backup of the original files"), "{out}");
    let backups = backup_dirs(&dir.path().join(".rledger-backup"));
    assert_eq!(backups.len(), 1);
    // The backup root ignores itself, so it never shows up in git.
    assert_eq!(
        fs::read_to_string(dir.path().join(".rledger-backup/.gitignore")).unwrap(),
        "*\n"
    );
    let saved = fs::read_to_string(backups[0].join("ledger.beancount.bak")).unwrap();
    assert_eq!(saved, LEDGER);
    let manifest = fs::read_to_string(backups[0].join("manifest.txt")).unwrap();
    assert!(manifest.contains("saved\t"), "{manifest}");
    assert!(manifest.contains("created\t"), "{manifest}");
    // No temporaries left behind.
    assert!(
        snapshot(dir.path())
            .iter()
            .all(|(p, _)| !p.to_string_lossy().contains("rledger-tmp")),
    );
}

#[test]
fn split_refuses_to_overwrite_an_existing_period_file() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    write(dir.path(), "ledger/2024.beancount", "; mine\n");
    let before = snapshot(dir.path());
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let e = split::run_with_writer(&split_args(&file, Period::Year), &mut out, &mut err)
        .unwrap_err()
        .to_string();
    assert!(e.contains("already exists"), "{e}");
    assert_eq!(snapshot(dir.path()), before);
}

/// A `verify` for `swap::apply` that passes with only the backup written and
/// fails once the new layout is in place.
fn after_swap_fails(phase: swap::Phase) -> anyhow::Result<()> {
    match phase {
        swap::Phase::BackedUp => Ok(()),
        swap::Phase::Swapped => anyhow::bail!("simulated mismatch"),
    }
}

/// The swap restores the originals when the post-write verification fails,
/// and removes what it created.
#[test]
fn failed_verification_restores_the_backup() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", "; original\n");
    let new = dir.path().join("sub/new.beancount");
    let plan = swap::Plan {
        writes: vec![
            (new.clone(), "; new\n".to_string()),
            (file.clone(), "; replaced\n".to_string()),
        ],
        commit: file.clone(),
        removes: Vec::new(),
        backup_base: dir.path().canonicalize().unwrap(),
        originals: vec![(file.clone(), b"; original\n".to_vec())],
        operation: "split",
        template: file.clone(),
        mode_mask: None,
        check: swap::RELOAD_DIFFERS,
    };
    let mut touched = swap::Touched::default();
    let e = swap::apply_recording(&plan, &mut touched, after_swap_fails).unwrap_err();
    assert!(format!("{e:#}").contains("restored"), "{e:#}");
    assert_eq!(fs::read_to_string(&file).unwrap(), "; original\n");
    assert!(!new.exists());
    assert!(!dir.path().join("sub").exists());
    // The rollback does not erase the record of what the run wrote (#2721).
    assert_eq!(touched.written, vec![new, file]);
    assert!(touched.removed.is_empty());
}

/// The check must be able to say "dirty". A split that drops one
/// transaction, and one that moves a same-date lot into another file the way
/// an account split would, are both refused.
#[test]
fn the_check_refuses_a_broken_split() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let before = super::load_before(&file).unwrap();

    // 1. Lose a directive.
    let src = fs::read_to_string(&file).unwrap();
    let seg = segment(&src, &file).unwrap();
    let layout = plan(&seg, Period::Year, &src).unwrap();
    let mut writes: Vec<(PathBuf, String)> = Vec::new();
    let mut includes = Vec::new();
    for (key, (content, _)) in &layout.periods {
        let p = dir.path().join(format!("ledger/{key}.beancount"));
        includes.push(format!("include \"ledger/{key}.beancount\""));
        let content = if key == "2024" {
            content.replace("2024-01-02 * \"Lunch\"", "2024-01-02 * \"Dinner\"")
        } else {
            content.clone()
        };
        writes.push((p, content));
    }
    writes.push((file.clone(), layout.root_text(&includes, "\n")));
    let diff = super::check_planned(&file, &before, &writes, &[]).unwrap();
    assert!(
        diff.as_deref()
            .is_some_and(|d| d.contains("directive stream differs")),
        "{diff:?}"
    );

    // 2. Include the period files in the wrong order relative to an existing
    // include holding a same-date lot: FIFO then sells a different lot.
    let dir = tmp();
    let root = write(
        dir.path(),
        "main.beancount",
        "option \"booking_method\" \"FIFO\"\n\
         include \"accounts.beancount\"\n\
         include \"lots-b.beancount\"\n\
         2024-01-01 * \"Buy A\"\n  Assets:Broker  1 STOCK {10 USD}\n  Assets:Bank\n\
         2024-02-01 * \"Sell\"\n  Assets:Broker  -1 STOCK {} @ 30 USD\n  Assets:Bank  30 USD\n  Income:Gains\n",
    );
    write(
        dir.path(),
        "accounts.beancount",
        "2020-01-01 open Assets:Broker\n2020-01-01 open Assets:Bank\n2020-01-01 open Income:Gains\n",
    );
    write(
        dir.path(),
        "lots-b.beancount",
        "2024-01-01 * \"Buy B\"\n  Assets:Broker  1 STOCK {20 USD}\n  Assets:Bank\n",
    );
    let before = super::load_before(&root).unwrap();
    let src = fs::read_to_string(&root).unwrap();
    // Period include AFTER the existing includes: Buy A now sorts after Buy B.
    let wrong = "option \"booking_method\" \"FIFO\"\n\
                 include \"accounts.beancount\"\n\
                 include \"lots-b.beancount\"\n\
                 include \"main/2024.beancount\"\n";
    let seg = segment(&src, &root).unwrap();
    let layout = plan(&seg, Period::Year, &src).unwrap();
    let period = layout.periods["2024"].0.clone();
    let writes = vec![
        (dir.path().join("main/2024.beancount"), period),
        (root.clone(), wrong.to_string()),
    ];
    let diff = super::check_planned(&root, &before, &writes, &[]).unwrap();
    assert!(diff.is_some(), "a reordered same-date lot must be refused");

    // ... while the real split of the same ledger passes.
    let (code, out, err) = run_split(&split_args(&root, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    let new_root = fs::read_to_string(&root).unwrap();
    let period_at = new_root.find("main/2024.beancount").unwrap();
    let existing_at = new_root.find("accounts.beancount").unwrap();
    assert!(
        period_at < existing_at,
        "period includes must precede existing ones:\n{new_root}"
    );
}

/// A relative `document` path resolves against its file's directory, so
/// moving it into `ledger/` would point it elsewhere: refused, exit 1, nothing
/// written. With `--dir .` the files stay beside the root and it passes.
#[test]
fn relative_document_paths_are_protected() {
    let dir = tmp();
    write(dir.path(), "receipt.pdf", "%PDF");
    let file = write(
        dir.path(),
        "ledger.beancount",
        "2024-01-01 open Assets:Bank\n2024-01-05 document Assets:Bank \"receipt.pdf\"\n",
    );
    let before = snapshot(dir.path());
    let (code, _, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::from(1), "{err}");
    assert!(
        err.contains("document path would resolve differently"),
        "{err}"
    );
    assert!(err.contains("Nothing was written"), "{err}");
    assert_eq!(snapshot(dir.path()), before);

    let mut args = split_args(&file, Period::Year);
    args.dir = Some(dir.path().to_path_buf());
    let (code, out, err) = run_split(&args);
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert!(dir.path().join("2024.beancount").exists());
}

/// A `pushtag`/`pushmeta` span that crosses the year boundary still applies
/// to every directive it covered, and every new file is balanced.
#[test]
fn pushtag_and_pushmeta_spans_survive_a_boundary() {
    let src = "2023-01-01 open Assets:Bank\n\
               2023-01-01 open Expenses:Travel\n\
               \n\
               ; the trip\n\
               pushtag #trip\n\
               pushmeta trip-id: \"paris\"\n\
               2023-12-30 * \"Hotel\"\n  Expenses:Travel  100 USD\n  Assets:Bank\n\
               pushtag #inner\n\
               2023-12-31 * \"Dinner\"\n  Expenses:Travel  50 USD\n  Assets:Bank\n\
               2024-01-02 * \"Flight\"\n  Expenses:Travel  300 USD\n  Assets:Bank\n\
               poptag #inner\n\
               2024-01-03 * \"Taxi\"\n  Expenses:Travel  30 USD\n  Assets:Bank\n\
               popmeta trip-id:\n\
               ; trip over\n\
               poptag #trip\n\
               2024-02-01 * \"Home\"\n  Expenses:Travel  1 USD\n  Assets:Bank\n";
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", src);
    let original = fingerprint(&file);
    let (code, out, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(fingerprint(&file), original);

    let y2023 = fs::read_to_string(dir.path().join("ledger/2023.beancount")).unwrap();
    let y2024 = fs::read_to_string(dir.path().join("ledger/2024.beancount")).unwrap();
    // The original push lines, with their comment, are in the file of the
    // first directive they cover; the pop with its comment in the file of
    // the last.
    assert!(y2023.contains("; the trip\npushtag #trip\n"), "{y2023}");
    assert!(y2024.contains("; trip over\npoptag #trip\n"), "{y2024}");
    // 2023 closes what is still open; 2024 re-opens it.
    assert!(
        y2023
            .trim_end()
            .ends_with("poptag #inner\npopmeta trip-id:\npoptag #trip"),
        "{y2023}"
    );
    assert!(
        y2024.starts_with("pushtag #trip\npushmeta trip-id: \"paris\"\npushtag #inner\n2024-01-02"),
        "{y2024}"
    );
    // Each file parses clean on its own: balanced stacks.
    for (name, text) in [("2023", &y2023), ("2024", &y2024)] {
        let errs = rustledger_parser::parse(text).errors;
        assert!(errs.is_empty(), "{name}: {errs:?}");
    }
}

/// A ledger that already uses includes: they stay in the root, and merge
/// flattens nested includes and globs in loader order.
#[test]
fn existing_includes_and_nested_merge() {
    let dir = tmp();
    let root = write(
        dir.path(),
        "main.beancount",
        "option \"operating_currency\" \"USD\"\n\
         ; accounts live elsewhere\n\
         include \"accounts.beancount\"\n\
         include \"years/*.beancount\"\n\
         2024-06-01 * \"Root txn\"\n  Expenses:Food  1 USD\n  Assets:Bank\n",
    );
    write(
        dir.path(),
        "accounts.beancount",
        "2020-01-01 open Assets:Bank\n2020-01-01 open Expenses:Food\ninclude \"more/nested.beancount\"\n",
    );
    write(
        dir.path(),
        "more/nested.beancount",
        "2020-01-01 open Income:Job\n",
    );
    write(
        dir.path(),
        "years/2021.beancount",
        "2021-01-01 * \"a\"\n  Expenses:Food  2 USD\n  Assets:Bank\n",
    );
    write(
        dir.path(),
        "years/2022.beancount",
        "2022-01-01 * \"b\"\n  Expenses:Food  3 USD\n  Assets:Bank\n",
    );
    let original = fingerprint(&root);

    let (code, out, err) = run_split(&split_args(&root, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    let text = fs::read_to_string(&root).unwrap();
    assert!(text.contains("; accounts live elsewhere\ninclude \"accounts.beancount\""));
    assert_eq!(fingerprint(&root), original);

    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(fingerprint(&root), original);
    let merged = fs::read_to_string(&root).unwrap();
    assert!(!merged.contains("include"), "{merged}");
    assert!(merged.contains("; accounts live elsewhere\n"), "{merged}");
    for gone in [
        "accounts.beancount",
        "more/nested.beancount",
        "years/2021.beancount",
        "main/2024.beancount",
    ] {
        assert!(!dir.path().join(gone).exists(), "{gone} not removed");
    }
}

#[test]
fn merge_output_leaves_the_originals_alone() {
    let dir = tmp();
    let root = write(dir.path(), "main.beancount", "include \"a.beancount\"\n");
    write(dir.path(), "a.beancount", "2020-01-01 open Assets:Bank\n");
    let before = snapshot(dir.path());
    let out_path = dir.path().join("flat.beancount");
    let mut args = merge_args(&root);
    args.output = Some(out_path.clone());
    let (code, out, err) = run_merge(&args);
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    let mut after = snapshot(dir.path());
    after.retain(|(p, _)| {
        p != &out_path.canonicalize().unwrap() && !p.to_string_lossy().contains(".rledger-backup")
    });
    assert_eq!(after, before);
    assert_eq!(fingerprint(&out_path), fingerprint(&root));
}

/// Merging where an included file sets an option the loader ignores there
/// (#2151) would make it take effect: refused.
#[test]
fn merge_refuses_an_option_that_would_start_applying() {
    let dir = tmp();
    let root = write(dir.path(), "main.beancount", "include \"a.beancount\"\n");
    write(
        dir.path(),
        "a.beancount",
        "option \"booking_method\" \"LIFO\"\n2020-01-01 open Assets:Bank\n",
    );
    let before = snapshot(dir.path());
    let (code, _, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::from(1), "{err}");
    assert_eq!(snapshot(dir.path()), before);
}

#[test]
fn org_mode_headings_and_crlf_are_kept() {
    let src = "option \"title\" \"x\"\r\n\r\n* 2023\r\n2023-01-01 open Assets:Bank\r\n\r\n* 2024\r\n2024-01-01 note Assets:Bank \"hi\"\r\n";
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", src);
    let original = fingerprint(&file);
    let (code, out, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(fingerprint(&file), original);
    let y2024 = fs::read_to_string(dir.path().join("ledger/2024.beancount")).unwrap();
    assert!(y2024.contains("* 2024\r\n2024-01-01 note"), "{y2024:?}");
    let root = fs::read_to_string(&file).unwrap();
    assert!(
        root.contains("include \"ledger/2023.beancount\"\r\n"),
        "{root:?}"
    );
}

#[test]
fn parse_errors_are_refused() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", "2024-01-01 open\n");
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let e = split::run_with_writer(&split_args(&file, Period::Year), &mut out, &mut err)
        .unwrap_err()
        .to_string();
    assert!(e.contains("parse error"), "{e}");
}

/// Segmentation is lossless: the pieces concatenate back to the source.
#[test]
fn segmentation_is_lossless() {
    for src in [
        LEDGER,
        "\u{FEFF}; bom\n2024-01-01 open Assets:A\n",
        "2024-01-01 open Assets:A",
        "\n\n; only a comment\n",
        "pushtag #a\n2024-01-01 note Assets:A \"x\"\npoptag #a\n; tail",
    ] {
        let seg = segment(src, Path::new("x")).unwrap();
        let mut joined = seg.leading.clone();
        for i in &seg.items {
            joined.push_str(&i.text);
        }
        joined.push_str(&seg.trailing);
        assert_eq!(joined, src);
    }
}

/// A period file must never be the file being split: `2024.beancount` split
/// by year into its own directory would otherwise be written twice.
#[test]
fn a_period_file_cannot_overwrite_the_split_file() {
    let dir = tmp();
    let file = write(
        dir.path(),
        "2024.beancount",
        "2024-01-01 open Assets:Bank\n2023-01-01 open Assets:Cash\n",
    );
    let before = snapshot(dir.path());
    let mut args = split_args(&file, Period::Year);
    args.dir = Some(dir.path().to_path_buf());
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let e = split::run_with_writer(&args, &mut out, &mut err)
        .unwrap_err()
        .to_string();
    assert!(e.contains("would overwrite the file being split"), "{e}");
    assert_eq!(snapshot(dir.path()), before);
}

/// Merge never deletes a file it does not own: an include reached through a
/// symlink, or one outside FILE's directory, may belong to another ledger.
#[cfg(unix)]
#[test]
fn merge_keeps_symlinked_and_out_of_tree_includes() {
    let dir = tmp();
    let shared = write(
        dir.path(),
        "shared/accounts.beancount",
        "2020-01-01 open Assets:Bank\n",
    );
    let outside = write(
        dir.path(),
        "common.beancount",
        "2020-01-01 open Assets:Cash\n",
    );
    let inside = write(
        dir.path(),
        "ledger/own.beancount",
        "2020-01-01 open Assets:Own\n",
    );
    std::os::unix::fs::symlink(&shared, dir.path().join("ledger/accounts.beancount")).unwrap();
    let root = write(
        dir.path(),
        "ledger/main.beancount",
        "include \"accounts.beancount\"\ninclude \"../common.beancount\"\ninclude \"own.beancount\"\n",
    );
    let original = fingerprint(&root);
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(fingerprint(&root), original);
    assert!(shared.exists(), "the symlink's target was deleted");
    assert!(dir.path().join("ledger/accounts.beancount").exists());
    assert!(outside.exists(), "an out-of-tree include was deleted");
    assert!(
        !inside.exists(),
        "the plain in-tree include should be removed"
    );
    assert!(out.contains("kept"), "{out}");
}

/// A comment on an include's own line survives the merge.
#[test]
fn merge_keeps_the_comment_on_an_include_line() {
    let dir = tmp();
    let root = write(
        dir.path(),
        "main.beancount",
        "include \"a.beancount\" ; NOTE: keep me\n",
    );
    write(dir.path(), "a.beancount", "2020-01-01 open Assets:Bank\n");
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    let merged = fs::read_to_string(&root).unwrap();
    assert!(merged.contains("; NOTE: keep me"), "{merged}");
    assert!(!merged.contains("include"), "{merged}");
}

/// The in-memory preview sees planned files through an include glob written
/// with `./` (the loader keeps it as written), so the split is refused before
/// anything is written rather than after.
#[test]
fn the_preview_sees_planned_files_through_a_dotted_glob() {
    let dir = tmp();
    write(
        dir.path(),
        "sub/other.beancount",
        "2020-01-01 open Assets:Other\n",
    );
    let root = write(
        dir.path(),
        "main.beancount",
        "include \"./sub/*.beancount\"\n2024-01-01 open Assets:Bank\n",
    );
    let before = snapshot(dir.path());
    let mut args = split_args(&root, Period::Year);
    args.dir = Some(dir.path().join("sub"));
    let (code, out, err) = run_split(&args);
    assert_eq!(code, ExitCode::from(1), "{out}{err}");
    assert_eq!(snapshot(dir.path()), before);
}

/// New files, backups and `merge -o` output are as private as the ledger.
#[cfg(unix)]
#[test]
fn permissions_carry_over() {
    use std::os::unix::fs::PermissionsExt;
    let mode = |p: &Path| fs::metadata(p).unwrap().permissions().mode() & 0o777;
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    fs::set_permissions(&file, fs::Permissions::from_mode(0o600)).unwrap();
    let (code, _, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{err}");
    assert_eq!(mode(&dir.path().join("ledger/2023.beancount")), 0o600);
    assert_eq!(mode(&file), 0o600);
    let backup = backup_dirs(&dir.path().join(".rledger-backup"))
        .into_iter()
        .next()
        .unwrap();
    assert_eq!(mode(&backup.join("ledger.beancount.bak")), 0o600);

    let out_path = dir.path().join("flat.beancount");
    let mut args = merge_args(&file);
    args.output = Some(out_path.clone());
    let (code, out, err) = run_merge(&args);
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(mode(&out_path), 0o600);
    // Nothing was replaced, so there is nothing to back up.
    assert!(!out.contains("Backup"), "{out}");
    assert_eq!(backup_dirs(&dir.path().join(".rledger-backup")).len(), 1);
}

/// A file kept because it is reached through a symlink keeps its children
/// too: removing them would leave it with a dangling include. Its children
/// are the files next to the LINK, where every tool resolves them (#2635):
/// `child.beancount` for `link.beancount`, `sub/child.beancount` for
/// `other.beancount`'s `include "sub/real.beancount"`.
#[cfg(unix)]
#[test]
fn merge_keeps_the_children_of_a_kept_file() {
    let dir = tmp();
    write(
        dir.path(),
        "sub/real.beancount",
        "2020-01-01 open Assets:A\ninclude \"child.beancount\"\n",
    );
    write(
        dir.path(),
        "sub/child.beancount",
        "2020-01-01 open Assets:B\n",
    );
    let child = write(dir.path(), "child.beancount", "2020-01-01 open Assets:C\n");
    std::os::unix::fs::symlink(
        dir.path().join("sub/real.beancount"),
        dir.path().join("link.beancount"),
    )
    .unwrap();
    let other = write(
        dir.path(),
        "other.beancount",
        "include \"sub/real.beancount\"\n",
    );
    let other_before = fingerprint(&other);
    let root = write(dir.path(), "main.beancount", "include \"link.beancount\"\n");
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert!(child.exists(), "the kept file's child was deleted:\n{out}");
    assert_eq!(fingerprint(&other), other_before);
}

/// `merge -o` must not change the ledger it was made from: a glob in FILE
/// that matches the output path would count every directive twice.
#[test]
fn merge_output_into_a_globbed_directory_is_refused() {
    let dir = tmp();
    let root = write(
        dir.path(),
        "main.beancount",
        "include \"parts/*.beancount\"\n",
    );
    write(
        dir.path(),
        "parts/a.beancount",
        "2020-01-01 open Assets:Cash\n2020-01-01 open Income:X\n\
         2020-02-01 * \"x\"\n  Assets:Cash  1 USD\n  Income:X\n",
    );
    let before = snapshot(dir.path());
    let mut args = merge_args(&root);
    args.output = Some(dir.path().join("parts/merged.beancount"));
    let (code, out, err) = run_merge(&args);
    assert_eq!(code, ExitCode::from(1), "{out}{err}");
    assert!(
        err.contains("would change once the output file exists"),
        "{err}"
    );
    assert_eq!(snapshot(dir.path()), before);
}

/// The merged file is no more readable than the most private file in it.
#[cfg(unix)]
#[test]
fn merged_file_takes_the_strictest_permissions() {
    use std::os::unix::fs::PermissionsExt;
    let mode = |p: &Path| fs::metadata(p).unwrap().permissions().mode() & 0o777;
    let dir = tmp();
    let root = write(
        dir.path(),
        "main.beancount",
        "include \"secret.beancount\"\n",
    );
    let secret = write(
        dir.path(),
        "secret.beancount",
        "2020-01-01 open Assets:Bank\n",
    );
    fs::set_permissions(&root, fs::Permissions::from_mode(0o644)).unwrap();
    fs::set_permissions(&secret, fs::Permissions::from_mode(0o600)).unwrap();
    let out_path = dir.path().join("o.beancount");
    let mut args = merge_args(&root);
    args.output = Some(out_path.clone());
    let (code, out, err) = run_merge(&args);
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(mode(&out_path), 0o600);
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(mode(&root), 0o600);
}

/// Narrowing read access never takes away write access: merging a read-only
/// archived year must not make the root read-only.
#[cfg(unix)]
#[test]
fn merging_a_read_only_file_keeps_the_root_writable() {
    use std::os::unix::fs::PermissionsExt;
    let mode = |p: &Path| fs::metadata(p).unwrap().permissions().mode() & 0o777;
    let dir = tmp();
    let root = write(dir.path(), "main.beancount", "include \"2019.beancount\"\n");
    let year = write(dir.path(), "2019.beancount", "2019-01-01 open Assets:C\n");
    fs::set_permissions(&root, fs::Permissions::from_mode(0o644)).unwrap();
    fs::set_permissions(&year, fs::Permissions::from_mode(0o444)).unwrap();
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(mode(&root), 0o644);
}

/// New and backup files keep the original's group, and a merged file loses
/// group read access when a merged file belongs to another group. Needs a
/// second group to move files into; skipped (with a note) where the user has
/// only one.
#[cfg(unix)]
#[test]
fn group_ownership_carries_over() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let out = std::process::Command::new("id").arg("-G").output().unwrap();
    let groups: Vec<u32> = String::from_utf8_lossy(&out.stdout)
        .split_whitespace()
        .filter_map(|g| g.parse().ok())
        .collect();
    let dir = tmp();
    let probe = write(dir.path(), "probe", "");
    let mine = fs::metadata(&probe).unwrap().gid();
    let Some(&other) = groups.iter().find(|&&g| g != mine) else {
        eprintln!("Skipping group_ownership_carries_over: only one group");
        return;
    };
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    std::os::unix::fs::chown(&file, None, Some(other)).unwrap();
    fs::set_permissions(&file, fs::Permissions::from_mode(0o640)).unwrap();
    let (code, _, err) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{err}");
    let gid = |p: &Path| fs::metadata(p).unwrap().gid();
    assert_eq!(gid(&file), other);
    assert_eq!(gid(&dir.path().join("ledger/2023.beancount")), other);
    let backup = backup_dirs(&dir.path().join(".rledger-backup"))
        .into_iter()
        .next()
        .unwrap();
    assert_eq!(gid(&backup.join("ledger.beancount.bak")), other);

    // Merge a file of the user's own group into a root of `other`: the
    // merged file keeps `other` but may not grant it the included content.
    let dir = tmp();
    let root = write(dir.path(), "main.beancount", "include \"a.beancount\"\n");
    let a = write(dir.path(), "a.beancount", "2020-01-01 open Assets:Bank\n");
    std::os::unix::fs::chown(&root, None, Some(other)).unwrap();
    fs::set_permissions(&root, fs::Permissions::from_mode(0o640)).unwrap();
    fs::set_permissions(&a, fs::Permissions::from_mode(0o640)).unwrap();
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(gid(&root), other);
    assert_eq!(
        fs::metadata(&root).unwrap().permissions().mode() & 0o777,
        0o600
    );
}

/// A ledger whose two loads differ is refused: `unstable` reports any
/// difference between `before` and a fresh load. Simulated by changing the
/// file between the two loads, which is what a varying plugin looks like.
#[test]
fn a_ledger_that_loads_differently_twice_is_refused() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let before = super::load_before(&file).unwrap();
    assert_eq!(super::unstable(&file, &before).unwrap(), None);
    fs::write(&file, LEDGER.replace("\"Lunch\"", "\"Brunch\"")).unwrap();
    let reason = super::unstable(&file, &before).unwrap();
    assert!(
        reason
            .as_deref()
            .is_some_and(|r| r.starts_with("The ledger does not load the same way twice")),
        "{reason:?}"
    );
}

/// A restore after a failed verification gives the file back its group.
#[cfg(unix)]
#[test]
fn restore_keeps_the_group() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let out = std::process::Command::new("id").arg("-G").output().unwrap();
    let groups: Vec<u32> = String::from_utf8_lossy(&out.stdout)
        .split_whitespace()
        .filter_map(|g| g.parse().ok())
        .collect();
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", "; original\n");
    let mine = fs::metadata(&file).unwrap().gid();
    let Some(&other) = groups.iter().find(|&&g| g != mine) else {
        eprintln!("Skipping restore_keeps_the_group: only one group");
        return;
    };
    std::os::unix::fs::chown(&file, None, Some(other)).unwrap();
    fs::set_permissions(&file, fs::Permissions::from_mode(0o640)).unwrap();
    let plan = swap::Plan {
        writes: vec![(file.clone(), "; replaced\n".to_string())],
        commit: file.clone(),
        removes: Vec::new(),
        backup_base: dir.path().canonicalize().unwrap(),
        originals: vec![(file.clone(), b"; original\n".to_vec())],
        operation: "split",
        template: file.clone(),
        mode_mask: None,
        check: swap::RELOAD_DIFFERS,
    };
    swap::apply(&plan, after_swap_fails).unwrap_err();
    assert_eq!(fs::read_to_string(&file).unwrap(), "; original\n");
    let meta = fs::metadata(&file).unwrap();
    assert_eq!(meta.gid(), other);
    assert_eq!(meta.permissions().mode() & 0o777, 0o640);
}

// ---------------------------------------------------------------------------
// File-system safety: what is on disk after each way a write can go wrong.
// ---------------------------------------------------------------------------

/// Every path under `dir` (files, directories and symlinks, not followed),
/// relative to it, with a file's bytes.
fn tree(dir: &Path) -> Vec<(PathBuf, Option<Vec<u8>>)> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            let rel = p.strip_prefix(dir).unwrap().to_path_buf();
            let meta = fs::symlink_metadata(&p).unwrap();
            if meta.is_dir() {
                stack.push(p);
                out.push((rel, None));
            } else if meta.is_file() {
                out.push((rel, Some(fs::read(&p).unwrap())));
            } else {
                out.push((rel, None));
            }
        }
    }
    out.sort();
    out
}

/// A split plan: `ledger.beancount` becomes a root including two new files
/// under `ledger/`.
fn split_plan(dir: &Path) -> (swap::Plan, PathBuf) {
    let file = write(dir, "ledger.beancount", "; original\n");
    let plan = swap::Plan {
        writes: vec![
            (dir.join("ledger/2023.beancount"), "; 2023\n".to_string()),
            (dir.join("ledger/2024.beancount"), "; 2024\n".to_string()),
            (file.clone(), "; root\n".to_string()),
        ],
        commit: file.clone(),
        removes: Vec::new(),
        backup_base: dir.canonicalize().unwrap(),
        originals: vec![(file.clone(), b"; original\n".to_vec())],
        operation: "split",
        template: file.clone(),
        mode_mask: None,
        check: swap::RELOAD_DIFFERS,
    };
    (plan, file)
}

/// The one backup directory under `dir`, checked to be complete: a manifest
/// and a `.bak` copy of `file` with `original` in it.
fn complete_backup(dir: &Path, file: &str, original: &str) -> PathBuf {
    let backups: Vec<PathBuf> = backup_dirs(&dir.join(".rledger-backup"))
        .into_iter()
        .collect();
    assert_eq!(backups.len(), 1, "{backups:?}");
    let b = backups[0].clone();
    let manifest = fs::read_to_string(b.join("manifest.txt")).unwrap();
    assert!(manifest.contains("saved\t"), "{manifest}");
    assert_eq!(
        fs::read_to_string(b.join(format!("{file}.bak"))).unwrap(),
        original
    );
    b
}

fn ok(_: swap::Phase) -> anyhow::Result<()> {
    Ok(())
}

/// An include pattern that matches the directory the backup goes in would
/// make the backup part of the ledger. The run used to go ahead, fail the
/// reload, "restore the original files", and leave the backup directory
/// behind, where it kept breaking the restored ledger. It is now refused
/// while the originals are untouched, and the backup is removed again.
#[test]
fn a_backup_an_include_pattern_would_read_is_refused_and_removed() {
    let dir = tmp();
    let main = write(
        dir.path(),
        "main.beancount",
        "option \"operating_currency\" \"USD\"\n2020-01-01 open Assets:Cash\n2020-01-01 open Expenses:Food\ninclude \"years/*\"\n",
    );
    let a = write(
        dir.path(),
        "years/a.beancount",
        "2023-02-01 * \"x\"\n  Assets:Cash  -1 USD\n  Expenses:Food\n2024-02-01 * \"y\"\n  Assets:Cash  -2 USD\n  Expenses:Food\n",
    );
    let before = tree(dir.path());
    let mut args = split_args(&a, Period::Year);
    args.ledger = Some(main.clone());
    args.dir = Some(dir.path().join("split"));
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let mut outcome = super::Outcome::default();
    let e = split::run_with_outcome(&args, &mut out, &mut err, &mut outcome).unwrap_err();
    assert_eq!(
        super::refusal_code(&e),
        Some(super::code::BACKUP_INCLUDED),
        "{e:#}"
    );
    // The backup was removed, so none is reported.
    assert_eq!(outcome.backup_dir, None);
    let e = format!("{e:#}");
    assert!(e.contains("nothing was changed"), "{e}");
    assert!(e.contains("was removed"), "{e}");
    assert_eq!(tree(dir.path()), before, "{e}");
    assert_eq!(fingerprint(&main).error_count(), 0);
}

/// A dangling symlink where a new file goes is occupied: `rename` would
/// replace the link, which is neither backed up nor listed in the manifest.
#[cfg(unix)]
#[test]
fn a_dangling_symlink_at_a_target_is_not_replaced() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    fs::create_dir(dir.path().join("ledger")).unwrap();
    let link = dir.path().join("ledger/2024.beancount");
    std::os::unix::fs::symlink(dir.path().join("not-there"), &link).unwrap();
    let before = tree(dir.path());
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let e =
        split::run_with_writer(&split_args(&file, Period::Year), &mut out, &mut err).unwrap_err();
    assert!(format!("{e:#}").contains("already exists"), "{e:#}");
    assert_eq!(tree(dir.path()), before);

    // The same for `merge -o`.
    let root = write(
        dir.path(),
        "m/root.beancount",
        "include \"inc.beancount\"\n",
    );
    write(
        dir.path(),
        "m/inc.beancount",
        "2024-01-01 open Assets:Cash\n",
    );
    let out_link = dir.path().join("m/out.beancount");
    std::os::unix::fs::symlink(dir.path().join("not-there"), &out_link).unwrap();
    let before = tree(dir.path());
    let mut args = merge_args(&root);
    args.output = Some(out_link);
    let e = merge::run_with_writer(&args, &mut Vec::new(), &mut Vec::new()).unwrap_err();
    assert!(format!("{e:#}").contains("already exists"), "{e:#}");
    assert_eq!(tree(dir.path()), before);
}

/// Two runs started in the same second pick the same backup name. Claiming
/// the directory by creating it gives the second run its own; checking for it
/// first let both use one, and the second manifest replaced the first.
#[test]
fn runs_started_in_the_same_second_get_separate_backups() {
    let dir = tmp();
    let (plan, file) = split_plan(dir.path());
    let mut first = true;
    let _hook = swap::inject(move |point| {
        if let swap::Fault::ClaimBackup(d) = point
            && std::mem::take(&mut first)
        {
            // Another run claims this name between our choice and ours.
            fs::create_dir_all(d).unwrap();
            fs::write(d.join("manifest.txt"), "other run\n").unwrap();
        }
        Ok(())
    });
    let applied = swap::apply(&plan, ok).unwrap();
    let mine = applied.backup_dir.unwrap();
    let others: Vec<PathBuf> = backup_dirs(&dir.path().join(".rledger-backup"))
        .into_iter()
        .filter(|p| p != &mine)
        .collect();
    assert_eq!(others.len(), 1, "both runs used {}", mine.display());
    assert_eq!(
        fs::read_to_string(others[0].join("manifest.txt")).unwrap(),
        "other run\n"
    );
    assert!(
        fs::read_to_string(mine.join("manifest.txt"))
            .unwrap()
            .contains("saved\t")
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), "; root\n");
}

/// A run that fails while writing the backup (a full disk, say) leaves no
/// half-written backup behind, and says nothing was changed.
#[test]
fn a_failed_backup_leaves_nothing_behind() {
    let dir = tmp();
    let (plan, file) = split_plan(dir.path());
    let before = tree(dir.path());
    let _hook = swap::inject(|point| match point {
        swap::Fault::Backup(copy) => {
            assert!(copy.to_string_lossy().ends_with(".bak"), "{copy:?}");
            Err(std::io::Error::from(std::io::ErrorKind::StorageFull).into())
        }
        _ => Ok(()),
    });
    let e = format!("{:#}", swap::apply(&plan, ok).unwrap_err());
    assert!(e.contains("nothing was changed"), "{e}");
    assert_eq!(tree(dir.path()), before, "{e}");
    assert_eq!(fs::read_to_string(&file).unwrap(), "; original\n");
}

/// A write error halfway through staging (the disk filling up while the
/// second new file is written) removes every temporary and directory the run
/// created, leaves the originals as they were, and keeps the backup, which
/// the error names.
#[test]
fn a_write_error_while_staging_changes_nothing() {
    let dir = tmp();
    let (plan, file) = split_plan(dir.path());
    let mut writes = 0;
    let _hook = swap::inject(move |point| {
        if let swap::Fault::Write(tmp) = point {
            assert!(tmp.to_string_lossy().contains(".rledger-tmp-"), "{tmp:?}");
            writes += 1;
            if writes == 2 {
                return Err(std::io::Error::from(std::io::ErrorKind::StorageFull).into());
            }
        }
        Ok(())
    });
    let e = format!("{:#}", swap::apply(&plan, ok).unwrap_err());
    assert!(
        e.contains("nothing was changed; a backup copy is in"),
        "{e}"
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), "; original\n");
    assert!(!dir.path().join("ledger").exists());
    complete_backup(dir.path(), "ledger.beancount", "; original\n");
    let names: Vec<_> = tree(dir.path())
        .into_iter()
        .map(|(p, _)| p)
        .filter(|p| p.to_string_lossy().contains("rledger-tmp"))
        .collect();
    assert!(names.is_empty(), "{names:?}");
}

/// A run killed while staging, or after staging but before the first rename,
/// leaves the original files untouched (the ledger loads as before) and a
/// complete backup with its manifest. The temporaries are dot-files that end
/// in neither `.beancount` nor `.bak`, and are left for the user to delete.
#[test]
fn a_kill_before_the_swap_leaves_the_originals_and_a_complete_backup() {
    for kill_at in ["second write", "before rename"] {
        let dir = tmp();
        let (mut plan, file) = split_plan(dir.path());
        fs::write(&file, LEDGER).unwrap();
        plan.originals = vec![(file.clone(), LEDGER.as_bytes().to_vec())];
        let reference = fingerprint(&file);
        let mut writes = 0;
        let _hook = swap::inject(move |point| {
            match point {
                swap::Fault::Write(_) => {
                    writes += 1;
                    assert!(!(kill_at == "second write" && writes == 2), "killed");
                }
                swap::Fault::BeforeRename => assert!(kill_at != "before rename", "killed"),
                _ => {}
            }
            Ok(())
        });
        let killed =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| swap::apply(&plan, ok)));
        assert!(killed.is_err(), "{kill_at}: the run was not killed");
        assert_eq!(fs::read_to_string(&file).unwrap(), LEDGER, "{kill_at}");
        assert!(
            equivalence::first_difference(&reference, &fingerprint(&file)).is_none(),
            "{kill_at}"
        );
        complete_backup(dir.path(), "ledger.beancount", LEDGER);
    }
}

/// An original edited after the check, while the backup and the temporaries
/// were being written, is not overwritten: the run stops before the first
/// rename and removes what it staged.
#[test]
fn an_edit_during_staging_is_not_overwritten() {
    let dir = tmp();
    let (plan, file) = split_plan(dir.path());
    let edited = file.clone();
    let _hook = swap::inject(move |point| {
        if matches!(point, swap::Fault::BeforeRename) {
            fs::write(&edited, "; edited by the user\n").unwrap();
        }
        Ok(())
    });
    let e = format!("{:#}", swap::apply(&plan, ok).unwrap_err());
    assert!(e.contains("changed on disk"), "{e}");
    assert!(e.contains("nothing was changed"), "{e}");
    assert_eq!(fs::read_to_string(&file).unwrap(), "; edited by the user\n");
    assert!(!dir.path().join("ledger").exists());
}

/// When the reload after the swap fails and restoring fails too (the disk
/// full by then, say), the error says so and names the backup, which is
/// complete: every original's bytes and a manifest listing the files the run
/// created.
#[test]
fn a_failed_restore_names_a_complete_backup() {
    let dir = tmp();
    let (plan, file) = split_plan(dir.path());
    let _hook = swap::inject(|point| match point {
        swap::Fault::Restore(original) => {
            assert!(original.ends_with("ledger.beancount"), "{original:?}");
            Err(std::io::Error::from(std::io::ErrorKind::StorageFull).into())
        }
        _ => Ok(()),
    });
    let mut touched = swap::Touched::default();
    let e = format!(
        "{:#}",
        swap::apply_recording(&plan, &mut touched, after_swap_fails).unwrap_err()
    );
    assert!(e.contains("restoring failed too"), "{e}");
    // A restore that fails leaves the written files as they are; they stay
    // listed, so the envelope can name what to inspect (#2721).
    assert_eq!(
        touched.written,
        vec![
            dir.path().join("ledger/2023.beancount"),
            dir.path().join("ledger/2024.beancount"),
            file,
        ]
    );
    assert!(touched.removed.is_empty());
    let backup = complete_backup(dir.path(), "ledger.beancount", "; original\n");
    assert!(e.contains(&backup.display().to_string()), "{e}");
    let manifest = fs::read_to_string(backup.join("manifest.txt")).unwrap();
    assert!(manifest.contains("created\t"), "{manifest}");
    assert!(manifest.contains("ledger/2023.beancount"), "{manifest}");
}

/// A symlinked FILE is refused. rledger (since #2635), beancount and fava
/// all resolve its includes next to the link, so the period files written
/// next to the target (as they used to be) were not found through the link:
/// `bean-check link.beancount` failed with `File glob "main/2023.beancount"
/// does not match any files`, and `rledger check` now fails the same way.
#[cfg(unix)]
#[test]
fn a_symlinked_file_is_not_split() {
    let dir = tmp();
    let target = write(dir.path(), "real/main.beancount", LEDGER);
    fs::create_dir(dir.path().join("view")).unwrap();
    let link = dir.path().join("view/main.beancount");
    std::os::unix::fs::symlink(&target, &link).unwrap();
    let before = tree(dir.path());
    let e = split::run_with_writer(
        &split_args(&link, Period::Year),
        &mut Vec::new(),
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(format!("{e:#}").contains("is a symlink"), "{e:#}");
    assert_eq!(tree(dir.path()), before);
    // A link beside its target is read the same way by both, so it splits.
    let beside = dir.path().join("real/current.beancount");
    std::os::unix::fs::symlink("main.beancount", &beside).unwrap();
    let (code, _, err) = run_split(&split_args(&beside, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{err}");
    assert!(dir.path().join("real/main/2024.beancount").is_file());
}

/// `merge` refuses a FILE symlinked into another directory too (#2635).
/// Through the link, every tool reads the includes next to the LINK, but
/// merge works on the target and would inline the target's neighbors (here
/// `real/2024.beancount`), changing what the link's ledger holds while its
/// own equivalence check, which loads the target, passed.
#[cfg(unix)]
#[test]
fn a_symlinked_file_is_not_merged() {
    let dir = tmp();
    write(
        dir.path(),
        "real/2024.beancount",
        "2024-01-01 open Assets:Real\n",
    );
    write(
        dir.path(),
        "view/2024.beancount",
        "2024-01-01 open Assets:View\n",
    );
    let target = write(
        dir.path(),
        "real/main.beancount",
        "include \"2024.beancount\"\n",
    );
    let link = dir.path().join("view/main.beancount");
    std::os::unix::fs::symlink(&target, &link).unwrap();
    let before = tree(dir.path());
    let e =
        merge::run_with_writer(&merge_args(&link), &mut Vec::new(), &mut Vec::new()).unwrap_err();
    assert!(format!("{e:#}").contains("is a symlink"), "{e:#}");
    assert_eq!(tree(dir.path()), before);
}

/// A symlinked include's own includes are the files next to the LINK, as
/// the loader and beancount read them (#2635): here `ledger/acc.beancount`,
/// not `lib/acc.beancount` next to the target (`bean-check` opens
/// `Assets:A`). `merge` resolved them next to the target, so it inlined the
/// wrong file and its own equivalence check refused the merge.
#[cfg(unix)]
#[test]
fn merge_resolves_a_symlinked_includes_includes_next_to_the_link() {
    let dir = tmp();
    write(
        dir.path(),
        "lib/shared.beancount",
        "include \"acc.beancount\"\n",
    );
    write(
        dir.path(),
        "lib/acc.beancount",
        "2024-01-01 open Assets:L\n",
    );
    write(
        dir.path(),
        "ledger/acc.beancount",
        "2024-01-01 open Assets:A\n",
    );
    std::os::unix::fs::symlink(
        dir.path().join("lib/shared.beancount"),
        dir.path().join("ledger/shared.beancount"),
    )
    .unwrap();
    let root = write(
        dir.path(),
        "ledger/main.beancount",
        "include \"shared.beancount\"\n",
    );
    let original = fingerprint(&root);
    let (code, out, err) = run_merge(&merge_args(&root));
    assert_eq!(code, ExitCode::SUCCESS, "{out}{err}");
    assert_eq!(fingerprint(&root), original);
    let merged = fs::read_to_string(&root).unwrap();
    assert!(merged.contains("Assets:A"), "{merged}");
    assert!(!merged.contains("Assets:L"), "{merged}");
}

/// Each refusal carries its stable code (#2633), and still displays as the
/// exact message rledger prints.
#[test]
fn refusals_carry_stable_codes() {
    use super::{code, refusal_code};
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);

    write(dir.path(), "ledger/2024.beancount", "; mine\n");
    let e = split::run_with_writer(
        &split_args(&file, Period::Year),
        &mut Vec::new(),
        &mut Vec::new(),
    )
    .unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::TARGET_EXISTS), "{e:#}");
    assert_eq!(
        format!("{e:#}"),
        format!(
            "{} already exists; refusing to overwrite it (move it away or choose another --dir)",
            dir.path()
                .canonicalize()
                .unwrap()
                .join("ledger/2024.beancount")
                .display()
        )
    );

    let broken = write(dir.path(), "broken.beancount", "2024-01-01 open\n");
    let e = split::run_with_writer(
        &split_args(&broken, Period::Year),
        &mut Vec::new(),
        &mut Vec::new(),
    )
    .unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::PARSE_ERRORS), "{e:#}");

    let e =
        merge::run_with_writer(&merge_args(&file), &mut Vec::new(), &mut Vec::new()).unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::NOTHING_TO_MERGE), "{e:#}");

    let gone = write(dir.path(), "inc.beancount", "include \"gone.beancount\"\n");
    let e =
        merge::run_with_writer(&merge_args(&gone), &mut Vec::new(), &mut Vec::new()).unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::INCLUDE_NOT_FOUND), "{e:#}");

    let e = split::run_with_writer(
        &split_args(&dir.path().join("nope.beancount"), Period::Year),
        &mut Vec::new(),
        &mut Vec::new(),
    )
    .unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::FILE_NOT_FOUND), "{e:#}");

    #[cfg(unix)]
    {
        fs::create_dir(dir.path().join("view")).unwrap();
        let link = dir.path().join("view/main.beancount");
        std::os::unix::fs::symlink(&file, &link).unwrap();
        let e = split::run_with_writer(
            &split_args(&link, Period::Year),
            &mut Vec::new(),
            &mut Vec::new(),
        )
        .unwrap_err();
        assert_eq!(refusal_code(&e), Some(code::SYMLINK_ELSEWHERE), "{e:#}");
        let e = merge::run_with_writer(&merge_args(&link), &mut Vec::new(), &mut Vec::new())
            .unwrap_err();
        assert_eq!(refusal_code(&e), Some(code::SYMLINK_ELSEWHERE), "{e:#}");
    }
}

/// A verification failure after the swap is coded as rolled back, under the
/// context the swap adds; a plain I/O failure carries no code.
#[test]
fn a_rolled_back_write_is_coded() {
    use super::{code, refusal_code};
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", "; original\n");
    let plan = swap::Plan {
        writes: vec![(file.clone(), "; replaced\n".to_string())],
        commit: file.clone(),
        removes: Vec::new(),
        backup_base: dir.path().canonicalize().unwrap(),
        originals: vec![(file.clone(), b"; original\n".to_vec())],
        operation: "split",
        template: file.clone(),
        mode_mask: None,
        check: swap::RELOAD_DIFFERS,
    };
    let mut touched = swap::Touched::default();
    let e = swap::apply_recording(&plan, &mut touched, after_swap_fails).unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::WRITE_ROLLED_BACK), "{e:#}");
    // What the run wrote is recorded even though it was rolled back (#2721).
    assert_eq!(touched.written, vec![file]);
    assert!(touched.removed.is_empty());
    assert!(touched.not_removed.is_empty());
    // The backup is kept after a rollback, and its directory is known even
    // though `apply` failed.
    let backup = touched
        .backup_dir
        .expect("the backup directory is recorded on failure");
    assert!(
        backup.join("manifest.txt").is_file(),
        "{}",
        backup.display()
    );
    assert_eq!(refusal_code(&anyhow::anyhow!("disk on fire")), None);
}

/// With `merge --output` the run replaces nothing, so a rollback removes the
/// output file and there is no backup: the message must say that instead of
/// pointing at one (#2721).
#[test]
fn a_rolled_back_output_file_says_nothing_was_replaced() {
    use super::{code, refusal_code};
    let dir = tmp();
    let template = write(dir.path(), "ledger.beancount", "; original\n");
    let target = dir.path().join("merged.beancount");
    let plan = swap::Plan {
        writes: vec![(target.clone(), "; merged\n".to_string())],
        commit: target.clone(),
        removes: Vec::new(),
        backup_base: dir.path().canonicalize().unwrap(),
        originals: Vec::new(),
        operation: "merge",
        template,
        mode_mask: None,
        check: swap::RELOAD_DIFFERS,
    };
    let mut touched = swap::Touched::default();
    let e = swap::apply_recording(&plan, &mut touched, after_swap_fails).unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::WRITE_ROLLED_BACK), "{e:#}");
    let msg = format!("{e:#}");
    assert!(msg.contains("nothing original was replaced"), "{msg}");
    assert!(msg.contains("output file was removed"), "{msg}");
    assert!(touched.backup_dir.is_none(), "{msg}");
    assert_eq!(touched.written, vec![target.clone()]);
    assert!(!target.exists(), "the output file was removed again");
}

/// A ledger file edited while the plan was being written makes the reload
/// after the swap differ; the write is rolled back, and the outcome still
/// lists what the run wrote before restoring it (#2721).
#[test]
fn a_rolled_back_split_still_lists_what_it_wrote() {
    use super::{Outcome, code, refusal_code};
    let dir = tmp();
    let extra = write(
        dir.path(),
        "extra.beancount",
        "2023-02-01 * \"Bonus\"\n  Assets:Bank      5 USD\n  Income:Salary  -5 USD\n",
    );
    let file = write(
        dir.path(),
        "ledger.beancount",
        "; My ledger\n\noption \"operating_currency\" \"USD\"\ninclude \"extra.beancount\"\n\n\
         2023-01-01 open Assets:Bank USD\n2023-01-01 open Income:Salary USD\n\n\
         2023-01-31 * \"Pay\"\n  Assets:Bank      1000 USD\n  Income:Salary  -1000 USD\n\n\
         2024-03-01 * \"Lunch\"\n  Expenses:Food    12 USD\n  Assets:Bank     -12 USD\n",
    );
    let original = fs::read_to_string(&file).unwrap();
    let mut outcome = Outcome::default();
    // Edit a file that is in the ledger but not in the plan, after the
    // temporaries are staged: the reload after the swap finds a difference.
    let edited = extra.clone();
    let _hook = swap::inject(move |point| {
        if matches!(point, swap::Fault::BeforeRename) {
            fs::write(
                &edited,
                "2023-02-01 * \"Bonus\"\n  Assets:Bank      6 USD\n  Income:Salary  -6 USD\n",
            )
            .unwrap();
        }
        Ok(())
    });
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let e = split::run_with_outcome(
        &split_args(&file, Period::Year),
        &mut out,
        &mut err,
        &mut outcome,
    )
    .unwrap_err();
    assert_eq!(refusal_code(&e), Some(code::WRITE_ROLLED_BACK), "{e:#}");
    let written = outcome.written.expect("written");
    let base = file.parent().unwrap();
    assert_eq!(
        written.written,
        vec![
            base.join("ledger/2023.beancount"),
            base.join("ledger/2024.beancount"),
            file.clone(),
        ]
    );
    assert!(written.removed.is_empty());
    assert!(written.not_removed.is_empty());
    assert!(outcome.backup_dir.is_some());
    // The plan's files were restored; the edited file is as the edit left it.
    assert_eq!(fs::read_to_string(&file).unwrap(), original);
    assert!(!base.join("ledger").exists());
    assert!(fs::read_to_string(&extra).unwrap().contains("6 USD"));
}

/// The outcome records the plan, the verdict and what was written, and the
/// text is what it always was.
#[test]
fn the_outcome_records_plan_check_and_writes() {
    use super::{Check, Outcome, Step};
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let mut outcome = Outcome::default();
    let mut args = split_args(&file, Period::Year);
    args.dry_run = true;
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = split::run_with_outcome(&args, &mut out, &mut err, &mut outcome).unwrap();
    assert_eq!(code, ExitCode::SUCCESS);
    assert!(outcome.dry_run);
    let plan = outcome.plan.as_ref().expect("a plan");
    assert_eq!(plan.operation, "split");
    assert_eq!(plan.by, Some("year"));
    let base = file.parent().unwrap();
    assert_eq!(
        plan.steps,
        vec![
            Step::Create {
                path: base.join("ledger/2023.beancount"),
                dated_directives: Some(7),
            },
            Step::Create {
                path: base.join("ledger/2024.beancount"),
                dated_directives: Some(2),
            },
            Step::Rewrite {
                path: file.clone(),
                split: Some((3, 2)),
            },
        ]
    );
    assert!(matches!(outcome.check, Some(Check::Passed { .. })));
    assert_eq!(outcome.written, None, "a dry run writes nothing");
    let text = String::from_utf8(out).unwrap();
    assert!(text.contains("Dry run: nothing was written."), "{text}");

    let mut outcome = Outcome::default();
    let _ = split::run_with_outcome(
        &split_args(&file, Period::Year),
        &mut Vec::new(),
        &mut Vec::new(),
        &mut outcome,
    )
    .unwrap();
    let written = outcome.written.expect("written");
    assert_eq!(
        written.written,
        vec![
            base.join("ledger/2023.beancount"),
            base.join("ledger/2024.beancount"),
            file.clone(),
        ]
    );
    assert!(
        outcome
            .backup_dir
            .is_some_and(|d| d.join("manifest.txt").is_file())
    );

    // Merging back records the inlined files as removed.
    let mut outcome = Outcome::default();
    let _ = merge::run_with_outcome(
        &merge_args(&file),
        &mut Vec::new(),
        &mut Vec::new(),
        &mut outcome,
    )
    .unwrap();
    let written = outcome.written.expect("written");
    assert_eq!(written.written, vec![file.clone()]);
    assert_eq!(
        written.removed,
        vec![
            base.join("ledger/2023.beancount"),
            base.join("ledger/2024.beancount"),
        ]
    );
    assert!(written.not_removed.is_empty());
}

/// A refused check is recorded with its reason, and exits 1.
#[test]
fn a_refused_check_is_recorded() {
    use super::{Check, Outcome, code};
    let dir = tmp();
    fs::write(dir.path().join("r.pdf"), "%PDF").unwrap();
    let file = write(
        dir.path(),
        "ledger.beancount",
        &format!("{LEDGER}\n2024-06-01 document Assets:Bank \"r.pdf\"\n"),
    );
    let mut outcome = Outcome::default();
    let code_ = split::run_with_outcome(
        &split_args(&file, Period::Year),
        &mut Vec::new(),
        &mut Vec::new(),
        &mut outcome,
    )
    .unwrap();
    assert_eq!(code_, ExitCode::from(1));
    assert_eq!(outcome.exit_status(), 1);
    let check = outcome.check.expect("a verdict");
    assert_eq!(check.refusal_code(), Some(code::EQUIVALENCE_FAILED));
    assert!(
        matches!(&check, Check::Refused { reason, unstable: false } if reason.contains("document path")),
        "{check:?}"
    );
    assert!(outcome.plan.is_some(), "the plan is kept with the refusal");
    assert_eq!(outcome.written, None);
}

/// A file the merge cannot remove is a coded notice, not a write to the
/// process's stderr, so `ag-rledger` can carry it (#2633), and it is listed
/// in the outcome rather than as removed.
#[cfg(unix)]
#[test]
fn a_file_merge_cannot_remove_is_a_notice() {
    use super::{Outcome, code};
    use std::os::unix::fs::PermissionsExt;
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    let _ = run_split(&split_args(&file, Period::Year));
    let years = dir.path().join("ledger");
    fs::set_permissions(&years, fs::Permissions::from_mode(0o555)).unwrap();
    // Running as root, the directory's mode would not stop the removal.
    if fs::write(years.join("probe"), "").is_ok() {
        fs::set_permissions(&years, fs::Permissions::from_mode(0o755)).unwrap();
        eprintln!("skipped: the directory's mode does not stop writes here");
        return;
    }
    let mut outcome = Outcome::default();
    let (result, notices) = rustledger_plugin::notice::capture(|| {
        merge::run_with_outcome(
            &merge_args(&file),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut outcome,
        )
    });
    fs::set_permissions(&years, fs::Permissions::from_mode(0o755)).unwrap();
    let _ = result.unwrap();
    assert_eq!(notices.len(), 1, "{notices:?}");
    assert_eq!(notices[0].code, code::FILES_NOT_REMOVED);
    assert!(
        notices[0].message.starts_with("could not remove 2 file(s)"),
        "{notices:?}"
    );
    let written = outcome.written.expect("written");
    assert!(written.removed.is_empty(), "{written:?}");
    assert_eq!(written.not_removed.len(), 2, "{written:?}");
}

/// The backup directories under a backup root: its `.gitignore` is not one.
fn backup_dirs(root: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    dirs
}

/// `git` with `args` in `dir`, isolated from the user's git configuration;
/// `None` when it fails.
fn git(dir: &Path, args: &[&str]) -> Option<String> {
    let out = std::process::Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).into_owned())
}

/// `git init` and commit everything in `dir`.
fn commit_all(dir: &Path) {
    for args in [
        &["init", "-q"][..],
        &["add", "-A"],
        &[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.com",
            "commit",
            "-q",
            "-m",
            "ledger",
        ],
    ] {
        assert!(
            git(dir, args).is_some(),
            "git {args:?} must run for this test"
        );
    }
}

#[test]
fn split_in_a_clean_git_repo_writes_no_backup() {
    // Decision 60: git holds the original, so no backup; the output says how
    // to undo with git (and which new files to delete).
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    commit_all(dir.path());
    let (code, out, _) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}");
    assert!(!out.contains("Backup of the original files"), "{out}");
    assert!(
        out.contains("No backup written: originals are in git (HEAD "),
        "{out}"
    );
    let root = fs::canonicalize(dir.path()).unwrap();
    assert!(
        out.contains(&format!(
            "undo with: git -C {} checkout -- ledger.beancount && rm -- ",
            root.display()
        )),
        "{out}"
    );
    assert!(!dir.path().join(".rledger-backup").exists());
    // The printed undo, pasted verbatim from another directory, restores
    // the original and removes the period files.
    #[cfg(unix)]
    {
        let undo = out
            .lines()
            .find_map(|l| l.split_once("undo with: ").map(|(_, cmd)| cmd))
            .expect("an undo command");
        let elsewhere = tmp();
        let status = std::process::Command::new("sh")
            .args(["-c", undo])
            .current_dir(elsewhere.path())
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .status()
            .unwrap();
        assert!(status.success(), "{undo}");
        assert_eq!(fs::read_to_string(&file).unwrap(), LEDGER);
        assert_eq!(git(dir.path(), &["status", "--porcelain"]).unwrap(), "");
    }
}

#[test]
fn split_of_a_modified_file_in_git_is_backed_up() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    commit_all(dir.path());
    write(
        dir.path(),
        "ledger.beancount",
        &format!("; edited\n{LEDGER}"),
    );
    let (code, out, _) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}");
    assert!(out.contains("Backup of the original files"), "{out}");
    assert!(!out.contains("No backup written"), "{out}");
}

#[test]
fn split_with_git_missing_is_backed_up() {
    let dir = tmp();
    let file = write(dir.path(), "ledger.beancount", LEDGER);
    commit_all(dir.path());
    let _git = swap::use_git(dir.path().join("no-such-git"));
    let (code, out, _) = run_split(&split_args(&file, Period::Year));
    assert_eq!(code, ExitCode::SUCCESS, "{out}");
    assert!(out.contains("Backup of the original files"), "{out}");
}
