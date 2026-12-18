//! `rledger extract` on saved `SimpleFIN` responses (#3397).
//!
//! The fixtures are the fake `SimpleFIN` dataset: `fixtures/simplefin/raw/`
//! (the raw Bridge response), `fixtures/verify/simplefin/` (the same data in
//! the `simplefin` CLI layout), and `fixtures/simplefin/scenarios/NN-*/`, one
//! per edge case, each with an `expect.md` stating the required behavior.
//! Every run is hermetic: its own temp dir as the working and config
//! directory, an explicit time zone, and an explicit `--today`.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

use tempfile::TempDir;

/// The day the fixtures were "fetched" on: the fake window ends 2026-12-09.
const TODAY: &str = "2026-12-10";

fn scenario(name: &str) -> PathBuf {
    common::test_fixtures_dir()
        .join("simplefin/scenarios")
        .join(name)
}

fn raw_dataset() -> PathBuf {
    common::test_fixtures_dir().join("simplefin/raw/accounts-response.json")
}

fn cli_dataset() -> PathBuf {
    common::test_fixtures_dir().join("verify/simplefin")
}

fn dataset_ledger() -> String {
    std::fs::read_to_string(common::test_fixtures_dir().join("simplefin/ledger.beancount"))
        .expect("read the dataset ledger")
}

/// The contra accounts every scenario ledger opens, plus `opens`.
fn ledger(opens: &str) -> String {
    format!(
        "2020-01-01 open Expenses:Unknown\n2020-01-01 open Income:Unknown\n\
         2020-01-01 open Assets:Transfers\n\
         2020-01-01 open Equity:Opening-Balances\n{opens}"
    )
}

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

/// One working directory: a ledger at `ledger.beancount`, `extract` run from
/// inside it.
struct Dir {
    dir: TempDir,
}

impl Dir {
    fn new(ledger: &str) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("ledger.beancount"), ledger).expect("write ledger");
        Self { dir }
    }

    fn ledger_path(&self) -> PathBuf {
        self.dir.path().join("ledger.beancount")
    }

    /// Append `text` to the ledger, as a user appending an import does.
    fn append(&self, text: &str) {
        let mut ledger = std::fs::read_to_string(self.ledger_path()).unwrap();
        ledger.push('\n');
        ledger.push_str(text);
        std::fs::write(self.ledger_path(), ledger).unwrap();
    }

    /// `rledger extract <input> --existing ledger.beancount --timezone UTC
    /// --today TODAY <extra>`.
    fn extract(&self, input: &Path, extra: &[&str]) -> Run {
        let mut args: Vec<String> = vec![
            "extract".into(),
            input.display().to_string(),
            "--existing".into(),
            self.ledger_path().display().to_string(),
            "--today".into(),
            TODAY.into(),
        ];
        if !extra.contains(&"--timezone") {
            args.extend(["--timezone".into(), "UTC".into()]);
        }
        args.extend(extra.iter().map(|s| (*s).to_string()));
        self.run(&args)
    }

    fn run(&self, args: &[String]) -> Run {
        let out = Command::new(common::rledger_binary())
            .args(args)
            .current_dir(self.dir.path())
            .env("RLEDGER_CONFIG_DIR", self.dir.path())
            .output()
            .expect("run rledger");
        Run {
            code: out.status.code().unwrap_or(-1),
            stdout: String::from_utf8(out.stdout).expect("utf-8 stdout"),
            stderr: String::from_utf8(out.stderr).expect("utf-8 stderr"),
        }
    }

    /// `rledger check` on the ledger with `extra` appended, in a copy.
    fn check_with(&self, extra: &str) -> Run {
        let mut ledger = std::fs::read_to_string(self.ledger_path()).unwrap();
        ledger.push('\n');
        ledger.push_str(extra);
        let path = self.dir.path().join("checked.beancount");
        std::fs::write(&path, ledger).unwrap();
        self.run(&["check".into(), path.display().to_string()])
    }
}

impl Run {
    /// stdout with runs of spaces squashed, so assertions do not depend on
    /// the formatter's amount alignment.
    fn out(&self) -> String {
        let mut s = String::with_capacity(self.stdout.len());
        for c in self.stdout.chars() {
            if !(c == ' ' && s.ends_with(' ')) {
                s.push(c);
            }
        }
        s
    }

    #[track_caller]
    fn ok(self) -> Self {
        assert_eq!(
            self.code, 0,
            "stdout:\n{}\nstderr:\n{}",
            self.stdout, self.stderr
        );
        self
    }

    #[track_caller]
    fn failed(self) -> Self {
        assert_ne!(
            self.code, 0,
            "expected a failure\nstdout:\n{}\nstderr:\n{}",
            self.stdout, self.stderr
        );
        self
    }

    #[track_caller]
    fn stderr_has(&self, needle: &str) -> &Self {
        assert!(
            self.stderr.contains(needle),
            "stderr lacks {needle:?}:\n{}",
            self.stderr
        );
        self
    }
}

/// The entries of an `extract` output, one string each.
fn entries(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for line in text.lines() {
        if !line.starts_with(' ') || out.is_empty() {
            out.push(String::new());
        }
        let last = out.last_mut().unwrap();
        last.push_str(line);
        last.push('\n');
    }
    out
}

fn one_account(id: &str, extra: &str) -> String {
    ledger(&format!(
        "2020-01-01 open Assets:Account USD\n  simplefin-id: \"{id}\"\n  simplefin-key: \"acct\"\n{extra}"
    ))
}

// ---------------------------------------------------------------------------
// Scenarios 01-15 (fixtures/simplefin/scenarios/*/expect.md)
// ---------------------------------------------------------------------------

#[test]
fn test_scenario_01_v1_and_v2_give_identical_entries() {
    let dir = Dir::new(&one_account("ACT-0001", ""));
    let v1 = dir
        .extract(&scenario("01-v1-and-v2-same-data").join("v1.json"), &[])
        .ok();
    let v2 = dir
        .extract(&scenario("01-v1-and-v2-same-data").join("v2.json"), &[])
        .ok();
    v1.stderr_has("Detected SimpleFIN (raw Bridge response, v1): 1 account(s), 2 transaction(s)");
    v2.stderr_has("Detected SimpleFIN (raw Bridge response, v2): 1 account(s), 2 transaction(s)");
    assert_eq!(v1.stdout, v2.stdout);
    assert_eq!(
        v1.stdout,
        "2026-11-20 * \"Corner Grocer\" \"CORNER GROCER #12\" ^simplefin-acct/TRN-0001\n  \
         rledger-transacted: 2026-11-19\n  Assets:Account   -42.10 USD\n  Expenses:Unknown\n\
         2026-11-22 * \"Example Corp\" \"PAYROLL EXAMPLE CORP\" ^simplefin-acct/TRN-0002\n  \
         rledger-transacted: 2026-11-22\n  Assets:Account  2500.00 USD\n  Income:Unknown\n"
    );
}

#[test]
fn test_scenario_02_account_id_with_spaces() {
    let input = scenario("02-account-id-with-spaces").join("response.json");
    // Mapped by the exact id, spaces and all; the link uses the key, which
    // has none.
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:Savings USD\n  simplefin-id: \"Demo Savings\"\n  simplefin-key: \"demo\"\n",
    ));
    let run = dir.extract(&input, &[]).ok();
    assert!(
        run.out().contains("^simplefin-demo/1796889600"),
        "{}",
        run.stdout
    );
    assert_eq!(dir.check_with(&run.stdout).code, 0);
    // Without a key the account is refused, with a key to add (decision 20):
    // a link is permanent, so its key is never derived.
    let run = Dir::new(&ledger(
        "2020-01-01 open Assets:Savings USD\n  simplefin-id: \"Demo Savings\"\n",
    ))
    .extract(&input, &[])
    .failed();
    run.stderr_has(
        "Assets:Savings: `simplefin-key:` is required on every mapped account, since each link \
         it imports carries it and a link is permanent; add e.g. `simplefin-key: \"savings\"`",
    );
    assert_eq!(run.stdout, "");
    // Ids match exactly: a different case is not the account.
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:Savings USD\n  simplefin-id: \"demo savings\"\n  simplefin-key: \"demo\"\n",
    ));
    let run = dir.extract(&input, &[]).ok();
    run.stderr_has("1 simplefin account(s) not mapped: \"Demo Savings\" (Example Savings)");
    assert_eq!(run.stdout, "");
}

const TWO_ACCOUNTS: &str = "2020-01-01 open Assets:Savings USD\n  simplefin-id: \"ACT-A\"\n  \
     simplefin-key: \"a\"\n2020-01-01 open Assets:Checking USD\n  simplefin-id: \"ACT-B\"\n  \
     simplefin-key: \"b\"\n";

#[test]
fn test_scenario_03_same_id_in_two_accounts_is_not_a_duplicate() {
    let input = scenario("03-same-id-two-accounts").join("response.json");
    let dir = Dir::new(&ledger(TWO_ACCOUNTS));
    let run = dir.extract(&input, &[]).ok();
    assert!(
        run.out().contains("^simplefin-a/1796889600"),
        "{}",
        run.stdout
    );
    assert!(
        run.out().contains("^simplefin-b/1796889600"),
        "{}",
        run.stdout
    );
    // With account A's entry already in the ledger, B's still imports.
    let a_entry: String = entries(&run.stdout)
        .into_iter()
        .find(|e| e.contains("^simplefin-a/"))
        .unwrap();
    dir.append(&a_entry);
    let again = dir.extract(&input, &[]).ok();
    assert!(
        again.out().contains("^simplefin-b/1796889600"),
        "{}",
        again.stdout
    );
    assert!(!again.out().contains("^simplefin-a/"), "{}", again.stdout);
    again.stderr_has("Assets:Savings: 1 already imported (id link)");
}

#[test]
fn test_scenario_04_rotated_id_is_flagged_not_duplicated() {
    let dir = Dir::new(&one_account("ACT-0001", ""));
    let first = dir
        .extract(&scenario("04-id-rotation").join("snapshot-1.json"), &[])
        .ok();
    assert!(first.out().contains("^simplefin-acct/TRN-aaaa-1"));
    dir.append(&first.stdout);
    let second = dir
        .extract(&scenario("04-id-rotation").join("snapshot-2.json"), &[])
        .ok();
    // Neither a second copy nor a silent drop: skipped, and flagged.
    assert_eq!(second.stdout, "");
    second.stderr_has(
        "skipped 2026-11-10 \"Pixel Streaming Svc\" \"PIXEL STREAMING SVC\" -19.99 USD",
    );
    second.stderr_has(
        "-- check: the feed id changed from ^simplefin-acct/TRN-aaaa-1 to ^simplefin-acct/TRN-bbbb-9",
    );
    // Decision 18: the existing entry gains the new link, and nothing else
    // changes. Shown as a diff; written with --update-existing.
    let before = std::fs::read_to_string(dir.ledger_path()).unwrap();
    second.stderr_has("+2026-11-10 * \"Pixel Streaming Svc\" \"PIXEL STREAMING SVC\" ^simplefin-acct/TRN-aaaa-1 ^simplefin-acct/TRN-bbbb-9");
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        before,
        "dry run"
    );
    dir.extract(
        &scenario("04-id-rotation").join("snapshot-2.json"),
        &["--update-existing"],
    )
    .ok()
    .stderr_has("Updated 1 existing entry in place");
    let expected = before.replacen(
        "^simplefin-acct/TRN-aaaa-1\n",
        "^simplefin-acct/TRN-aaaa-1 ^simplefin-acct/TRN-bbbb-9\n",
        1,
    );
    assert_ne!(expected, before);
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        expected
    );
    // Idempotent: the next run finds the new link and changes nothing.
    let third = dir
        .extract(
            &scenario("04-id-rotation").join("snapshot-2.json"),
            &["--update-existing"],
        )
        .ok();
    assert!(
        !third.stderr.contains("In-place updates"),
        "{}",
        third.stderr
    );
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        expected
    );
}

#[test]
fn test_scenario_05_mirror_transaction_imports_on_both_accounts() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:Checking USD\n  simplefin-id: \"ACT-CHK\"\n  simplefin-key: \"chk\"\n\
         2020-01-01 open Assets:Savings USD\n  simplefin-id: \"ACT-SAVINGS\"\n  simplefin-key: \"savings\"\n",
    ));
    let run = dir
        .extract(
            &scenario("05-mirror-transaction").join("response.json"),
            &[],
        )
        .ok();
    assert!(
        run.out().contains("Assets:Checking 3157.00 USD"),
        "{}",
        run.stdout
    );
    assert!(
        run.out().contains("Assets:Savings 3157.00 USD"),
        "{}",
        run.stdout
    );
    assert!(run.out().contains("^simplefin-savings/TRN-w-1-mirror"));
}

#[test]
fn test_scenario_06_wrong_sign_with_and_without_invert() {
    let input = scenario("06-wrong-sign").join("response.json");
    let card = |extra: &str| {
        ledger(&format!(
            "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"ACT-CC\"\n  simplefin-key: \"card\"\n{extra}"
        ))
    };
    let as_is = Dir::new(&card("")).extract(&input, &[]).ok();
    assert!(
        as_is.out().contains("Liabilities:Card 75.20 USD"),
        "{}",
        as_is.stdout
    );
    assert!(as_is.out().contains("Liabilities:Card -200.00 USD"));
    let dir = Dir::new(&card("  simplefin-invert: TRUE\n"));
    let inverted = dir.extract(&input, &[]).ok();
    assert!(
        inverted.out().contains("Liabilities:Card -75.20 USD"),
        "{}",
        inverted.stdout
    );
    assert!(inverted.out().contains("Liabilities:Card 200.00 USD"));
    // The balance is negated too, so it agrees with the negated entries.
    inverted.stderr_has("Liabilities:Card agrees with the feed's balance of 124.80 USD");
}

#[test]
fn test_scenario_07_missing_and_url_currency() {
    let input = scenario("07-currency-missing-and-url").join("response.json");
    let accounts = |nocur: &str, pts: &str| {
        ledger(&format!(
            "2020-01-01 open Assets:Spending\n  simplefin-id: \"ACT-NOCUR\"\n  simplefin-key: \"spending\"\n{nocur}\
             2020-01-01 open Assets:Points\n  simplefin-id: \"ACT-PTS\"\n  simplefin-key: \"points\"\n{pts}"
        ))
    };
    // No silent default: an error naming each account.
    let run = Dir::new(&accounts("", "")).extract(&input, &[]).failed();
    run.stderr_has("Assets:Spending: simplefin account \"ACT-NOCUR\" (Spending) has no usable currency (it gives \"\")");
    // Both fixes are named.
    run.stderr_has(
        "add `simplefin-currency: \"…\"` to the `open` of Assets:Spending, or `simplefin-ignore: TRUE` to skip it",
    );
    run.stderr_has(
        "Assets:Points: simplefin account \"ACT-PTS\" (Rewards Points) has no usable currency \
         (it gives \"https://example-bank.test/currency/points\")",
    );
    assert_eq!(run.stdout, "");
    // Mapped with `simplefin-currency:`.
    let run = Dir::new(&accounts(
        "  simplefin-currency: \"USD\"\n",
        "  simplefin-currency: \"PTS\"\n",
    ))
    .extract(&input, &[])
    .ok();
    assert!(
        run.out().contains("Assets:Spending -9.00 USD"),
        "{}",
        run.stdout
    );
    assert!(
        run.out().contains("Assets:Points 120 PTS"),
        "{}",
        run.stdout
    );
    // An invalid commodity is refused; an ignored account needs none.
    let run = Dir::new(&accounts(
        "  simplefin-ignore: TRUE\n",
        "  simplefin-currency: \"pts\"\n",
    ))
    .extract(&input, &[])
    .failed();
    run.stderr_has("Assets:Points: `simplefin-currency: \"pts\"` is not a valid commodity");
    assert!(!run.stderr.contains("Assets:Spending:"), "{}", run.stderr);
}

#[test]
fn test_scenario_08_truncated_description_is_kept() {
    let run = Dir::new(&one_account("ACT-0001", ""))
        .extract(
            &scenario("08-truncated-description").join("response.json"),
            &[],
        )
        .ok();
    assert!(
        run.out()
            .contains("\"Riverside Groce\" \"WITHDRAWAL 11/05 RIVERSIDE GROCE\""),
        "{}",
        run.stdout
    );
}

#[test]
fn test_scenario_09_pending_lifecycle() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"ACT-CC\"\n  simplefin-key: \"card\"\n",
    ));
    let pending = scenario("09-pending-lifecycle").join("snapshot-1-pending.json");
    // Skipped by default.
    let run = dir.extract(&pending, &[]).ok();
    assert_eq!(run.stdout, "");
    // One note for the reason, as a CSV's skipped rows get (#3398), naming
    // the transactions by their ids.
    run.stderr_has(
        "note: skipped 2 pending transactions (TRN-pend-1, TRN-hold-1); --include-pending keeps them, flagged `!`\n",
    );
    // Kept with --include-pending: flagged `!`, dated by the purchase, and
    // marked `rledger-pending: TRUE` (decision 24).
    let run = dir.extract(&pending, &["--include-pending"]).ok();
    assert_eq!(
        run.stdout.matches("  rledger-pending: TRUE\n").count(),
        2,
        "{}",
        run.stdout
    );
    assert!(
        run.stdout.starts_with(
            "2026-11-20 ! \"Hotel Example Auth Hold\" \"HOTEL EXAMPLE AUTH HOLD\" ^simplefin-card/TRN-hold-1\n"
        ),
        "{}",
        run.stdout
    );
    assert!(
        run.out().contains(
            "2026-12-07 ! \"Northwind Fuel 42\" \"NORTHWIND FUEL 42\" ^simplefin-card/TRN-pend-1\n rledger-transacted: 2026-12-07\n"
        ),
        "{}",
        run.stdout
    );
    dir.append(&run.stdout);
    // The fuel charge posts under a new id: matched to its pending entry and
    // flagged, never a second copy. The hotel hold never posts.
    let posted = dir
        .extract(
            &scenario("09-pending-lifecycle").join("snapshot-2-posted.json"),
            &[],
        )
        .ok();
    assert_eq!(posted.stdout, "");
    posted.stderr_has("1 as the posted form of a pending entry");
    posted.stderr_has(
        "-- the existing entry is still pending, dated by its purchase; it posted on 2026-12-09",
    );
    // Shown as an in-place update, not applied without --update-existing.
    posted.stderr_has("Dry run: ");
    // Applied: the fuel charge takes its posting date, `*` and the new link,
    // and loses the importer's pending marker (decision 24); the hotel hold,
    // which never posted, keeps its marker.
    dir.extract(
        &scenario("09-pending-lifecycle").join("snapshot-2-posted.json"),
        &["--update-existing"],
    )
    .ok()
    .stderr_has("Updated 1 existing entry in place");
    let ledger = std::fs::read_to_string(dir.ledger_path()).unwrap();
    let fuel = entries(&ledger)
        .into_iter()
        .find(|e| e.contains("TRN-pend-1"))
        .unwrap();
    assert!(
        fuel.starts_with("2026-12-09 * \"Northwind Fuel 42\" \"NORTHWIND FUEL 42\" ^simplefin-card/TRN-pend-1 ^simplefin-card/TRN-post-77\n"),
        "{fuel}"
    );
    assert!(!fuel.contains("rledger-pending"), "{fuel}");
    let hold = entries(&ledger)
        .into_iter()
        .find(|e| e.contains("TRN-hold-1"))
        .unwrap();
    assert!(hold.contains("rledger-pending: TRUE"), "{hold}");
}

#[test]
fn test_scenario_10_timestamps() {
    let input = scenario("10-timestamps").join("response.json");
    let dir = Dir::new(&one_account("ACT-0001", ""));
    let date_of = |run: &Run, id: &str| -> String {
        run.stdout
            .lines()
            .find(|l| l.contains(id))
            .unwrap_or_else(|| panic!("{id} not in\n{}", run.stdout))[..10]
            .to_string()
    };
    let utc = dir.extract(&input, &[]).ok();
    assert_eq!(date_of(&utc, "TRN-ts1"), "2026-11-30");
    assert_eq!(date_of(&utc, "TRN-ts2"), "2026-12-01");
    assert_eq!(date_of(&utc, "TRN-ts3"), "2026-12-01");
    // A future-dated transaction and balance date import, with a warning.
    assert_eq!(date_of(&utc, "TRN-ts4"), "2026-12-11");
    utc.stderr_has(
        "transaction \"TRN-ts4\" on Assets:Account is dated 2026-12-11, after today (2026-12-10)",
    );
    utc.stderr_has("the balance of Assets:Account (974.00 USD) is dated 2026-12-12, after today");
    // 04:00Z is the previous day in US zones; 23:30Z the next day east of UTC.
    let new_york = dir
        .extract(&input, &["--timezone", "America/New_York"])
        .ok();
    assert_eq!(date_of(&new_york, "TRN-ts1"), "2026-11-30");
    assert_eq!(date_of(&new_york, "TRN-ts2"), "2026-11-30");
    let paris = dir.extract(&input, &["--timezone", "+01:00"]).ok();
    assert_eq!(date_of(&paris, "TRN-ts3"), "2026-12-02");
}

#[test]
fn test_scenario_11_window_uses_posted_dates() {
    let run = Dir::new(&one_account("ACT-0001", ""))
        .extract(
            &scenario("11-window-transacted-vs-posted").join("response.json"),
            &[],
        )
        .ok();
    assert!(
        run.stdout.starts_with(
            "2026-11-03 * \"Bean There Coffee\" \"BEAN THERE COFFEE\" ^simplefin-acct/TRN-w1\n  rledger-transacted: 2026-10-31\n"
        ),
        "{}",
        run.stdout
    );
}

#[test]
fn test_scenario_12_zero_amount_skipped_and_holdings_parse() {
    let run = Dir::new(&one_account("ACT-INV", ""))
        .extract(
            &scenario("12-zero-amount-investment").join("response.json"),
            &[],
        )
        .ok();
    assert_eq!(run.stdout, "");
    run.stderr_has("note: skipped 1 zero-amount transaction (TRN-z1): they move no money\n");
    run.stderr_has("No transactions to import");
}

#[test]
fn test_scenario_13_partial_errors_and_optional_fields() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:Checking USD\n  simplefin-id: \"ACT-OK\"\n  simplefin-key: \"ok\"\n\
         2020-01-01 open Assets:Union USD\n  simplefin-id: \"ACT-UNION\"\n  simplefin-key: \"union\"\n",
    ));
    let run = dir
        .extract(
            &scenario("13-optional-fields-and-partial-errors").join("response.json"),
            &[],
        )
        .ok();
    assert!(
        run.out().contains("Assets:Checking -3.50 USD"),
        "{}",
        run.stdout
    );
    run.stderr_has(
        "warning: simplefin reported an error: [con.auth] Authentication required (connection CON-EXAMPLE-2)",
    );
    run.stderr_has(
        "warning: simplefin says: Provide a 'start-date' parameter to receive transactions prior to yesterday",
    );
    run.stderr_has(
        "Assets:Union (simplefin-id: \"ACT-UNION\") is not in this snapshot, so it was not refreshed; \
         simplefin reported errors for connection(s) CON-EXAMPLE-2",
    );
}

#[test]
fn test_scenario_14_cli_literal_newline_is_read_and_reported() {
    let input = scenario("14-cli-literal-newline").join("transactions_ACT-0001.json");
    let run = Dir::new(&one_account("ACT-0001", ""))
        .extract(&input, &[])
        .ok();
    run.stderr_has("Detected SimpleFIN (CLI layout, v1, one account file)");
    run.stderr_has(&format!(
        "{}:3: a line break inside a JSON string was read as a space",
        input.display()
    ));
}

// ---------------------------------------------------------------------------
// Mapping, opt-out, detection
// ---------------------------------------------------------------------------

#[test]
fn test_unmapped_account_is_reported_and_mapped_one_imports() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:Savings USD\n  simplefin-id: \"ACT-A\"\n  simplefin-key: \"a\"\n",
    ));
    let input = scenario("03-same-id-two-accounts").join("response.json");
    let run = dir.extract(&input, &[]).ok();
    // One summary line, the same every run (finding 12) ...
    run.stderr_has(
        "warning: 1 simplefin account(s) not mapped: \"ACT-B\" (Checking); add \
         `simplefin-ignore: TRUE` to silence; -v lists what to add to import each",
    );
    assert!(!run.stderr.contains("to import it, add"), "{}", run.stderr);
    // ... and `-v` lists each with what to add.
    let verbose = dir.extract(&input, &["-v"]).ok();
    assert!(
        run.out().contains("Assets:Savings -50.00 USD"),
        "{}",
        run.stdout
    );
    assert!(!run.out().contains("-12.00"), "{}", run.stdout);
    verbose.stderr_has(
        "note: simplefin account \"ACT-B\" (Checking) with 1 transaction(s) is not mapped to a \
         ledger account; to import it, add `simplefin-id: \"ACT-B\"` to its `open`",
    );
}

#[test]
fn test_closed_or_ignored_account_produces_nothing() {
    let input = scenario("03-same-id-two-accounts").join("response.json");
    let run = Dir::new(&ledger(&format!(
        "{TWO_ACCOUNTS}  simplefin-ignore: TRUE\n2025-01-01 close Assets:Savings\n"
    )))
    .extract(&input, &[])
    .ok();
    assert_eq!(run.stdout, "");
    run.stderr_has("maps to Assets:Savings, which is closed on 2025-01-01: nothing imported");
    run.stderr_has("maps to Assets:Checking, which is `simplefin-ignore: TRUE`: nothing imported");
}

#[test]
fn test_key_collision_is_an_error() {
    let run = Dir::new(&ledger(
        "2020-01-01 open Assets:Savings USD\n  simplefin-id: \"ACT-A\"\n  simplefin-key: \"x\"\n\
         2020-01-01 open Assets:Checking USD\n  simplefin-id: \"ACT-B\"\n  simplefin-key: \"x\"\n",
    ))
    .extract(
        &scenario("03-same-id-two-accounts").join("response.json"),
        &[],
    )
    .failed();
    run.stderr_has(
        "the link key \"x\" is used by more than one account: Assets:Checking, Assets:Savings",
    );
}

#[test]
fn test_forced_with_importer_flag_reports_what_is_wrong() {
    let dir = Dir::new(&ledger(""));
    let csv = dir.dir.path().join("bank.csv");
    std::fs::write(&csv, "Date,Description,Amount\n2024-01-01,x,1\n").unwrap();
    let run = dir.extract(&csv, &["-i", "simplefin"]).failed();
    run.stderr_has("was read as SimpleFIN because it was forced, but it is not one");
    run.stderr_has("bank.csv:1:1: invalid JSON");
}

#[test]
fn test_balance_flag_is_refused() {
    Dir::new(&one_account("ACT-0001", ""))
        .extract(
            &scenario("01-v1-and-v2-same-data").join("v1.json"),
            &["--balance", "1.00"],
        )
        .failed()
        .stderr_has("a SimpleFIN feed never produces one");
}

#[test]
fn test_importers_toml_entry_sets_timezone_and_rules() {
    let dir = Dir::new(&one_account("ACT-0001", "2020-01-01 open Expenses:Food\n"));
    std::fs::write(
        dir.dir.path().join("importers.toml"),
        "[[importers]]\nname = \"bridge\"\ntype = \"simplefin\"\ntimezone = \"America/New_York\"\n\
         [importers.mappings]\n\"GROCER\" = \"Expenses:Food\"\n",
    )
    .unwrap();
    let input = scenario("10-timestamps").join("response.json");
    // No --timezone: the entry's zone applies (04:00Z on 2026-12-01 is
    // 2026-11-30 in New York; in UTC it would be 2026-12-01).
    let mut args: Vec<String> = vec![
        "extract".into(),
        input.display().to_string(),
        "--existing".into(),
        dir.ledger_path().display().to_string(),
        "--today".into(),
        TODAY.into(),
    ];
    let run = dir.run(&args).ok();
    assert!(
        run.out().contains("2026-11-30 * \"Four Am Utc\""),
        "{}",
        run.stdout
    );
    // The entry's mappings categorize.
    let grocer = scenario("01-v1-and-v2-same-data").join("v1.json");
    args[1] = grocer.display().to_string();
    let run = dir.run(&args).ok();
    assert!(run.out().contains(" Expenses:Food\n"), "{}", run.stdout);
}

// ---------------------------------------------------------------------------
// The fake dataset: both shapes, order, re-import, pinned output
// ---------------------------------------------------------------------------

#[test]
fn test_both_shapes_give_identical_entries() {
    let dir = Dir::new(&dataset_ledger());
    let raw = dir.extract(&raw_dataset(), &[]).ok();
    let cli = dir.extract(&cli_dataset(), &[]).ok();
    raw.stderr_has(
        "Detected SimpleFIN (raw Bridge response, v1): 10 account(s), 185 transaction(s)",
    );
    cli.stderr_has(
        "Detected SimpleFIN (CLI layout, v1, 10 account file(s) and accounts.json): \
         10 account(s), 185 transaction(s)",
    );
    assert_eq!(raw.stdout, cli.stdout);
    // Without accounts.json (no available balance), still the same entries.
    let no_accounts_json = tempfile::tempdir().unwrap();
    for entry in std::fs::read_dir(cli_dataset()).unwrap() {
        let path = entry.unwrap().path();
        if path.file_name().unwrap() != "accounts.json" {
            std::fs::copy(
                &path,
                no_accounts_json.path().join(path.file_name().unwrap()),
            )
            .unwrap();
        }
    }
    let files_only = dir.extract(no_accounts_json.path(), &[]).ok();
    assert_eq!(raw.stdout, files_only.stdout);
    // The soft checks agree in every shape.
    assert!(
        !raw.stderr.contains("FEED_BALANCE_MISMATCH")
            && !raw.stderr.contains("with this import, but the feed says"),
        "{}",
        raw.stderr
    );
    assert!(
        !cli.stderr.contains("with this import, but the feed says"),
        "{}",
        cli.stderr
    );
}

/// The raw dataset with every account's transactions, and the accounts
/// themselves, reordered by `reorder`.
fn reordered(reorder: impl Fn(&mut Vec<serde_json::Value>)) -> String {
    let mut value: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(raw_dataset()).unwrap()).unwrap();
    let accounts = value["accounts"].as_array_mut().unwrap();
    reorder(accounts);
    for account in accounts {
        reorder(account["transactions"].as_array_mut().unwrap());
    }
    serde_json::to_string_pretty(&value).unwrap()
}

#[test]
fn test_descending_and_unsorted_input_give_the_same_output() {
    let dir = Dir::new(&dataset_ledger());
    let expected = dir.extract(&raw_dataset(), &[]).ok().stdout;
    let descending = dir.dir.path().join("descending.json");
    std::fs::write(&descending, reordered(|v| v.reverse())).unwrap();
    assert_eq!(dir.extract(&descending, &[]).ok().stdout, expected);
    let unsorted = dir.dir.path().join("unsorted.json");
    std::fs::write(
        &unsorted,
        reordered(|v| {
            // A fixed interleaving: odd positions first, then even.
            let (odd, even): (Vec<_>, Vec<_>) =
                v.drain(..).enumerate().partition(|(i, _)| i % 2 == 1);
            v.extend(odd.into_iter().chain(even).map(|(_, x)| x));
        }),
    )
    .unwrap();
    assert_eq!(dir.extract(&unsorted, &[]).ok().stdout, expected);
}

#[test]
fn test_noon_timestamp_keeps_its_date_in_every_zone() {
    let input = scenario("10-timestamps").join("response.json");
    let dir = Dir::new(&one_account("ACT-0001", ""));
    for hours in -10i32..=12 {
        let zone = format!("{}{:02}:00", if hours < 0 { '-' } else { '+' }, hours.abs());
        let run = dir.extract(&input, &["--timezone", &zone]).ok();
        let line = run
            .stdout
            .lines()
            .find(|l| l.contains("TRN-ts1"))
            .unwrap()
            .to_string();
        assert!(line.starts_with("2026-11-30 "), "{zone}: {line}");
    }
}

#[test]
fn test_overlapping_reimport_is_fully_deduplicated() {
    let dir = Dir::new(&dataset_ledger());
    let first = dir.extract(&raw_dataset(), &[]).ok();
    assert_eq!(
        dir.check_with(&first.stdout).code,
        0,
        "{}",
        dir.check_with(&first.stdout).stderr
    );
    dir.append(&first.stdout);
    // The same window again, in the other shape: nothing new.
    let again = dir.extract(&cli_dataset(), &[]).ok();
    assert_eq!(again.stdout, "");
    again.stderr_has("Nothing to write");
    assert!(
        !again.stderr.contains("by date, amount and text, "),
        "{}",
        again.stderr
    );
    // Every balance still agrees once the import is in the ledger.
    assert!(
        !again.stderr.contains("but the feed says"),
        "{}",
        again.stderr
    );
}

#[test]
fn test_dataset_extract_output_is_pinned() {
    let dir = Dir::new(&dataset_ledger());
    let run = dir.extract(&raw_dataset(), &[]).ok();
    insta::assert_snapshot!("simplefin_dataset_extract", run.stdout);
    // The report, with the temp dir's path taken out.
    let report = run
        .stderr
        .replace(&dir.dir.path().display().to_string(), "<dir>")
        .replace(&raw_dataset().display().to_string(), "<raw>");
    insta::assert_snapshot!("simplefin_dataset_extract_report", report);
}

// ---------------------------------------------------------------------------
// Decision 18: in-place updates of pending entries that posted
// ---------------------------------------------------------------------------

/// The scenario 09 card, with the fuel charge imported while pending and
/// then categorized by the user: the contra split over two accounts, the
/// payee edited, a tag, user metadata and comments. It still carries the
/// importer's pending marker (decision 24). `flag` is its flag.
fn categorized_pending(flag: char) -> String {
    format!(
        "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"ACT-CC\"\n  simplefin-key: \"card\"\n\
         2020-01-01 open Expenses:Auto:Fuel\n2020-01-01 open Expenses:Food\n\
         2020-01-01 open Expenses:Unknown\n\n\
         ; the user's own comment\n\
         2026-12-07 {flag} \"Northwind\" \"NORTHWIND FUEL 42\" #roadtrip ^simplefin-card/TRN-pend-1 ; my note\n  \
           rledger-transacted: 2026-12-07\n  \
           rledger-pending: TRUE\n  \
           receipt: \"scanned\"\n  \
           Liabilities:Card    -88.00 USD\n  \
           Expenses:Auto:Fuel   70.00 USD\n  \
           Expenses:Food        18.00 USD ; snacks\n"
    )
}

/// `original` after the update: the header's date, flag and new link, and
/// the marker line gone; every other byte the same.
fn posted(original: &str, flag: char) -> String {
    let updated = original.replacen(
        &format!(
            "2026-12-07 {flag} \"Northwind\" \"NORTHWIND FUEL 42\" #roadtrip ^simplefin-card/TRN-pend-1 ; my note\n"
        ),
        &format!("2026-12-09 *{POSTED_HEADER_TAIL}"),
        1,
    );
    let updated = updated.replacen("  rledger-pending: TRUE\n", "", 1);
    assert_ne!(updated, original);
    updated
}

const POSTED_HEADER_TAIL: &str = " \"Northwind\" \"NORTHWIND FUEL 42\" #roadtrip \
     ^simplefin-card/TRN-pend-1 ^simplefin-card/TRN-post-77 ; my note\n";

#[test]
fn test_pending_entry_that_posted_is_updated_in_place_keeping_the_users_work() {
    let original = categorized_pending('!');
    let dir = Dir::new(&original);
    let input = scenario("09-pending-lifecycle").join("snapshot-2-posted.json");

    // Dry run by default: the diff is shown, nothing is written.
    let dry = dir.extract(&input, &[]).ok();
    assert_eq!(dry.stdout, "");
    dry.stderr_has(&format!("+2026-12-09 *{POSTED_HEADER_TAIL}"));
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original
    );

    // Written: only the header's date, flag and the added link change, and
    // the importer's marker line goes; every other byte (postings, split,
    // payee, tag, the user's metadata, comments) is kept.
    dir.extract(&input, &["--update-existing"])
        .ok()
        .stderr_has("Updated 1 existing entry in place");
    let expected = posted(&original, '!');
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        expected
    );
    assert_eq!(dir.check_with("").code, 0, "{}", dir.check_with("").stderr);

    // Idempotent: the posted entry now carries the new link, so a second run
    // matches it by id and changes nothing.
    let again = dir.extract(&input, &["--update-existing"]).ok();
    assert!(
        !again.stderr.contains("In-place updates"),
        "{}",
        again.stderr
    );
    again.stderr_has("Liabilities:Card: 1 already imported (id link)");
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        expected
    );
}

#[test]
fn test_pending_entry_whose_flag_the_user_set_keeps_it() {
    // The importer wrote `!`; the user has since marked it `*`. The marker,
    // not the flag, says it is pending (decision 24): the date and the link
    // change, the marker goes, and the user's flag stays.
    let original = categorized_pending('*');
    let dir = Dir::new(&original);
    dir.extract(
        &scenario("09-pending-lifecycle").join("snapshot-2-posted.json"),
        &["--update-existing"],
    )
    .ok();
    let expected = posted(&original, '*');
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        expected
    );
}

#[test]
fn test_changed_amount_is_not_a_pending_match() {
    // A tip changed the amount: matching stays exact, so the posted charge
    // imports as a new entry and the pending one is left as it is.
    let original = categorized_pending('!')
        .replace("-88.00 USD", "-80.00 USD")
        .replace(
            "Expenses:Auto:Fuel   70.00 USD",
            "Expenses:Auto:Fuel   62.00 USD",
        );
    let dir = Dir::new(&original);
    let run = dir
        .extract(
            &scenario("09-pending-lifecycle").join("snapshot-2-posted.json"),
            &["--update-existing"],
        )
        .ok();
    assert!(
        run.out().contains("^simplefin-card/TRN-post-77"),
        "{}",
        run.stdout
    );
    assert!(!run.stderr.contains("In-place updates"), "{}", run.stderr);
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original
    );
}

#[test]
fn test_unmarked_entry_never_matches_as_pending() {
    // The same entry without the marker (imported already posted, or before
    // decision 24): it is not taken for the pending charge, whatever its flag
    // and date, so it is never updated in place. It falls through to the
    // ordinary duplicate check: the same card and amount two days apart is a
    // near-date possible duplicate (decision 25), not imported and flagged.
    let original = categorized_pending('!').replacen("  rledger-pending: TRUE\n", "", 1);
    let dir = Dir::new(&original);
    let run = dir
        .extract(
            &scenario("09-pending-lifecycle").join("snapshot-2-posted.json"),
            &["--update-existing"],
        )
        .ok();
    assert_eq!(run.stdout, "");
    run.stderr_has("-- check: possible duplicate of 2026-12-07 \"Northwind | NORTHWIND FUEL 42\"");
    assert!(!run.stderr.contains("In-place updates"), "{}", run.stderr);
    assert!(
        !run.stderr.contains("posted form of a pending"),
        "{}",
        run.stderr
    );
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original
    );
}

#[test]
fn test_only_the_marked_one_of_two_identical_charges_is_updated() {
    // Two identical fuel charges bought the same day: one was imported
    // already posted that day (no marker) and categorized; the other is
    // still pending (marked). When the pending one posts, the update goes to
    // the marked entry only.
    let posted_same_day = "\n2026-12-07 * \"Northwind\" \"NORTHWIND FUEL 42\" ^simplefin-card/TRN-early\n  \
         rledger-transacted: 2026-12-07\n  \
         Liabilities:Card    -88.00 USD\n  \
         Expenses:Auto:Fuel   88.00 USD\n";
    let original = format!("{}{posted_same_day}", categorized_pending('!'));
    let dir = Dir::new(&original);
    dir.extract(
        &scenario("09-pending-lifecycle").join("snapshot-2-posted.json"),
        &["--update-existing"],
    )
    .ok()
    .stderr_has("Updated 1 existing entry in place");
    let written = std::fs::read_to_string(dir.ledger_path()).unwrap();
    assert_eq!(written, posted(&original, '!'));
    assert!(written.ends_with(posted_same_day), "{written}");
}

// ---------------------------------------------------------------------------
// Decision 25 and the re-run report (preview findings 1, 3 and 4)
// ---------------------------------------------------------------------------

/// The near-date fixture: a card bought from on the 17th, posted the 18th
/// (`TRN-b2`, -60.00), and a checking account.
fn near_date_feed() -> PathBuf {
    common::test_fixtures_dir().join("simplefin/near-date")
}

/// Both accounts mapped, and the card purchase entered by hand two days
/// after the feed's posting date, with no link. `extra` is appended.
fn near_date_ledger(extra: &str) -> String {
    format!(
        "2020-01-01 open Assets:Bank:Checking USD\n  simplefin-id: \"ACT-aaaa\"\n  simplefin-key: \"bank-a-chk\"\n\
         2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"ACT-bbbb\"\n  simplefin-key: \"bank-b-card\"\n\
         2020-01-01 open Equity:Opening\n2020-01-01 open Expenses:Unknown\n\
         2026-09-30 * \"Opening\"\n  Assets:Bank:Checking  1025.00 USD\n  Equity:Opening\n\
         2026-11-20 * \"Bookstore purchase\"\n  Liabilities:Card  -60.00 USD\n  Expenses:Unknown\n{extra}"
    )
}

#[test]
fn test_near_dated_duplicate_is_not_imported_and_is_flagged() {
    let dir = Dir::new(&near_date_ledger(""));
    let run = dir.extract(&near_date_feed(), &[]).ok();
    // TRN-b2 is the hand entry, two days off: not imported, and said so.
    assert!(!run.stdout.contains("TRN-b2"), "{}", run.stdout);
    assert!(
        run.out().contains("^simplefin-bank-b-card/TRN-b1"),
        "{}",
        run.stdout
    );
    run.stderr_has(
        "2026-11-18 \"Bookstore\" \"BOOKSTORE 3\" -60.00 USD -- check: possible duplicate of \
         2026-11-20 \"Bookstore purchase\" ledger.beancount:12 (dates 2 day(s) apart) — not \
         imported; use --force-import TRN-b2 to import it",
    );
    // With it left out, the ledger agrees with the feed's card balance.
    run.stderr_has("note: Liabilities:Card agrees with the feed's balance of -100.00 USD");
    assert!(!run.stderr.contains("but the feed says"), "{}", run.stderr);

    // --date-tolerance 0 is the old same-date rule: imported, and the
    // balance check shows the double count.
    let lax = dir
        .extract(&near_date_feed(), &["--date-tolerance", "0"])
        .ok();
    assert!(lax.stdout.contains("TRN-b2"), "{}", lax.stdout);
    lax.stderr_has("Liabilities:Card holds -160.00 USD at the end of 2026-12-09 with this import");
}

#[test]
fn test_two_different_charges_two_days_apart_are_flagged_then_forced() {
    // A charge imported from an earlier feed (its own id), and a genuinely
    // different one of the same amount two days later: flagged, not
    // imported, until --force-import brings it in.
    let earlier = "2026-11-16 * \"Bookstore\" \"BOOKSTORE 3\" ^simplefin-bank-b-card/TRN-b0\n  \
                   rledger-transacted: 2026-11-16\n  Liabilities:Card  -60.00 USD\n  Expenses:Unknown\n";
    let ledger = near_date_ledger(earlier).replace(
        "2026-11-20 * \"Bookstore purchase\"\n  Liabilities:Card  -60.00 USD\n  Expenses:Unknown\n",
        "",
    );
    let dir = Dir::new(&ledger);
    let flagged = dir.extract(&near_date_feed(), &[]).ok();
    assert!(!flagged.stdout.contains("TRN-b2"), "{}", flagged.stdout);
    flagged.stderr_has("possible duplicate of 2026-11-16 \"Bookstore | BOOKSTORE 3\"");
    flagged.stderr_has("use --force-import TRN-b2 to import it");

    let forced = dir
        .extract(&near_date_feed(), &["--force-import", "TRN-b2"])
        .ok();
    assert!(
        forced.out().contains("^simplefin-bank-b-card/TRN-b2"),
        "{}",
        forced.stdout
    );
    forced.stderr_has("note: importing TRN-b2 on Liabilities:Card as asked (--force-import)");
    // An id the feed does not have is said so.
    dir.extract(&near_date_feed(), &["--force-import", "TRN-nope"])
        .ok()
        .stderr_has("--force-import TRN-nope: no transaction of this import has that id");
}

#[test]
fn test_rerun_reports_id_link_matches_as_one_line_per_account() {
    let dir = Dir::new(&near_date_ledger(""));
    let first = dir.extract(&near_date_feed(), &[]).ok();
    dir.append(&first.stdout);
    let again = dir.extract(&near_date_feed(), &[]).ok();
    again.stderr_has("Assets:Bank:Checking: 1 already imported (id link)\n");
    again.stderr_has("Liabilities:Card: 1 already imported (id link)\n");
    assert!(!again.stderr.contains("skipped "), "{}", again.stderr);
    // The near-date one is still listed: it is the one worth reviewing.
    again.stderr_has("use --force-import TRN-b2 to import it");
    // -v lists every id-link match, as before.
    let verbose = dir.extract(&near_date_feed(), &["-v"]).ok();
    verbose.stderr_has(
        "  skipped 2026-11-09 \"Coffee Shop\" \"COFFEE SHOP 7\" -40.00 USD (same id link \
         ^simplefin-bank-b-card/TRN-b1;",
    );
}

#[test]
fn test_balance_wording_when_nothing_new_is_imported() {
    // Nothing new to write, and the ledger is 5.00 off the feed: the warning
    // speaks of the ledger, not of an import that did not happen.
    let dir = Dir::new(&near_date_ledger(""));
    let first = dir.extract(&near_date_feed(), &[]).ok();
    dir.append(&first.stdout);
    dir.append("2026-11-25 * \"Snack\"\n  Liabilities:Card  -5.00 USD\n  Expenses:Unknown\n");
    let run = dir.extract(&near_date_feed(), &[]).ok();
    run.stderr_has("Nothing to write");
    run.stderr_has(
        "warning: the ledger holds -105.00 USD on Liabilities:Card at the end of 2026-12-09, \
         but the feed says -100.00 USD (difference -5.00)",
    );
    assert!(!run.stderr.contains("with this import"), "{}", run.stderr);
}

#[test]
fn test_verify_feed_gives_each_account_its_own_window_on_a_cli_layout_feed() {
    // `verify --feed` reads the feed through the converter's parser
    // (`simplefin_window::window_of`): on a CLI-layout directory, the
    // checking account's window starts at its own earliest posting (the
    // 27th), not at the card's (the 9th).
    let ledger = near_date_ledger(
        "2026-10-30 document Assets:Bank:Checking \"stmt.json\" ^stmt-chk-2026-10\n  \
           rledger-statement-start: 2026-10-01\n\
         2026-10-31 balance Assets:Bank:Checking  1025.00 USD\n  \
           rledger-statement: \"stmt-chk-2026-10\"\n",
    );
    let dir = Dir::new(&ledger);
    std::fs::write(
        dir.dir.path().join("stmt.json"),
        r#"{"version":"rustledger-record/0.1-draft","kind":"statement",
            "account":{"source":"pdf","account":"CHK-0001"},
            "period":{"start":"2026-10-01","end":"2026-10-30"},
            "opening_balance":{"amount":"1025.00","currency":"USD"},
            "closing_balance":{"amount":"1025.00","currency":"USD"},"lines":[]}"#,
    )
    .unwrap();
    let run = dir.run(&[
        "verify".into(),
        dir.ledger_path().display().to_string(),
        "--account".into(),
        "Assets:Bank:Checking".into(),
        "--feed".into(),
        near_date_feed().display().to_string(),
    ]);
    assert!(
        run.stdout
            .contains("feed: warning: possible gap 2026-10-31..2026-11-26 (window from 2026-11-27, inferred from this account's earliest transaction; a quiet account is normal, so this does not fail)"),
        "{}\n{}",
        run.stdout,
        run.stderr
    );
}

// ---------------------------------------------------------------------------
// Transfers between mapped accounts (decision 29), default contras
// (decision 30), linking a clean text match (decision 31), and where a
// balance mismatch arises (finding 11)
// ---------------------------------------------------------------------------

/// A $300 payment from a mapped checking account to a mapped card, the card
/// credited on the 26th, four days BEFORE the bank debit on the 30th.
fn transfer_feed() -> PathBuf {
    common::test_fixtures_dir().join("simplefin/transfer")
}

const TRANSFER_OPENS: &str = "2020-01-01 open Assets:Bank:Checking USD\n  simplefin-id: \"ACT-dddd\"\n  simplefin-key: \"bank-d-chk\"\n\
     2020-01-01 open Liabilities:CardE USD\n  simplefin-id: \"ACT-eeee\"\n  simplefin-key: \"bank-e-card\"\n";

/// Both accounts mapped, with opening balances the feed's balances agree
/// with; `extra` appended.
fn transfer_ledger(extra: &str) -> String {
    ledger(&format!(
        "{TRANSFER_OPENS}2026-10-01 * \"Opening\"\n  Assets:Bank:Checking  800.00 USD\n  \
         Liabilities:CardE  -300.00 USD\n  Equity:Opening-Balances\n{extra}"
    ))
}

/// The `^transfer-…` links in `text`.
fn transfer_links(text: &str) -> Vec<&str> {
    text.split_whitespace()
        .filter(|w| w.starts_with("^transfer-"))
        .collect()
}

#[test]
fn test_transfer_between_mapped_accounts_is_paired_with_a_shared_link() {
    let dir = Dir::new(&transfer_ledger(""));
    let run = dir.extract(&transfer_feed(), &[]).ok();
    let out = run.out();
    // Two transactions, each on its own date, both against the transfer
    // account, sharing one link; no Income/Expenses:Unknown.
    let links = transfer_links(&out);
    assert_eq!(links.len(), 2, "{out}");
    assert_eq!(links[0], links[1]);
    assert_eq!(
        entries(&out),
        [
            format!(
                "2026-11-26 * \"Payment\" \"ONLINE PAYMENT - THANK YOU\" ^simplefin-bank-e-card/TRN-e1 {}\n \
                 rledger-transacted: 2026-11-26\n Liabilities:CardE 300.00 USD\n Assets:Transfers\n",
                links[0]
            ),
            format!(
                "2026-11-30 * \"Card E\" \"CARD E EPAYMENT ACH PMT\" ^simplefin-bank-d-chk/TRN-d1 {}\n \
                 rledger-transacted: 2026-11-30\n Assets:Bank:Checking -300.00 USD\n Assets:Transfers\n",
                links[0]
            ),
        ]
    );
    run.stderr_has(
        "note: transfer of 300.00 USD from Assets:Bank:Checking on 2026-11-30 to \
         Liabilities:CardE on 2026-11-26: both post to Assets:Transfers",
    );
    // The ledger with the import checks, and the linked-transit lint finds
    // the transfer account netting to zero over the pair.
    dir.append(&run.stdout);
    assert_eq!(dir.check_with("").code, 0, "{}", dir.check_with("").stderr);
    let lint = dir.run(&[
        "lint".into(),
        "linked-transit".into(),
        dir.ledger_path().display().to_string(),
        "--link-prefix".into(),
        "transfer-".into(),
        "--account".into(),
        "Assets:Transfers".into(),
    ]);
    assert_eq!(lint.code, 0, "{}", lint.stderr);
    assert!(
        lint.stdout
            .contains("1 matched, 0 mismatch, 0 missing, 0 ambiguous"),
        "{}",
        lint.stdout
    );
    // A re-run imports nothing and links nothing.
    let again = dir.extract(&transfer_feed(), &[]).ok();
    assert!(!again.stderr.contains("note: transfer"), "{}", again.stderr);
    assert!(!again.stderr.contains("In-place"), "{}", again.stderr);
}

#[test]
fn test_transfer_window_and_account_are_configurable() {
    // Four days apart: outside a 3-day window, so not paired. Unpaired, the
    // card payment still lands in the transfer account (decision 30) and
    // the bank debit in Expenses:Unknown.
    let dir = Dir::new(&transfer_ledger("2020-01-01 open Assets:Clearing\n"));
    let run = dir
        .extract(&transfer_feed(), &["--transfer-window", "3"])
        .ok();
    let out = run.out();
    assert!(transfer_links(&out).is_empty(), "{out}");
    assert!(
        out.contains(" Liabilities:CardE 300.00 USD\n Assets:Transfers\n"),
        "{out}"
    );
    assert!(
        out.contains(" Assets:Bank:Checking -300.00 USD\n Expenses:Unknown\n"),
        "{out}"
    );
    // Another transfer account, by flag ...
    let run = dir
        .extract(&transfer_feed(), &["--transfer-account", "Assets:Clearing"])
        .ok();
    assert_eq!(
        run.out().matches(" Assets:Clearing\n").count(),
        2,
        "{}",
        run.stdout
    );
    // ... or by the importers.toml entry, with its window.
    std::fs::write(
        dir.dir.path().join("importers.toml"),
        "[[importers]]\nname = \"bridge\"\ntype = \"simplefin\"\n\
         transfer_account = \"Assets:Clearing\"\ntransfer_window_days = 3\n",
    )
    .unwrap();
    let run = dir.extract(&transfer_feed(), &[]).ok();
    let out = run.out();
    assert!(transfer_links(&out).is_empty(), "{out}");
    assert!(
        out.contains(" Liabilities:CardE 300.00 USD\n Assets:Clearing\n"),
        "{out}"
    );
    // The flag outranks the entry.
    let run = dir
        .extract(&transfer_feed(), &["--transfer-window", "5"])
        .ok();
    assert_eq!(transfer_links(&run.out()).len(), 2, "{}", run.stdout);
}

#[test]
fn test_transfer_account_not_opened_is_an_error_naming_the_fix() {
    let dir = Dir::new(&format!(
        "2020-01-01 open Expenses:Unknown\n2020-01-01 open Income:Unknown\n{TRANSFER_OPENS}"
    ));
    let run = dir.extract(&transfer_feed(), &[]).failed();
    run.stderr_has(
        "2 entries post to the transfer account Assets:Transfers (a payment onto a liability, \
         or a leg of a transfer between two mapped accounts), but ",
    );
    run.stderr_has(
        "does not open it; add `2026-11-26 open Assets:Transfers` (or any earlier date) to the \
         ledger, or name another account with --transfer-account or `transfer_account` in \
         importers.toml",
    );
    assert_eq!(run.stdout, "");
}

#[test]
fn test_transfer_leg_already_in_the_ledger_gains_the_link_in_place() {
    // The card leg was imported by an earlier run, before the bank leg
    // posted: the bank leg now pairs with it.
    let card = "2026-11-26 * \"Payment\" \"ONLINE PAYMENT - THANK YOU\" ^simplefin-bank-e-card/TRN-e1\n  \
                rledger-transacted: 2026-11-26\n  Liabilities:CardE  300.00 USD\n  Assets:Transfers\n";
    let original = transfer_ledger(card);
    let dir = Dir::new(&original);
    let dry = dir.extract(&transfer_feed(), &[]).ok();
    let links = transfer_links(&dry.stdout);
    assert_eq!(links.len(), 1, "{}", dry.stdout);
    let link = links[0];
    dry.stderr_has(&format!(
        "+2026-11-26 * \"Payment\" \"ONLINE PAYMENT - THANK YOU\" ^simplefin-bank-e-card/TRN-e1 {link}\n"
    ));
    dry.stderr_has("Dry run: ");
    assert!(
        !dry.stderr.contains("TRANSFER_EXISTING_CONTRA"),
        "{}",
        dry.stderr
    );
    assert!(
        !dry.stderr.contains("posts its contra to"),
        "{}",
        dry.stderr
    );
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original
    );

    let run = dir.extract(&transfer_feed(), &["--update-existing"]).ok();
    run.stderr_has("Updated 1 existing entry in place");
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original.replace(
            "^simplefin-bank-e-card/TRN-e1\n",
            &format!("^simplefin-bank-e-card/TRN-e1 {link}\n")
        )
    );
    // The same link a one-run import gives: it depends only on the two ids.
    let fresh = Dir::new(&transfer_ledger(""))
        .extract(&transfer_feed(), &[])
        .ok();
    assert_eq!(transfer_links(&fresh.stdout), [link, link]);
    dir.append(&run.stdout);
    assert_eq!(dir.check_with("").code, 0, "{}", dir.check_with("").stderr);

    // An existing leg whose contra is elsewhere still gains the link, with a
    // warning: extract never rewrites postings.
    let dir = Dir::new(&transfer_ledger(
        &card.replace("  Assets:Transfers", "  Income:Unknown"),
    ));
    dir.extract(&transfer_feed(), &[]).ok().stderr_has(
        "posts its contra to Income:Unknown, not Assets:Transfers; change it to \
         Assets:Transfers so the transfer nets to zero (extract adds only the link)",
    );
}

#[test]
fn test_default_contra_by_account_type_and_its_override() {
    // Only the card is mapped: its payment has no partner, and still goes to
    // the transfer account, not Income:Unknown (decision 30).
    let card_only = "2020-01-01 open Liabilities:CardE USD\n  simplefin-id: \"ACT-eeee\"\n  \
                     simplefin-key: \"bank-e-card\"\n";
    let run = Dir::new(&ledger(card_only))
        .extract(&transfer_feed(), &[])
        .ok();
    assert!(
        run.out()
            .contains(" Liabilities:CardE 300.00 USD\n Assets:Transfers\n"),
        "{}",
        run.stdout
    );
    assert!(transfer_links(&run.stdout).is_empty(), "{}", run.stdout);
    // The account's own override wins over the default.
    let run = Dir::new(&ledger(&format!(
        "{card_only}  simplefin-default-credit: Income:Refunds\n2020-01-01 open Income:Refunds\n"
    )))
    .extract(&transfer_feed(), &[])
    .ok();
    assert!(
        run.out()
            .contains(" Liabilities:CardE 300.00 USD\n Income:Refunds\n"),
        "{}",
        run.stdout
    );
    // An override naming an account the ledger does not open is refused.
    let run = Dir::new(&ledger(&format!(
        "{card_only}  simplefin-default-debit: Expenses:Nowhere\n"
    )))
    .extract(&transfer_feed(), &[])
    .failed();
    run.stderr_has(
        "Liabilities:CardE: `simplefin-default-debit: Expenses:Nowhere` names an account the \
         ledger does not open",
    );
}

#[test]
fn test_sole_text_match_gains_the_feed_link_with_update_existing() {
    // Finding 10: an unlinked same-day entry for TRN-a1, matched by date,
    // amount and text.
    let grocer = "2026-11-27 * \"Grocer\" \"GROCER 12\"\n  Assets:Bank:Checking  -25.00 USD\n  \
                  Expenses:Unknown\n";
    let original = near_date_ledger(grocer);
    let dir = Dir::new(&original);
    let dry = dir.extract(&near_date_feed(), &[]).ok();
    dry.stderr_has("+2026-11-27 * \"Grocer\" \"GROCER 12\" ^simplefin-bank-a-chk/TRN-a1\n");
    dry.stderr_has("In-place updates of 1 existing entry");
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original
    );
    dir.extract(&near_date_feed(), &["--update-existing"])
        .ok()
        .stderr_has("Updated 1 existing entry in place");
    // Only the link changed; the next run matches it by id.
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        original.replace(
            "\"GROCER 12\"\n",
            "\"GROCER 12\" ^simplefin-bank-a-chk/TRN-a1\n"
        )
    );
    dir.extract(&near_date_feed(), &[])
        .ok()
        .stderr_has("Assets:Bank:Checking: 1 already imported (id link)");

    // Two entries of that money that day: which one is TRN-a1 is a guess,
    // so neither is linked. The near-dated one is never linked either.
    let ambiguous = near_date_ledger(&format!(
        "{grocer}2026-11-27 * \"Bakery\"\n  Assets:Bank:Checking  -25.00 USD\n  Expenses:Unknown\n"
    ));
    let dir = Dir::new(&ambiguous);
    let run = dir.extract(&near_date_feed(), &["--update-existing"]).ok();
    assert!(!run.stderr.contains("In-place"), "{}", run.stderr);
    assert_eq!(
        std::fs::read_to_string(dir.ledger_path()).unwrap(),
        ambiguous
    );
}

#[test]
fn test_balance_mismatch_says_whether_it_is_before_or_inside_the_window() {
    // The checking feed: 1000.00 on 2026-12-09 after -25.00 on 2026-11-27,
    // so it implies 1025.00 on 2026-11-26. Opened with 1000.00 instead, the
    // ledger is off before the window.
    let before = near_date_ledger("").replace(
        "Assets:Bank:Checking  1025.00 USD",
        "Assets:Bank:Checking  1000.00 USD",
    );
    Dir::new(&before)
        .extract(&near_date_feed(), &[])
        .ok()
        .stderr_has(
            "(difference -25.00); a feed balance is only checked, never asserted. The -25.00 \
             USD difference is before the feed window (entries before 2026-11-27 are missing; \
             only a statement can settle this: the ledger holds 1000.00 USD on 2026-11-26, the \
             feed implies 1025.00 USD)\n",
        );
    // Right before the window, but an extra entry inside it.
    let inside = near_date_ledger(
        "2026-11-28 * \"ATM\"\n  Assets:Bank:Checking  -10.00 USD\n  Expenses:Unknown\n",
    );
    Dir::new(&inside)
        .extract(&near_date_feed(), &[])
        .ok()
        .stderr_has(
            "(difference -10.00); a feed balance is only checked, never asserted. The \
             difference arises inside the feed window, from 2026-11-27 (an import or matching \
             problem): on 2026-11-26 the ledger agrees with the 1025.00 USD the feed implies\n",
        );
}

// ---------------------------------------------------------------------------
// Review findings on #3402: same-id pending, per-connection ids, future
// balances, categorized transfer legs, optional `transactions`, `errlist`,
// pending in the balance check, terminal escapes, and scoped
// `--force-import`.
// ---------------------------------------------------------------------------

impl Dir {
    /// Write `text` to `name` in the working directory.
    fn file(&self, name: &str, text: &str) -> PathBuf {
        let path = self.dir.path().join(name);
        std::fs::write(&path, text).expect("write feed");
        path
    }
}

#[test]
fn test_scenario_15_pending_posted_under_same_id_is_updated() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"ACT-CC\"\n  simplefin-key: \"card\"\n",
    ));
    let pending = scenario("15-pending-same-id").join("snapshot-1-pending.json");
    let run = dir.extract(&pending, &["--include-pending"]).ok();
    assert!(
        run.out().starts_with(
            "2026-12-06 ! \"Northwind Fuel 7\" \"NORTHWIND FUEL 7\" ^simplefin-card/TRN-fuel-9\n rledger-transacted: 2026-12-06\n rledger-pending: TRUE\n"
        ),
        "{}",
        run.stdout
    );
    // The balance counts the pending charge: no warning either way.
    assert!(
        !run.stderr.contains("warning: Liabilities:Card holds"),
        "{}",
        run.stderr
    );
    dir.append(&run.stdout);
    let posted = scenario("15-pending-same-id").join("snapshot-2-posted.json");
    let dry = dir.extract(&posted, &[]).ok();
    assert_eq!(dry.stdout, "");
    dry.stderr_has(
        "-- the existing entry is still pending, dated by its purchase; it posted on 2026-12-08 \
         under the same id",
    );
    dry.stderr_has(
        "+2026-12-08 * \"Northwind Fuel 7\" \"NORTHWIND FUEL 7\" ^simplefin-card/TRN-fuel-9\n",
    );
    dry.stderr_has("-  rledger-pending: TRUE");
    dry.stderr_has("Dry run: ");
    dir.extract(&posted, &["--update-existing"])
        .ok()
        .stderr_has("Updated 1 existing entry in place.");
    let ledger = std::fs::read_to_string(dir.ledger_path()).unwrap();
    let fuel = entries(&ledger)
        .into_iter()
        .find(|e| e.contains("TRN-fuel-9"))
        .unwrap();
    assert!(
        fuel.starts_with(
            "2026-12-08 * \"Northwind Fuel 7\" \"NORTHWIND FUEL 7\" ^simplefin-card/TRN-fuel-9\n  rledger-transacted: 2026-12-06\n"
        ),
        "{fuel}"
    );
    assert!(!fuel.contains("rledger-pending"), "{fuel}");
    // Run again: nothing left to change, nothing imported.
    let again = dir.extract(&posted, &[]).ok();
    assert_eq!(again.stdout, "");
    assert!(
        !again.stderr.contains("In-place updates"),
        "{}",
        again.stderr
    );
}

/// Two connections, each with an account `"1"`.
const TWO_CONNECTIONS: &str = r#"{"errlist": [], "connections": [
    {"conn_id": "CON-A", "name": "Bank A"}, {"conn_id": "CON-B", "name": "Bank B"}],
  "accounts": [
    {"id": "1", "name": "Checking", "conn_id": "CON-A", "currency": "USD", "balance": "-1.00",
     "balance-date": 1796040000, "transactions": [
       {"id": "T-1", "posted": 1796040000, "amount": "-1.00", "description": "AT BANK A"}]},
    {"id": "1", "name": "Card", "conn_id": "CON-B", "currency": "USD", "balance": "-2.00",
     "balance-date": 1796040000, "transactions": [
       {"id": "T-1", "posted": 1796040000, "amount": "-2.00", "description": "AT BANK B"}]}]}"#;

#[test]
fn test_extract_same_account_id_under_two_connections() {
    let ambiguous = Dir::new(&ledger(
        "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"1\"\n  simplefin-key: \"card\"\n",
    ));
    let input = ambiguous.file("resp.json", TWO_CONNECTIONS);
    let run = ambiguous.extract(&input, &[]);
    assert_ne!(run.code, 0);
    run.stderr_has(
        "Liabilities:Card: `simplefin-id: \"1\"` is listed under 2 connections in this snapshot: \
         \"CON-A\" (Checking) and \"CON-B\" (Card); add `simplefin-connection: \"<connection id>\"`",
    );
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:Checking USD\n  simplefin-id: \"1\"\n  simplefin-key: \"chk\"\n  \
           simplefin-connection: \"CON-A\"\n\
         2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"1\"\n  simplefin-key: \"card\"\n  \
           simplefin-connection: \"CON-B\"\n",
    ));
    let input = dir.file("resp.json", TWO_CONNECTIONS);
    let run = dir.extract(&input, &[]).ok();
    let out = run.out();
    assert!(
        out.contains("\"AT BANK A\" ^simplefin-chk/T-1\n Assets:Checking -1.00 USD\n"),
        "{out}"
    );
    assert!(
        out.contains("\"AT BANK B\" ^simplefin-card/T-1\n Liabilities:Card -2.00 USD\n"),
        "{out}"
    );
}

#[test]
fn test_extract_future_balance_does_not_make_others_stale() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:A USD\n  simplefin-id: \"A\"\n  simplefin-key: \"a\"\n\
         2020-01-01 open Assets:B USD\n  simplefin-id: \"B\"\n  simplefin-key: \"b\"\n",
    ));
    let input = dir.file(
        "r.json",
        r#"{"errors": [], "accounts": [
            {"id": "A", "currency": "USD", "balance": "-5.00", "balance-date": 1796817600,
             "transactions": [{"id": "T", "posted": 1796817600, "amount": "-5.00",
               "description": "x"}]},
            {"id": "B", "currency": "USD", "balance": "0", "balance-date": 1800014400,
             "transactions": []}]}"#,
    );
    let run = dir.extract(&input, &[]).ok();
    assert!(!run.stderr.contains("stale"), "{}", run.stderr);
    run.stderr_has("note: Assets:A agrees with the feed's balance of -5.00 USD on 2026-12-09");
    run.stderr_has("is dated 2027-01-15, after today (2026-12-10)");
}

#[test]
fn test_extract_transfer_leaves_a_categorized_existing_entry_alone() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Expenses:Rent\n\
         2020-01-01 open Assets:Checking USD\n  simplefin-id: \"CHK\"\n  simplefin-key: \"chk\"\n\
         2020-01-01 open Assets:Savings USD\n  simplefin-id: \"SAVINGS\"\n  simplefin-key: \"savings\"\n\
         2026-12-01 * \"Landlord\" \"RENT DEC\" ^simplefin-chk/T-rent\n  \
           Assets:Checking  -1500.00 USD\n  Expenses:Rent\n",
    ));
    let input = dir.file(
        "r.json",
        r#"{"errors": [], "accounts": [{"id": "SAVINGS", "currency": "USD", "balance": "1500.00",
            "balance-date": 1796817600, "transactions": [
              {"id": "D-1", "posted": 1796299200, "amount": "1500.00",
               "description": "MOBILE DEPOSIT"}]}]}"#,
    );
    let run = dir.extract(&input, &[]).ok();
    assert!(!run.stderr.contains("transfer of"), "{}", run.stderr);
    assert!(!run.stderr.contains("In-place updates"), "{}", run.stderr);
    let out = run.out();
    assert!(
        out.contains(" Assets:Savings 1500.00 USD\n Income:Unknown\n"),
        "{out}"
    );
}

#[test]
fn test_extract_account_without_transactions_is_detected() {
    let dir = Dir::new(&one_account("ACT-1", ""));
    let input = dir.file(
        "notx.json",
        r#"{"errors": [], "accounts": [{"id": "ACT-1", "currency": "USD", "balance": "0",
            "balance-date": 1796817600}]}"#,
    );
    let run = dir.extract(&input, &[]).ok();
    run.stderr_has("Detected SimpleFIN (raw Bridge response, v1): 1 account(s), 0 transaction(s)");
    run.stderr_has("No transactions to import");
}

#[test]
fn test_extract_errlist_errors_reported_once() {
    let dir = Dir::new(&one_account("ACT-1", ""));
    let input = dir.file(
        "resp.json",
        r#"{"errlist": [{"code": "con.auth", "msg": "Bank B needs reauth", "conn_id": "CON-B"}],
            "errors": ["Bank B needs reauth"],
            "accounts": [{"id": "ACT-1", "conn_id": "CON-A", "currency": "USD", "balance": "0",
            "balance-date": 1796817600, "transactions": []}]}"#,
    );
    let run = dir.extract(&input, &[]).ok();
    assert_eq!(
        run.stderr.matches("Bank B needs reauth").count(),
        1,
        "{}",
        run.stderr
    );
}

#[test]
fn test_extract_soft_balance_pending_included_or_excluded() {
    // The bank's -50.00 leaves the $20 hold out: with --include-pending the
    // ledger holds -70.00, which agrees once the hold is left out.
    let dir = Dir::new(&ledger(
        "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"C\"\n  simplefin-key: \"card\"\n",
    ));
    let input = dir.file(
        "resp.json",
        r#"{"errors": [], "accounts": [{"id": "C", "currency": "USD", "balance": "-50.00",
            "balance-date": 1796385600, "transactions": [
              {"id": "P", "posted": 1796299200, "amount": "-50.00", "description": "posted"},
              {"id": "H", "posted": 0, "pending": true, "amount": "-20.00",
               "description": "hold", "transacted_at": 1796299200}]}]}"#,
    );
    let run = dir.extract(&input, &["--include-pending"]).ok();
    run.stderr_has(
        "note: Liabilities:Card agrees with the feed's balance of -50.00 USD on 2026-12-04, \
         leaving out the ledger's 1 pending entry: the feed's balance excludes pending transactions",
    );
    assert!(
        !run.stderr.contains("import or matching problem"),
        "{}",
        run.stderr
    );
    // Scenario 09: the bank's -89.00 counts both holds, which a default run
    // skips; it agrees once the feed's pending are counted.
    let dir = Dir::new(&ledger(
        "2020-01-01 open Liabilities:Card USD\n  simplefin-id: \"ACT-CC\"\n  simplefin-key: \"card\"\n",
    ));
    let run = dir
        .extract(
            &scenario("09-pending-lifecycle").join("snapshot-1-pending.json"),
            &[],
        )
        .ok();
    run.stderr_has(
        "agrees with the feed's balance of -89.00 USD on 2026-12-08, counting the feed's 2 \
         pending transaction(s) (-89.00 USD): the feed's balance includes pending transactions",
    );
}

#[test]
fn test_extract_feed_text_never_reaches_the_terminal_raw() {
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:A USD\n  simplefin-id: \"A\"\n  simplefin-key: \"a\"\n",
    ));
    let input = dir.file(
        "esc.json",
        "{\"errlist\": [{\"code\": \"x\", \"msg\": \"\\u001b]0;pwned\\u0007\"}], \
          \"x-api-message\": \"\\u001b[31mRED\", \"accounts\": [\
          {\"id\": \"A\", \"currency\": \"USD\", \"balance\": \"-1.00\", \"balance-date\": 1796040000, \
           \"transactions\": [{\"id\": \"T\", \"posted\": 1796040000, \"amount\": \"-1.00\", \
           \"description\": \"\\u001b[2Jcleared\"}]}, \
          {\"id\": \"Z\", \"name\": \"\\u001b[5mblink\", \"currency\": \"USD\", \"balance\": \"0\", \
           \"balance-date\": 1796040000, \"transactions\": []}]}",
    );
    let run = dir.extract(&input, &["-v"]).ok();
    assert!(!run.stderr.contains('\u{1b}'), "{:?}", run.stderr);
    assert!(!run.stdout.contains('\u{1b}'), "{:?}", run.stdout);
    run.stderr_has("note: simplefin account \"Z\" ([5mblink)");
    assert!(run.stdout.contains("\"[2Jcleared\""), "{}", run.stdout);
}

#[test]
fn test_extract_force_import_is_scoped_to_one_account() {
    // The same feed id on two accounts, each a near-dated duplicate of an
    // entry already in the ledger.
    let dir = Dir::new(&ledger(
        "2020-01-01 open Assets:A USD\n  simplefin-id: \"A\"\n  simplefin-key: \"a\"\n\
         2020-01-01 open Assets:B USD\n  simplefin-id: \"B\"\n  simplefin-key: \"b\"\n\
         2026-12-01 * \"by hand\"\n  Assets:A  -9.00 USD\n  Expenses:Unknown\n\
         2026-12-01 * \"by hand\"\n  Assets:B  -9.00 USD\n  Expenses:Unknown\n",
    ));
    let input = dir.file(
        "r.json",
        r#"{"errors": [], "accounts": [
            {"id": "A", "currency": "USD", "balance": "-9.00", "balance-date": 1796299200,
             "transactions": [{"id": "1", "posted": 1796299200, "amount": "-9.00",
               "description": "SHOP"}]},
            {"id": "B", "currency": "USD", "balance": "-9.00", "balance-date": 1796299200,
             "transactions": [{"id": "1", "posted": 1796299200, "amount": "-9.00",
               "description": "SHOP"}]}]}"#,
    );
    let flagged = dir.extract(&input, &[]).ok();
    flagged.stderr_has("use --force-import simplefin-a/1 to import it");
    flagged.stderr_has("use --force-import simplefin-b/1 to import it");
    // A bare id names both: nothing is forced.
    let bare = dir.extract(&input, &["--force-import", "1"]).ok();
    bare.stderr_has(
        "--force-import 1: transactions on 2 accounts have that id; nothing forced. Name one by \
         its link: --force-import simplefin-a/1, --force-import simplefin-b/1",
    );
    assert_eq!(bare.stdout, "");
    // The link names one.
    let one = dir
        .extract(&input, &["--force-import", "simplefin-b/1"])
        .ok();
    one.stderr_has("note: importing simplefin-b/1 on Assets:B as asked (--force-import)");
    assert!(one.stdout.contains("^simplefin-b/1"), "{}", one.stdout);
    assert!(!one.stdout.contains("^simplefin-a/1"), "{}", one.stdout);
}
