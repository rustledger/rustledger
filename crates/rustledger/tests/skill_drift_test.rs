//! Drift guard for the agent skill in `skills/rledger/` (issue #3009).
//!
//! The skill teaches agents how to drive `rledger`, so a renamed command or
//! flag that the skill still names would mislead every agent that loads it.
//! These tests read the skill's Markdown and check it against the real binary
//! (its `--help` output, which clap generates from the definitions), so the
//! rename fails CI instead:
//!
//! - every `rledger <command> [<subcommand>]` written in a code span or a code
//!   block names a command that exists, and each `--flag`/`-f` in it is one that
//!   command (or a parent) accepts;
//! - every flag listed in a table under a command's section of
//!   `references/commands.md` exists on that command or one of its subcommands;
//! - every top-level command is mentioned, so a new command gets documented;
//! - the ledger marked `skill-test: check-clean` passes `check` and is
//!   formatted;
//! - the frontmatter is valid and every link is relative and resolves, with
//!   its `#anchor`, inside the skill;
//! - `SKILL.md` and `references/` hold no web address and no install or
//!   download command, so the agent never fetches instructions or programs at
//!   run time (the Claude plugin directory's policy);
//! - the Claude Code plugin marketplace (`.claude-plugin/marketplace.json`)
//!   serves this skill at the tag of the current version.
//!
//! The binary is `CARGO_BIN_EXE_rledger`, always built for this package's
//! integration tests, so nothing here can skip silently.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

fn rledger() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rledger"))
}

fn skill_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../skills/rledger")
}

/// `SKILL.md` and every `references/*.md`, as (path relative to the skill, text).
fn skill_files() -> Vec<(String, String)> {
    let dir = skill_dir();
    let mut paths = vec![dir.join("SKILL.md")];
    let mut refs: Vec<PathBuf> = std::fs::read_dir(dir.join("references"))
        .expect("skills/rledger/references exists")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .collect();
    refs.sort();
    paths.extend(refs);
    paths
        .into_iter()
        .map(|p| {
            let text =
                std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
            let rel = p
                .strip_prefix(&dir)
                .expect("under the skill dir")
                .to_string_lossy()
                .into_owned();
            (rel, text)
        })
        .collect()
}

/// `rledger <path...> --help`, cached; `None` when the path is not a command.
struct Help(BTreeMap<Vec<String>, Option<String>>);

impl Help {
    const fn new() -> Self {
        Self(BTreeMap::new())
    }

    fn get(&mut self, path: &[String]) -> Option<String> {
        self.0
            .entry(path.to_vec())
            .or_insert_with(|| {
                let out = rledger()
                    .args(path)
                    .arg("--help")
                    .output()
                    .expect("run rledger --help");
                out.status
                    .success()
                    .then(|| String::from_utf8_lossy(&out.stdout).into_owned())
            })
            .clone()
    }

    /// The subcommands listed under `Commands:` (without clap's `help`).
    fn subcommands(&mut self, path: &[String]) -> Vec<String> {
        let Some(help) = self.get(path) else {
            return Vec::new();
        };
        help.lines()
            .skip_while(|l| l.trim() != "Commands:")
            .skip(1)
            .take_while(|l| !l.trim().is_empty())
            .filter_map(|l| l.split_whitespace().next())
            .filter(|name| *name != "help")
            .map(str::to_owned)
            .collect()
    }
}

/// Whether `help` documents `flag` (`--long` or `-s`).
fn help_has_flag(help: &str, flag: &str) -> bool {
    help.match_indices(flag).any(|(i, _)| {
        let before = help[..i].chars().next_back();
        let after = help[i + flag.len()..].chars().next();
        let starts = before.is_none_or(|c| c.is_whitespace() || c == '[' || c == '`');
        let ends = after.is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '-' || c == '_'));
        starts && ends
    })
}

/// A shell-ish word: its text, and whether it was quoted.
struct Word {
    text: String,
    quoted: bool,
}

/// Split one command line into words, stopping at a pipe, redirect, `;`,
/// `&&` or comment, which end the `rledger` invocation.
fn shell_words(line: &str) -> Vec<Word> {
    let mut words = Vec::new();
    let mut cur = String::new();
    let mut quoted = false;
    let mut in_word = false;
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            '\'' | '"' => {
                in_word = true;
                quoted = true;
                for q in chars.by_ref() {
                    if q == c {
                        break;
                    }
                    cur.push(q);
                }
            }
            c if c.is_whitespace() => {
                if in_word {
                    words.push(Word {
                        text: std::mem::take(&mut cur),
                        quoted,
                    });
                    in_word = false;
                    quoted = false;
                }
            }
            '|' | ';' | '&' | '>' | '<' if !in_word => break,
            '#' if !in_word => break,
            c => {
                in_word = true;
                cur.push(c);
            }
        }
    }
    if in_word {
        words.push(Word { text: cur, quoted });
    }
    words
}

/// The text that is code: whole lines inside fenced blocks, and inline code
/// spans elsewhere. Returned as (1-based line number, code text).
fn code_fragments(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut fenced = false;
    for (i, line) in text.lines().enumerate() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
            continue;
        }
        if fenced {
            out.push((i + 1, line.to_owned()));
        } else {
            for (j, span) in line.split('`').enumerate() {
                if j % 2 == 1 {
                    out.push((i + 1, span.to_owned()));
                }
            }
        }
    }
    out
}

/// Every `rledger ...` invocation in a code fragment: its words after
/// `rledger`. `ag-rledger` and `rledger-lsp` are other binaries.
fn invocations(fragment: &str) -> Vec<Vec<Word>> {
    let mut out = Vec::new();
    for (i, _) in fragment.match_indices("rledger ") {
        let before = fragment[..i].chars().next_back();
        if before.is_some_and(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | '/' | '.')) {
            continue;
        }
        out.push(shell_words(&fragment[i + "rledger ".len()..]));
    }
    out
}

fn is_flag(word: &Word) -> bool {
    let t = &word.text;
    !word.quoted
        && t.starts_with('-')
        && t.len() > 1
        && t != "--"
        && !t[1..].starts_with(|c: char| c.is_ascii_digit())
}

fn flag_name(text: &str) -> &str {
    text.split('=').next().unwrap_or(text)
}

/// A word that stands for an argument (`<FILE>`, `[OPTIONS]`, `...`).
fn is_placeholder(word: &Word) -> bool {
    !word.quoted && (word.text.starts_with(['<', '[']) || word.text.contains("..."))
}

#[test]
fn test_skill_invocations_name_real_commands_and_flags() {
    let mut help = Help::new();
    let mut problems = Vec::new();
    let mut checked = 0usize;
    for (file, text) in skill_files() {
        for (line, fragment) in code_fragments(&text) {
            for words in invocations(&fragment) {
                let mut path: Vec<String> = Vec::new();
                let mut flags: Vec<String> = Vec::new();
                for word in &words {
                    if is_flag(word) {
                        flags.push(flag_name(&word.text).to_owned());
                    } else if word.quoted || is_placeholder(word) {
                        // an argument value
                    } else if help.subcommands(&path).contains(&word.text) {
                        path.push(word.text.clone());
                    } else if path.is_empty() {
                        problems.push(format!(
                            "{file}:{line}: `{}`: rledger has no command `{}`",
                            fragment.trim(),
                            word.text
                        ));
                        break;
                    }
                    // otherwise a positional argument (FILE, a report's FILE
                    // before its name, a value)
                }
                checked += 1;
                // A flag may belong to the command or any parent (globals, and
                // `report`'s options written before the report name).
                let helps: Vec<String> = (0..=path.len())
                    .filter_map(|n| help.get(&path[..n]))
                    .collect();
                for flag in flags {
                    if !helps.iter().any(|h| help_has_flag(h, &flag)) {
                        problems.push(format!(
                            "{file}:{line}: `rledger {}` has no flag `{flag}`",
                            path.join(" ")
                        ));
                    }
                }
            }
        }
    }
    assert!(
        checked >= 50,
        "only {checked} `rledger` invocations found in the skill; is the parser broken?"
    );
    assert!(
        problems.is_empty(),
        "the skill names commands or flags rledger does not have:\n{}",
        problems.join("\n")
    );
}

/// Flags listed in the tables of `references/commands.md`, checked against the
/// command whose `## <command>` section holds them, or its subcommands.
#[test]
fn test_skill_command_tables_list_real_flags() {
    let text = std::fs::read_to_string(skill_dir().join("references/commands.md"))
        .expect("read references/commands.md");
    let mut help = Help::new();
    let top = help.subcommands(&[]);
    let mut section: Option<Vec<String>> = None;
    let mut problems = Vec::new();
    let mut checked = 0usize;
    for (i, line) in text.lines().enumerate() {
        if let Some(heading) = line.strip_prefix("## ") {
            let name = heading.trim().to_lowercase();
            section = if name == "global flags" {
                Some(Vec::new())
            } else if top.contains(&name) {
                Some(vec![name])
            } else {
                None
            };
            continue;
        }
        let Some(path) = &section else { continue };
        if !line.starts_with('|') {
            continue;
        }
        // The command's help and every subcommand's.
        let mut helps = vec![help.get(path).expect("section command has help")];
        for sub in help.subcommands(path) {
            let mut p = path.clone();
            p.push(sub);
            helps.extend(help.get(&p));
        }
        for (j, span) in line.split('`').enumerate() {
            if j % 2 == 0 {
                continue;
            }
            for raw in span.split([',', ' ']) {
                let word = Word {
                    text: raw.trim().to_owned(),
                    quoted: false,
                };
                if !is_flag(&word) {
                    continue;
                }
                let flag = flag_name(&word.text);
                checked += 1;
                if !helps.iter().any(|h| help_has_flag(h, flag)) {
                    problems.push(format!(
                        "references/commands.md:{}: `rledger {}` has no flag `{flag}`",
                        i + 1,
                        path.join(" ")
                    ));
                }
            }
        }
    }
    assert!(
        checked >= 40,
        "only {checked} flags found in the command tables; is the parser broken?"
    );
    assert!(
        problems.is_empty(),
        "references/commands.md lists flags rledger does not have:\n{}",
        problems.join("\n")
    );
}

#[test]
fn test_skill_mentions_every_top_level_command() {
    let mut help = Help::new();
    let mut mentioned = BTreeSet::new();
    for (_, text) in skill_files() {
        for (_, fragment) in code_fragments(&text) {
            for words in invocations(&fragment) {
                if let Some(first) = words.first() {
                    mentioned.insert(first.text.clone());
                }
            }
        }
    }
    let missing: Vec<String> = help
        .subcommands(&[])
        .into_iter()
        .filter(|c| !mentioned.contains(c))
        .collect();
    assert!(
        missing.is_empty(),
        "rledger commands the skill never mentions (add them to \
         skills/rledger/references/commands.md): {missing:?}"
    );
}

#[test]
fn test_skill_sample_ledger_checks_clean_and_is_formatted() {
    const MARKER: &str = "<!-- skill-test: check-clean -->";
    let mut samples = Vec::new();
    for (file, text) in skill_files() {
        let mut rest = text.as_str();
        while let Some(at) = rest.find(MARKER) {
            rest = &rest[at + MARKER.len()..];
            let open = rest
                .find("```beancount\n")
                .unwrap_or_else(|| panic!("{file}: {MARKER} not followed by a beancount block"));
            let body = &rest[open + "```beancount\n".len()..];
            let close = body.find("\n```").expect("closed code block");
            samples.push((file.clone(), body[..=close].to_owned()));
            rest = &body[close..];
        }
    }
    assert!(!samples.is_empty(), "no {MARKER} sample in the skill");

    for (file, source) in samples {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("sample.beancount");
        std::fs::write(&path, &source).expect("write sample");

        let out = rledger()
            .args(["check", "--no-cache", "--format", "json"])
            .arg(&path)
            .output()
            .expect("run rledger check");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let value: serde_json::Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("{file}: check JSON: {e}\n{stdout}"));
        assert!(
            out.status.success() && value["error_count"] == 0 && value["warning_count"] == 0,
            "{file}: the check-clean sample has diagnostics:\n{stdout}"
        );

        let out = rledger()
            .args(["format", "--no-ledger", "--check", "--diff"])
            .arg(&path)
            .output()
            .expect("run rledger format");
        assert!(
            out.status.success(),
            "{file}: the check-clean sample is not formatted:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn test_skill_frontmatter_and_links() {
    let dir = skill_dir();
    let skill = std::fs::read_to_string(dir.join("SKILL.md")).expect("read SKILL.md");
    let front = skill
        .strip_prefix("---\n")
        .and_then(|s| s.split_once("\n---\n"))
        .map(|(f, _)| f)
        .expect("SKILL.md starts with a --- frontmatter block");
    let optional_field = |key: &str| {
        front
            .lines()
            .find_map(|l| Some(l.strip_prefix(key)?.strip_prefix(':')?.trim()))
    };
    let field =
        |key: &str| optional_field(key).unwrap_or_else(|| panic!("frontmatter has no `{key}`"));
    let name = field("name");
    assert_eq!(name, "rledger", "frontmatter name");
    assert_eq!(
        dir.file_name().and_then(|n| n.to_str()),
        Some(name),
        "the skill's directory must be named after it"
    );
    let description = field("description");
    assert!(
        !description.is_empty() && description.len() <= 1024,
        "description must be 1-1024 characters, is {}",
        description.len()
    );
    if let Some(compatibility) = optional_field("compatibility") {
        assert!(
            !compatibility.is_empty() && compatibility.len() <= 500,
            "compatibility must be 1-500 characters, is {}",
            compatibility.len()
        );
    }
    assert!(
        skill.lines().count() < 300,
        "keep SKILL.md short; move detail into references/"
    );

    // Every Markdown link must be relative and resolve inside the skill: the
    // skill is copied out of the repository on its own, and it must not point
    // the agent at web pages it could fetch and follow (the Claude plugin
    // directory refuses such a plugin; see
    // `test_skill_instructions_fetch_nothing_from_outside_the_plugin`). Their
    // `#anchors` must resolve too (a contents list is only useful if its links
    // land).
    let root = dir.canonicalize().expect("canonicalize skill dir");
    let files = skill_files();
    let anchors: BTreeMap<PathBuf, BTreeSet<String>> = files
        .iter()
        .map(|(file, text)| {
            let path = dir
                .join(file)
                .canonicalize()
                .expect("canonicalize skill file");
            (path, heading_anchors(text))
        })
        .collect();
    let mut broken = Vec::new();
    for (file, text) in &files {
        let here = dir.join(file);
        let base = here.parent().expect("file has a parent");
        for (i, _) in text.match_indices("](") {
            let target = &text[i + 2..];
            let Some(end) = target.find(')') else {
                continue;
            };
            let target = &target[..end];
            if target.contains("://") {
                broken.push(format!("{file}: {target} (external link)"));
                continue;
            }
            let (path, anchor) = target.split_once('#').unwrap_or((target, ""));
            let resolved = if path.is_empty() {
                here.clone()
            } else {
                base.join(path)
            };
            if !resolved.exists() {
                broken.push(format!("{file}: {target}"));
                continue;
            }
            let resolved = resolved.canonicalize().expect("canonicalize link target");
            if !resolved.starts_with(&root) {
                broken.push(format!("{file}: {target} (outside the skill)"));
                continue;
            }
            if anchor.is_empty() {
                continue;
            }
            if !anchors.get(&resolved).is_some_and(|a| a.contains(anchor)) {
                broken.push(format!("{file}: {target} (no such heading)"));
            }
        }
    }
    assert!(broken.is_empty(), "broken or external links: {broken:?}");
}

/// What the skill's instructions must never contain, lower-cased: a web
/// address the agent could fetch and follow, or a command that downloads or
/// installs a program. The Claude plugin directory refused version 0.25.0 for
/// "code or instructions fetched from outside the plugin at run time", because
/// `SKILL.md` sent the agent to install commands and docs on GitHub. Install
/// commands and links live in the skill's `README.md`, which is for people and
/// is not loaded as instructions.
const FETCH_OR_INSTALL: &[&str] = &[
    "http://",
    "https://",
    "www.",
    "nix run",
    "nix profile install",
    "nix-env",
    "cargo install",
    "cargo binstall",
    "brew install",
    "scoop",
    "yay -s",
    "apt install",
    "apt-get install",
    "curl",
    "wget",
    "pip install",
    "pipx install",
    "npx",
    "| sh",
    "| bash",
    "|sh",
    "|bash",
];

/// Matches allowed to stay in `SKILL.md` and `references/`, as
/// (file, lower-cased pattern, reason). Empty: nothing needs to.
const FETCH_OR_INSTALL_ALLOWED: &[(&str, &str, &str)] = &[];

/// The `FETCH_OR_INSTALL` patterns in `text`, each as (pattern, line number).
/// A pattern counts only as a whole word: `scoop` matches `scoop install`,
/// not `scoops`, and `curl` does not match `curly`.
fn fetch_or_install_matches(text: &str) -> Vec<(&'static str, usize)> {
    let mut found = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let line = line.to_lowercase();
        for &pattern in FETCH_OR_INSTALL {
            let word_char = |c: char| c.is_alphanumeric() || c == '_';
            let hit = line.match_indices(pattern).any(|(at, _)| {
                let before = line[..at].chars().next_back();
                let after = line[at + pattern.len()..].chars().next();
                let starts_word = !pattern.starts_with(word_char) || !before.is_some_and(word_char);
                let ends_word = !pattern.ends_with(word_char) || !after.is_some_and(word_char);
                starts_word && ends_word
            });
            if hit {
                found.push((pattern, n + 1));
            }
        }
    }
    found
}

#[test]
fn test_skill_instructions_fetch_nothing_from_outside_the_plugin() {
    let mut found = Vec::new();
    for (file, text) in skill_files() {
        for (pattern, line) in fetch_or_install_matches(&text) {
            let allowed = FETCH_OR_INSTALL_ALLOWED
                .iter()
                .any(|&(f, p, _)| f == file && p == pattern);
            if !allowed {
                found.push(format!("{file}:{line}: `{pattern}`"));
            }
        }
    }
    assert!(
        found.is_empty(),
        "the skill's instructions (SKILL.md, references/) must not send the agent \
         to the web or tell it to install or download anything; if rledger is \
         missing it asks the user. Move install commands and links to \
         skills/rledger/README.md: {found:#?}"
    );
}

#[test]
fn test_fetch_or_install_matches_whole_words() {
    let text = "See https://example.com/docs.\n\
                Run `brew install rustledger`.\n\
                curl -fsSL x | sh\n\
                Curly braces, scoops of ice cream, `rledger price --dry-run`.\n\
                Install with Scoop: scoop install rustledger\n";
    let found = fetch_or_install_matches(text);
    assert_eq!(
        found,
        vec![
            ("https://", 1),
            ("brew install", 2),
            ("curl", 3),
            ("| sh", 3),
            ("scoop", 5),
        ]
    );
}

/// The anchors GitHub gives the headings of a Markdown file: lower-cased,
/// punctuation other than `-` and `_` dropped, spaces turned into `-`, and a
/// repeated slug numbered `-1`, `-2`, …. Headings inside fenced code blocks
/// (shell comments) are not headings.
fn heading_anchors(text: &str) -> BTreeSet<String> {
    let mut anchors = BTreeSet::new();
    let mut fenced = false;
    for line in text.lines() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
            continue;
        }
        if fenced {
            continue;
        }
        let Some(heading) = line.strip_prefix('#') else {
            continue;
        };
        let heading = heading.trim_start_matches('#');
        if !heading.starts_with(' ') {
            continue;
        }
        let slug: String = heading
            .trim()
            .to_lowercase()
            .chars()
            .filter_map(|c| match c {
                ' ' => Some('-'),
                c if c.is_alphanumeric() || c == '-' || c == '_' => Some(c),
                _ => None,
            })
            .collect();
        let mut unique = slug.clone();
        let mut n = 0;
        while anchors.contains(&unique) {
            n += 1;
            unique = format!("{slug}-{n}");
        }
        anchors.insert(unique);
    }
    anchors
}

#[test]
fn test_heading_anchors_match_github() {
    let anchors = heading_anchors(
        "# Top\n## Validate: `rledger check`\n```bash\n# not a heading\n```\n\
         ## split and merge\n## Parse errors (`P` codes, `phase: \"parse\"`)\n## Top\n",
    );
    let want: BTreeSet<String> = [
        "top",
        "validate-rledger-check",
        "split-and-merge",
        "parse-errors-p-codes-phase-parse",
        "top-1",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    assert_eq!(anchors, want);
}

/// The Claude Code plugin marketplace in `.claude-plugin/marketplace.json`
/// serves this skill as the `rledger` plugin, fetched from the release tag so
/// that a plugin install matches a released `rledger`. A release bump that
/// forgets it (RELEASING.md) fails here: its `version` must be this crate's
/// version and its source the matching `v<version>` tag, and its `path` must be
/// this skill.
#[test]
fn test_skill_plugin_marketplace_serves_this_skill_at_the_release_tag() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let text = std::fs::read_to_string(root.join(".claude-plugin/marketplace.json"))
        .expect("read .claude-plugin/marketplace.json");
    let market: serde_json::Value =
        serde_json::from_str(&text).expect(".claude-plugin/marketplace.json is JSON");
    assert_eq!(market["name"], "rustledger", "marketplace name");
    let plugins = market["plugins"].as_array().expect("`plugins` is an array");
    assert_eq!(plugins.len(), 1, "the marketplace lists the skill only");
    let entry = &plugins[0];
    assert_eq!(
        entry["name"], "rledger",
        "plugin name is the skill's name (`rledger@rustledger`)"
    );

    let version = env!("CARGO_PKG_VERSION");
    assert_eq!(
        entry["version"].as_str(),
        Some(version),
        "the plugin's version must be the workspace version: `cargo set-version` \
         does not touch .claude-plugin/marketplace.json (RELEASING.md, step 2)"
    );
    let source = &entry["source"];
    assert_eq!(source["source"], "git-subdir", "plugin source type");
    assert_eq!(
        source["url"], "https://github.com/rustledger/rustledger.git",
        "plugin source repository"
    );
    assert_eq!(
        source["ref"].as_str(),
        Some(format!("v{version}").as_str()),
        "the plugin must be fetched from the release tag of this version"
    );
    let path = source["path"].as_str().expect("source.path is a string");
    let skill = root
        .join(path)
        .join("SKILL.md")
        .canonicalize()
        .unwrap_or_else(|e| panic!("source.path {path}/SKILL.md: {e}"));
    assert_eq!(
        skill,
        skill_dir()
            .join("SKILL.md")
            .canonicalize()
            .expect("skills/rledger/SKILL.md"),
        "the plugin's path must be this skill's directory"
    );
}

/// The skill folder is also a plugin on its own (`.claude-plugin/plugin.json`
/// in `skills/rledger/`), which is what the Claude plugin directory reads. Its
/// version must follow the release like the marketplace entry's, and the
/// fields both files carry must agree, so neither drifts from the other.
#[test]
fn test_skill_plugin_manifest_matches_marketplace_and_release() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let read = |p: &str| -> serde_json::Value {
        let text =
            std::fs::read_to_string(root.join(p)).unwrap_or_else(|e| panic!("read {p}: {e}"));
        serde_json::from_str(&text).unwrap_or_else(|e| panic!("{p} is JSON: {e}"))
    };
    let plugin = read("skills/rledger/.claude-plugin/plugin.json");
    let market = read(".claude-plugin/marketplace.json");
    let entry = &market["plugins"][0];

    assert_eq!(
        plugin["version"].as_str(),
        Some(env!("CARGO_PKG_VERSION")),
        "skills/rledger/.claude-plugin/plugin.json `version` must be the workspace \
         version: `cargo set-version` does not touch it (RELEASING.md, step 2)"
    );
    for key in [
        "name",
        "version",
        "description",
        "author",
        "homepage",
        "repository",
        "license",
        "keywords",
    ] {
        assert_eq!(
            plugin[key], entry[key],
            "`{key}` differs between skills/rledger/.claude-plugin/plugin.json and \
             .claude-plugin/marketplace.json"
        );
    }
    assert_eq!(
        plugin["skills"], "./",
        "the plugin root is the skill itself"
    );
    let icon = plugin["icon"].as_str().expect("`icon` is set");
    assert!(
        skill_dir().join(icon).is_file(),
        "plugin icon {icon} must exist in skills/rledger/"
    );
}
