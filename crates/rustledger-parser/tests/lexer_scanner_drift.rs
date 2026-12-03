//! Drift guard for the lexer's hand-written scanners.
//!
//! The rules of `Token` that looped through two or more DFA states (strings,
//! accounts, currencies, the four comment kinds, numbers with thousands
//! groups) are now regexes for their ASCII shapes that loop only in single
//! states, with scanners written by hand in `src/logos_lexer.rs` for the
//! rest (`lex_upper`, `lex_word`, `lex_account`, `lex_string`, `lex_slash`,
//! `lex_number`, `lex_to_line_end`), so logos's default code generation
//! cannot recurse on them (#2789). That is a second
//! implementation of those regexes. DELIBERATE COPY: [`Reference`] below is
//! the lexer as it was before, its rules VERBATIM, and this test compares the
//! two token for token, kind, text, span and error alike, on:
//!
//! * every tracked `.beancount` / `.bean` file and every fuzz regression,
//!   whole and one line at a time (the line-at-a-time chunk mode lexes a
//!   source cut at a line's end);
//! * the compat corpus (`tests/compatibility/files`) when it is fetched, and
//!   any directory `RLEDGER_LEXER_DRIFT_DIR` names (the fuzz corpus, say):
//!   extra inputs, the checks above run either way;
//! * every string of up to three characters over the bytes the scanners
//!   decide on, alone and after a few prefixes;
//! * proptest-generated strings rich in quotes, backslashes, multi-byte text,
//!   `:`, `,`, `.`, digits, `/`, `\r` and `\n`.
//!
//! A change to one of the scanners must be made to its rule here, and a
//! change to any other rule of `Token` must be copied here too (the whole
//! lexer is compared, as the scanned rules compete with the others for the
//! longest match).
//!
//! The reference is built with logos's default code generation, so it still
//! recurses on long tokens: it runs on a thread with a large stack, and the
//! generated inputs stay short.

use logos::Logos;
use proptest::prelude::*;
use rustledger_parser::logos_lexer::Token;
use std::path::{Path, PathBuf};

/// `Token`'s rules before the scanners, verbatim, under the same variant
/// names, so a token of either lexer prints the same `Debug` text.
#[derive(Logos, Debug)]
#[allow(
    dead_code,
    reason = "the fields are read through `Debug`, which dead-code analysis ignores"
)]
enum Reference<'src> {
    #[regex(r"[ \t]+")]
    Whitespace(&'src str),
    #[regex(r"[0-9]{4,}[-/][0-9]+[-/][0-9]+")]
    Date(&'src str),
    #[regex(r"([0-9]{1,3}(,[0-9]{3})*|[0-9]+)(\.[0-9]*)?")]
    Number(&'src str),
    #[regex(r#""([^"\\]|\\.)*""#)]
    String(&'src str),
    #[regex(
        r"([A-Z]|[\x{80}-\x{FEFE}\x{FF00}-\x{10FFFF}])([A-Za-z0-9\-]|[\x{80}-\x{10FFFF}])*(:([A-Z0-9]|[\x{80}-\x{10FFFF}])([A-Za-z0-9\-]|[\x{80}-\x{10FFFF}])*)+"
    )]
    Account(&'src str),
    #[regex(
        r"/[A-Z0-9'._-]*[A-Z]([A-Z0-9'._-]*[A-Z0-9])?|[A-Z]([A-Z0-9'._-]*[A-Z0-9])?",
        priority = 3
    )]
    Currency(&'src str),
    #[regex(r"#[a-zA-Z0-9-_/.]+")]
    Tag(&'src str),
    #[regex(r"\^[a-zA-Z0-9-_/.]+")]
    Link(&'src str),
    #[token("txn")]
    Txn,
    #[token("balance")]
    Balance,
    #[token("open")]
    Open,
    #[token("close")]
    Close,
    #[token("commodity")]
    Commodity,
    #[token("pad")]
    Pad,
    #[token("event")]
    Event,
    #[token("query")]
    Query,
    #[token("note")]
    Note,
    #[token("document")]
    Document,
    #[token("price")]
    Price,
    #[token("custom")]
    Custom,
    #[token("option")]
    Option_,
    #[token("include")]
    Include,
    #[token("plugin")]
    Plugin,
    #[token("pushtag")]
    Pushtag,
    #[token("poptag")]
    Poptag,
    #[token("pushmeta")]
    Pushmeta,
    #[token("popmeta")]
    Popmeta,
    #[token("TRUE")]
    True,
    #[token("FALSE")]
    False,
    #[token("NULL")]
    Null,
    #[token("{{")]
    LDoubleBrace,
    #[token("}}")]
    RDoubleBrace,
    #[token("{#")]
    LBraceHash,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("@@")]
    AtAt,
    #[token("@")]
    At,
    #[token(":")]
    Colon,
    #[token(",")]
    Comma,
    #[token("~")]
    Tilde,
    #[token("|")]
    Pipe,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("!")]
    Pending,
    #[regex(r"[PSTCURM?&]")]
    Flag(&'src str),
    #[regex(r"\r?\n")]
    Newline,
    #[regex(r";[^\n\r]*", allow_greedy = true)]
    Comment(&'src str),
    #[token("#")]
    Hash,
    #[regex(r"%[^\n\r]*", allow_greedy = true)]
    PercentComment(&'src str),
    #[regex(r"#![^\n\r]*", allow_greedy = true)]
    Shebang(&'src str),
    #[regex(r"#\+[^\n\r]*", allow_greedy = true)]
    EmacsDirective(&'src str),
    #[regex(r"[a-z][a-zA-Z0-9_-]+:")]
    MetaKey(&'src str),
}

/// Every token of `lexer` as `(Debug text of the result, span)`.
fn stream<'s, T>(lexer: logos::Lexer<'s, T>) -> Vec<(String, std::ops::Range<usize>)>
where
    T: Logos<'s, Source = str> + std::fmt::Debug,
    T::Error: std::fmt::Debug,
{
    lexer
        .spanned()
        .map(|(result, span)| (format!("{result:?}"), span))
        .collect()
}

/// The lexers' disagreement on `src`, if any: the first differing token.
/// Three of them: logos over `Token` (the scanners), the reference rules, and
/// the first-byte fast path the tokenizer runs in front of logos
/// (`raw_tokens`, a DELIBERATE COPY of the common shapes of `Token`'s rules).
fn divergence(src: &str) -> Option<String> {
    let new = stream(Token::lexer(src));
    let old = stream(Reference::lexer(src));
    let fast: Vec<_> = rustledger_parser::logos_lexer::raw_tokens(src)
        .into_iter()
        .map(|(result, span)| (format!("{result:?}"), span))
        .collect();
    if fast != new {
        let at = fast.iter().zip(&new).take_while(|(a, b)| a == b).count();
        return Some(format!(
            "on {src:?}: token {at}: fast path {:?}, logos {:?}",
            fast.get(at),
            new.get(at)
        ));
    }
    if new == old {
        return None;
    }
    let at = new.iter().zip(&old).take_while(|(a, b)| a == b).count();
    Some(format!(
        "on {src:?}: token {at}: scanner {:?}, reference {:?}",
        new.get(at),
        old.get(at)
    ))
}

/// Compare `src` whole and each of its lines alone (a line-at-a-time chunk
/// ends at its line's end, so a scanner must stop there too).
fn check(src: &str) -> Result<(), String> {
    if let Some(d) = divergence(src) {
        return Err(d);
    }
    let mut start = 0;
    for line in src.split_inclusive('\n') {
        let end = start + line.len();
        if let Some(d) = divergence(&src[start..end]) {
            return Err(d);
        }
        start = end;
    }
    Ok(())
}

/// Run `f` on a thread with a stack large enough for the reference's
/// recursion on the longest token of a tracked ledger.
fn on_big_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("the comparison thread did not panic")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, out);
        } else {
            out.push(path);
        }
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Compare every UTF-8 file under `dirs` that `keep` selects; return how
/// many were compared.
fn check_files(dirs: Vec<PathBuf>, keep: fn(&Path) -> bool) -> usize {
    on_big_stack(move || {
        let mut files = Vec::new();
        for dir in &dirs {
            walk(dir, &mut files);
        }
        files.sort();
        let mut checked = 0;
        for path in files {
            if !keep(&path) {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            if let Err(d) = check(&text) {
                panic!("{}: {d}", path.display());
            }
            checked += 1;
        }
        checked
    })
}

#[test]
fn test_lexer_scanners_match_reference_on_tracked_ledgers_and_regressions() {
    let root = root();
    let dirs = ["tests", "examples", "crates", "docs", "packages"]
        .iter()
        .map(|d| root.join(d))
        .collect();
    let checked = check_files(dirs, |path| {
        path.extension()
            .is_some_and(|e| e == "beancount" || e == "bean")
            || path.components().any(|c| c.as_os_str() == "regressions")
    });
    assert!(checked > 500, "only {checked} tracked inputs found");
}

/// Extra inputs, when present: the compat corpus, and whatever directory
/// `RLEDGER_LEXER_DRIFT_DIR` names (e.g. the `fuzz-corpus` branch extracted).
#[test]
fn test_lexer_scanners_match_reference_on_extra_corpora() {
    let mut dirs = vec![root().join("tests/compatibility/files")];
    if let Some(dir) = std::env::var_os("RLEDGER_LEXER_DRIFT_DIR") {
        let dir = PathBuf::from(dir);
        assert!(
            dir.is_dir(),
            "RLEDGER_LEXER_DRIFT_DIR {dir:?} is not a directory"
        );
        dirs.push(dir);
    }
    check_files(dirs, |_| true);
}

/// Every string of up to three characters over the bytes the scanners and
/// the rules they compete with decide on, alone and after a prefix.
#[test]
fn test_lexer_scanners_match_reference_on_all_short_strings() {
    on_big_stack(|| {
        let alphabet = [
            "\"", "\\", ":", ",", ".", "/", "'", "_", "-", "0", "1", "A", "Z", "a", "z", "é",
            "\u{feff}", " ", "\r", "\n", ";", "%", "#", "!", "+", "^", "T", "E", "U",
        ];
        let prefixes = [
            "",
            "A",
            "Assets",
            "Assets:",
            "Assets:B",
            "A:B:C:D",
            "A:B:C:D:",
            "é",
            "\"",
            "\"\\",
            "1",
            "123",
            "1,000",
            "1,00",
            "1234",
            "0001",
            &"TRUE"[..3],
            "TRUE",
            &"FALSE"[..4],
            "NUL",
            "/",
            "/A",
            "/1",
            "AB",
            "A.",
            "2024",
        ];
        for p in prefixes {
            for a in alphabet {
                for b in alphabet {
                    for c in alphabet {
                        let src = format!("{p}{a}{b}{c}");
                        if let Err(d) = check(&src) {
                            panic!("{d}");
                        }
                    }
                }
            }
        }
    });
}

/// Every shape the first-byte fast path (`lex_fast`) takes, cut at every
/// point and with every byte replaced in turn by one the rules it competes
/// with decide on, then followed by each of a few bytes. The fast path takes
/// a token only where it is certain to be logos's; the near misses here are
/// where a slip in its word-at-a-time tests (the date's two words, the
/// blank and string runs read eight bytes at a time, the thousands groups)
/// would make it take one logos does not.
#[test]
fn test_lexer_fast_path_matches_reference_near_its_shapes() {
    on_big_stack(|| {
        let shapes = [
            "2024-01-15",
            "0001-01-01",
            "9999-12-31",
            "2024/1/5",
            "20240-01-01",
            "12345",
            "1.5",
            "1,000",
            "12,345,678.25",
            "999,999",
            "Assets:Bank:Checking-01",
            "A:B1:C",
            "USD",
            "TRUE",
            "FALSE",
            "NULL",
            "\"0123456789abcdef\"",
            "\"a\"",
            "          x",
            "\t \t \t \t \t \tx",
            "#tag-1/x.y_z",
            "^link",
            "key-1_x:",
            "ab:",
            "txn",
            "balance",
            "commodity",
            "pushmeta",
            "; a comment",
            "{{",
            "{#",
            "}}",
            "@@",
            "\r\n",
        ];
        let bytes = [
            "0", "9", "/", ":", "-", ".", ",", "a", "z", "A", "Z", " ", "\t", "\n", "\r", "\"",
            "\\", "é", "_", "#", "^", "{", "}", "@", "'", "!", "\u{7f}",
        ];
        let suffixes = ["", "x", "1", " ", "\n", "-", ":", "\"", "é", ",", "."];
        for shape in shapes {
            let cuts = (0..=shape.len()).filter(|&end| shape.is_char_boundary(end));
            for end in cuts {
                for suffix in suffixes {
                    if let Err(d) = check(&format!("{}{suffix}", &shape[..end])) {
                        panic!("{d}");
                    }
                }
            }
            for (at, ch) in shape.char_indices() {
                for byte in bytes {
                    let variant = format!("{}{byte}{}", &shape[..at], &shape[at + ch.len_utf8()..]);
                    for suffix in suffixes {
                        if let Err(d) = check(&format!("{variant}{suffix}")) {
                            panic!("{d}");
                        }
                    }
                }
            }
        }
    });
}

/// Fragments the generated inputs are made of: the characters the scanned
/// rules turn on, and whole tokens of every kind they compete with.
const ATOMS: &[&str] = &[
    "\"",
    "\\",
    "\\\"",
    "\\\\",
    "\\\n",
    "é",
    "😀",
    "资",
    "\u{feff}",
    "\u{a0}",
    "\u{80}",
    "\u{fefe}",
    "\u{ff00}",
    ":",
    ",",
    ".",
    "'",
    "_",
    "-",
    "/",
    "0",
    "1",
    "9",
    "000",
    ",000",
    "\r",
    "\n",
    "\r\n",
    " ",
    "\t",
    "A",
    "B",
    "Z",
    "a",
    "z",
    "#",
    "^",
    "!",
    "+",
    ";",
    "%",
    "#!",
    "#+",
    "*",
    "@",
    "{",
    "}",
    "?",
    "&",
    "P",
    "T",
    "TRUE",
    "FALSE",
    "NULL",
    "Assets",
    "Assets:",
    "A:B:C:D",
    ":B",
    "2024-01-01",
    "2024/1/5",
    "1,000",
    "1,000.50",
    "USD",
    "/ESM24",
    "txn",
    "key:",
    "#tag",
    "^link",
    // Runs past the eight bytes the fast path reads at a time.
    "2024-01-0",
    "20240-01-01",
    "        ",
    "\t \t \t \t \t",
    "\"0123456789abcdef",
    "Assets:Bank-Account-01",
    "open",
    "pushmeta",
];

fn input() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(ATOMS), 0..48).prop_map(|parts| parts.concat())
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 4096,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn test_lexer_scanners_match_reference_on_generated_inputs(src in input()) {
        // Short enough for the reference's recursion on the test thread.
        let result = check(&src);
        prop_assert!(result.is_ok(), "{}", result.unwrap_err());
    }
}
