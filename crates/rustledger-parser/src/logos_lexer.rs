//! SIMD-accelerated lexer using Logos.
//!
//! This module provides a fast tokenizer for Beancount syntax using the Logos crate,
//! which generates a DFA-based lexer with SIMD optimizations where available.

use logos::Logos;
use rustledger_core::fast_paths::{self, FastPath};
use std::fmt;
use std::ops::Range;

// The leading-BOM strip happens at the `parse()` entry boundary (see
// `crate::bom::strip_leading`). By the time the lexer runs, the source
// is BOM-free at byte 0 by construction. Any U+FEFF byte the lexer
// encounters is therefore mid-file and unrecognized — logos's default
// error path emits a `Token::Error` for it, and the parser's existing
// error classifier (which searches `error_text` for U+FEFF) surfaces
// the dedicated `ParseErrorKind::BomInDirectiveBody` diagnostic.
//
// No BOM-aware lexer callback, no `Token::Bom` variant, and no
// BOM regex in the Token enum — but the `Err(()) => ...` arm in
// `tokenize` DOES contain one mid-file-BOM special case: a BOM that
// starts its line keeps its own extent (elsewhere it starts an invalid run
// to the next blank, like any other error; #2928), and it preserves
// `at_line_start` and advances `last_newline_end` past leading BOM
// bytes in the error span, so indented content on the same logical
// line still emits an `Indent` token. That logic lives in the
// `apply_err_layout_transparency` helper below and is unit-tested
// directly (including the multi-BOM coalesced-Err case that logos
// doesn't produce from real input today but might in the future).

/// A span in the source code (byte offsets).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    /// Start byte offset (inclusive).
    pub start: usize,
    /// End byte offset (exclusive).
    pub end: usize,
}

impl From<Range<usize>> for Span {
    fn from(range: Range<usize>) -> Self {
        Self {
            start: range.start,
            end: range.end,
        }
    }
}

impl From<Span> for Range<usize> {
    fn from(span: Span) -> Self {
        span.start..span.end
    }
}

/// Token types produced by the Logos lexer.
///
/// Horizontal whitespace is emitted as a first-class [`Token::Whitespace`]
/// token (was previously skipped via `#[logos(skip r"[ \t]+")]`). The
/// existing [`tokenize`] entry point filters whitespace out for
/// backward-compat with the AST-style parser; the new
/// [`tokenize_lossless`] entry point keeps them so the CST can
/// reconstruct source byte-for-byte. Both paths share the same Logos
/// implementation — there is exactly one tokenization pass per file.
///
/// # No rule may loop through more than one DFA state
///
/// logos's default code generation makes each DFA state a function, and a
/// transition a call to the next state's function. A state that loops onto
/// itself becomes a plain loop, but a cycle through two or more states is a
/// recursion: one call for each time round it. In a release wasm32 build
/// (no tail calls) that overflowed the stack at about 10 KB of
/// `1,000,000,...` or `Assets:B:B:...`, and in a debug build at a few
/// thousand repetitions of any such shape (#2789). It was fixed once with
/// logos's `state_machine_codegen`, at about a third more lexing
/// instructions; the shapes that needed it are now scanned by hand instead:
///
/// * text that can hold non-ASCII characters (a UTF-8 decode is a cycle of
///   states): strings, accounts, the four comment kinds;
/// * a string's escapes (`\\.` alternating with `[^"\\]`);
/// * an account's segments (`(:...)+`);
/// * a currency that must end with a letter or digit (`[A-Z0-9'._-]*[A-Z0-9]`
///   alternates between an accepting and a non-accepting state);
/// * a number's thousands groups (`(,[0-9]{3})*`).
///
/// Each of those rules keeps a regex for its common shape that loops only
/// in single states (ASCII text: `USD`, `Assets:Bank:Checking`, `"Payee"`,
/// a comment), so the DFA still lexes nearly every token, plus a regex or
/// literal for the token's first characters, which the DFA falls back to
/// when the common shape does not finish the token. A callback (`lex_*`
/// below) then scans the rest with a loop and returns exactly the token,
/// span and error the old regex gave (its longest match, against every rule
/// it competed with). Scanning every such token by hand instead cost about
/// 4% of `rledger check`'s instructions, more than the state machine did:
/// a callback is a call per token, where the DFA's own loops are inline.
/// The old regexes are kept, verbatim, as the reference in
/// `tests/lexer_scanner_drift.rs`, which compares the two lexers on the
/// corpus and on generated inputs: change a scanner here, change it there.
/// `tests/lexer_no_recursive_states.rs` runs logos's code generator over
/// this enum and fails if any state cycle is left, so a new rule that loops
/// through two states fails there, before any input reaches it.
#[derive(Logos, Debug, Clone, PartialEq, Eq)]
pub enum Token<'src> {
    /// Horizontal whitespace (`[ \t]+`). Significant for the CST and
    /// for the existing indent post-processing in [`tokenize`]; both
    /// callers handle this variant.
    #[regex(r"[ \t]+")]
    Whitespace(&'src str),
    // ===== Literals =====
    /// A date: beancount's `DATE` rule, `[0-9]{4,}[-/][0-9]+[-/][0-9]+`, so
    /// single-digit fields (`2024-1-5`), `/` separators and extra leading zeros
    /// (`02024-01-01`, `2024-001-01`) all lex as one date, as in beancount
    /// (#2808). Whether the fields form a real date is decided when the token is
    /// read, by `parse_date_token`, as beancount decides it when its lexer
    /// builds the date.
    #[regex(r"[0-9]{4,}[-/][0-9]+[-/][0-9]+")]
    Date(&'src str),

    /// A number with optional thousands separators and decimals.
    /// Examples: 123, 1,234.56, 1234.5678, 1. (trailing decimal)
    /// Negative numbers are handled as unary minus (`-` token + number)
    /// to allow subtraction expressions like `3-2` to parse correctly.
    /// Python beancount v3 requires an integer part before the decimal point.
    /// Leading decimals like `.50` are rejected per the beancount v3 spec.
    ///
    /// ASCII digits only, as beancount's `[0-9]`: the regex `\d` is any
    /// Unicode digit, so `५` (Devanagari five) lexed as a number here, a
    /// metadata value `kk: ५` was dropped with no error, and `५$५` was
    /// three tokens where beancount reads one invalid token.
    ///
    /// The rule is `([0-9]{1,3}(,[0-9]{3})*|[0-9]+)(\.[0-9]*)?`. Its
    /// thousands groups loop through four states, so the regex here is the
    /// `[0-9]+(\.[0-9]*)?` branch and `lex_number` adds the groups (see "No
    /// rule may loop through more than one DFA state" above).
    #[regex(r"[0-9]+(\.[0-9]*)?", lex_number)]
    Number(&'src str),

    /// A double-quoted string (handles escape sequences).
    /// The slice includes the quotes.
    ///
    /// The rule is `"([^"\\]|\\.)*"`. A string of ASCII text without a
    /// `\\` is matched by the first regex below, which loops in one state;
    /// any other (an escape, non-ASCII text, no closing quote) makes the DFA
    /// fall back to the opening quote, which `lex_string` scans from.
    #[regex(r#""[^"\\\x{80}-\x{10FFFF}]*""#)]
    #[token("\"", lex_string)]
    String(&'src str),

    /// An account name like Assets:Bank:Checking, Капитал:Retained-Earnings,
    /// or 资产:银行:支票.
    ///
    /// This is beancount 3.2.3's lexer rule (`lexer.l`, #2906):
    ///
    /// ```text
    /// ACCOUNTTYPE  ([A-Z]|{UTF-8-ONLY})([A-Za-z0-9\-]|{UTF-8-ONLY})*
    /// ACCOUNTNAME  ([A-Z0-9]|{UTF-8-ONLY})([A-Za-z0-9\-]|{UTF-8-ONLY})*
    /// ACCOUNT      {ACCOUNTTYPE}(:{ACCOUNTNAME})+
    /// ```
    ///
    /// so ANY non-ASCII character can start or continue a component:
    /// `Assets:٣` (an Arabic-Indic digit), `Assets:éclair` and `Assets:😀` are
    /// each one account token. Which of them is a valid account NAME is decided
    /// after lexing, as beancount decides it (its grammar checks every account
    /// token against a regex and reports `Invalid account name`): see
    /// [`is_valid_account_name`], whose verdict the validator reports as
    /// `E1005`. A component used to have to START with `\p{Lu}`, `\p{Lo}`,
    /// `\p{Lt}` or a digit here, which split `Assets:٣Foo` into stray tokens,
    /// so ledgers beancount loads failed to parse.
    ///
    /// The non-ASCII allowance inside a component (#1930) matches what
    /// beancount accepts, which is broader than letters: `Assets:CORP✨`
    /// (`So`), `Assets:CORP½` (`No`) and `Assets:CORP→` all load there.
    ///
    /// Restricted to NON-ASCII beyond `[A-Za-z0-9-]` on purpose, and that is
    /// the safety argument: every character with syntactic meaning in beancount
    /// (`@ # ^ { } " ; , * ! ~ ( ) :`) is ASCII, so an account name cannot
    /// swallow a price annotation, tag or cost brace. And no other token
    /// (currency, number, date, keyword, tag, link, key) starts with a
    /// non-ASCII character, so a non-ASCII start is never ambiguous.
    ///
    /// One deliberate difference: a BOM (U+FEFF) does not START an account
    /// here (it may continue one). beancount lexes `\u{feff}Assets:A` as one
    /// account and rejects the name; here a BOM at the start of a line stays its
    /// own layout-transparent error token (`apply_err_layout_transparency`), so
    /// the directive of a concatenated file after it still parses, under the
    /// `BomInDirectiveBody` diagnostic. Anywhere else it starts an invalid run
    /// to the next blank (#2928), unless an account follows it: then the run
    /// of BOMs is its own token there too, so it is reported as the stray BOM
    /// it is, and the account lexes as one (`bom_led_account`).
    /// beancount reads the BOMs into the account and rejects the name when it
    /// loads.
    ///
    /// KNOWN SHARP EDGE: the non-ASCII range includes Unicode whitespace,
    /// control and line-separator characters (NBSP U+00A0, LINE SEPARATOR
    /// U+2028, NEL U+0085, ZWSP U+200B and friends), so `Assets:A<NBSP>B`
    /// lexes as ONE account whose name is visually indistinguishable from
    /// `Assets:A B`. That is deliberate: beancount accepts every one of those
    /// inside an account name (verified individually), so excluding them would
    /// reject files beancount loads. If this is ever revisited it should be as
    /// a lint over account names, not a lexer restriction, so the file still
    /// parses.
    ///
    /// The account type prefix is validated later against options (`name_assets`, etc.).
    ///
    /// The rule is
    /// `([A-Z]|[\x{80}-\x{FEFE}\x{FF00}-\x{10FFFF}])([A-Za-z0-9\-]|[\x{80}-\x{10FFFF}])*(:([A-Z0-9]|[\x{80}-\x{10FFFF}])([A-Za-z0-9\-]|[\x{80}-\x{10FFFF}])*)+`,
    /// An account of one to four segments of ASCII text is matched by the
    /// regex below (each bounded repetition is states of its own, each
    /// looping on itself), and `lex_account` scans on when non-ASCII text or a
    /// fifth segment follows. Any other account (non-ASCII text before its
    /// first `:`) is found by `lex_word` (see [`Token::True`]).
    #[regex(r"[A-Z][A-Za-z0-9\-]*(:[A-Z0-9][A-Za-z0-9\-]*){1,4}", lex_account)]
    Account(&'src str),

    /// A currency/commodity code like USD, EUR, AAPL, BTC, or single-char tickers like T, V, F.
    /// Uppercase letters, can contain digits, apostrophes, dots, underscores, hyphens,
    /// and must END with a letter or digit: `CAC_` is `CAC` followed by a stray `_`.
    /// BOTH alternatives are beancount's rules exactly (`lexer.l`, #2802): the plain
    /// form is `[A-Z][A-Z0-9'._-]*[A-Z0-9]` or a lone capital letter (beancount's
    /// `CAPITAL`, which it lexes only before whitespace; that part is checked on
    /// directive header lines by `cst::directive_header`, not here).
    /// Single-character currencies (e.g., T for AT&T, V for Visa) are valid NYSE/NASDAQ tickers.
    /// Note: Single-char currencies are disambiguated from transaction flags in the parser.
    /// Also supports `/` prefix for options/futures contracts (e.g., `/ESM24`, `/6J`,
    /// `/LOX21_211204_P100.25`). The `/` form is beancount's rule exactly
    /// (`lexer.l`): after the slash it must contain an uppercase letter, and
    /// it ends with a letter or digit, so `/1.14` is a division and `/6J` (a
    /// futures symbol beancount's own comment uses) is a currency. Longest
    /// match decides between it and `Slash`, as in flex: `10 /6J` is an amount
    /// in `/6J`, `10/6` a division.
    ///
    /// The rule is
    /// `/[A-Z0-9'._-]*[A-Z]([A-Z0-9'._-]*[A-Z0-9])?|[A-Z]([A-Z0-9'._-]*[A-Z0-9])?`,
    /// with priority 3 over `Flag` for a single uppercase letter. The `/` form
    /// is scanned by `lex_slash` (the rule of [`Token::Slash`]), the other by
    /// `lex_word` (the rule of [`Token::True`]).
    Currency(&'src str),

    /// A tag like #tag-name.
    #[regex(r"#[a-zA-Z0-9-_/.]+")]
    Tag(&'src str),

    /// A link like ^link-name.
    #[regex(r"\^[a-zA-Z0-9-_/.]+")]
    Link(&'src str),

    // ===== Keywords =====
    // Using #[token] for exact matches (higher priority than regex)
    /// The `txn` keyword for transactions.
    #[token("txn")]
    Txn,
    /// The `balance` directive keyword.
    #[token("balance")]
    Balance,
    /// The `open` directive keyword.
    #[token("open")]
    Open,
    /// The `close` directive keyword.
    #[token("close")]
    Close,
    /// The `commodity` directive keyword.
    #[token("commodity")]
    Commodity,
    /// The `pad` directive keyword.
    #[token("pad")]
    Pad,
    /// The `event` directive keyword.
    #[token("event")]
    Event,
    /// The `query` directive keyword.
    #[token("query")]
    Query,
    /// The `note` directive keyword.
    #[token("note")]
    Note,
    /// The `document` directive keyword.
    #[token("document")]
    Document,
    /// The `price` directive keyword.
    #[token("price")]
    Price,
    /// The `custom` directive keyword.
    #[token("custom")]
    Custom,
    /// The `option` directive keyword.
    #[token("option")]
    Option_,
    /// The `include` directive keyword.
    #[token("include")]
    Include,
    /// The `plugin` directive keyword.
    #[token("plugin")]
    Plugin,
    /// The `pushtag` directive keyword.
    #[token("pushtag")]
    Pushtag,
    /// The `poptag` directive keyword.
    #[token("poptag")]
    Poptag,
    /// The `pushmeta` directive keyword.
    #[token("pushmeta")]
    Pushmeta,
    /// The `popmeta` directive keyword.
    #[token("popmeta")]
    Popmeta,
    /// The `TRUE` boolean literal. Only the upper-case spelling, as in
    /// beancount (`TRUE` is its only rule): `True` and `true` are its
    /// `Invalid token`, and were read as booleans here (#2813).
    ///
    /// This variant carries the lexer's rules for every other word that
    /// starts with an uppercase letter or a non-ASCII character (a BOM
    /// aside): the [`Token::Currency`], `TRUE`, `FALSE` or `NULL` that the
    /// longest match of those rules gave, an account that the
    /// [`Token::Account`] regex does not match, or the error. A run of
    /// uppercase letters and digits that nothing a word may hold follows
    /// (`USD`, `TRUE`) is decided by `lex_upper` from its text; any other
    /// word by `lex_word`, which scans it whole. One rule for all of them,
    /// because which of them a word is is only known at its end (`TRUEX` is a
    /// currency, `TRUE:A` an account), and it is on a unit variant because
    /// only a unit variant's callback may return any token. Priority 3, as
    /// `Currency` had, over `Flag` for a single uppercase letter.
    #[regex(r"[A-Z][A-Z0-9]*", lex_upper, priority = 3)]
    #[regex(r"[\x{80}-\x{FEFE}\x{FF00}-\x{10FFFF}]", lex_word)]
    True,
    /// The `FALSE` boolean literal, upper case only, as `TRUE` (#2813).
    /// Lexed by `lex_upper` (see [`Token::True`]).
    False,
    /// The `NULL` literal. Lexed by `lex_upper` (see [`Token::True`]).
    Null,

    // ===== Punctuation =====
    // Order matters: longer tokens first
    /// Double left brace `{{` for cost specifications (legacy total cost).
    #[token("{{")]
    LDoubleBrace,
    /// Double right brace `}}` for cost specifications.
    #[token("}}")]
    RDoubleBrace,
    /// Left brace with hash `{#` for total cost (new syntax).
    #[token("{#")]
    LBraceHash,
    /// Left brace `{` for cost specifications.
    #[token("{")]
    LBrace,
    /// Right brace `}` for cost specifications.
    #[token("}")]
    RBrace,
    /// Left parenthesis `(` for expressions.
    #[token("(")]
    LParen,
    /// Right parenthesis `)` for expressions.
    #[token(")")]
    RParen,
    /// Double at-sign `@@` for total cost.
    #[token("@@")]
    AtAt,
    /// At-sign `@` for unit cost.
    #[token("@")]
    At,
    /// Colon `:` separator.
    #[token(":")]
    Colon,
    /// Comma `,` separator.
    #[token(",")]
    Comma,
    /// Tilde `~` for tolerance.
    #[token("~")]
    Tilde,
    /// Pipe `|` for deprecated payee/narration separator.
    #[token("|")]
    Pipe,
    /// Plus `+` operator.
    #[token("+")]
    Plus,
    /// Minus `-` operator.
    #[token("-")]
    Minus,
    /// Star `*` for cleared transactions and multiplication.
    #[token("*")]
    Star,
    /// Slash `/` for division. Its rule is also the `/` form of
    /// [`Token::Currency`] (`/ESM24`): `lex_slash` returns the currency when
    /// one follows, as the longest match did.
    #[token("/", lex_slash)]
    Slash,

    // ===== Transaction Flags =====
    /// Pending flag `!` for incomplete transactions.
    #[token("!")]
    Pending,

    /// Other transaction flags: P S T C U R M ? &
    /// Note: # and % are handled as comments when followed by space
    #[regex(r"[PSTCURM?&]")]
    Flag(&'src str),

    // ===== Structural =====
    /// Newline (significant in Beancount for directive boundaries).
    #[regex(r"\r?\n")]
    Newline,

    /// A comment starting with semicolon.
    /// The slice includes the semicolon.
    ///
    /// This and the three comment kinds below are `<start>[^\n\r]*`. Their
    /// regexes take ASCII text only (non-ASCII text loops through the states
    /// of a UTF-8 decode), and `lex_to_line_end` scans the rest of the line.
    #[regex(r";[^\n\r\x{80}-\x{10FFFF}]*", lex_to_line_end, allow_greedy = true)]
    Comment(&'src str),

    /// Hash token `#` used as separator in cost specs: `{per_unit # total currency}`
    /// Note: In Python beancount, `#` is only a comment at the START of a line.
    /// Mid-line `# text` is NOT a comment - it's either a cost separator or syntax error.
    /// Start-of-line hash comments are handled in post-processing (tokenize function).
    #[token("#")]
    Hash,

    /// A percent comment (ledger-style).
    /// Python beancount accepts % as a comment character for ledger compatibility.
    #[regex(r"%[^\n\r\x{80}-\x{10FFFF}]*", lex_to_line_end, allow_greedy = true)]
    PercentComment(&'src str),

    /// Shebang line at start of file (e.g., #!/usr/bin/env bean-web).
    /// Treated as a comment-like directive to skip.
    #[regex(r"#![^\n\r\x{80}-\x{10FFFF}]*", lex_to_line_end, allow_greedy = true)]
    Shebang(&'src str),

    /// Emacs org-mode directive (e.g., "#+STARTUP: showall").
    /// These are Emacs configuration lines that should be skipped.
    #[regex(r"#\+[^\n\r\x{80}-\x{10FFFF}]*", lex_to_line_end, allow_greedy = true)]
    EmacsDirective(&'src str),

    /// A metadata key (identifier followed by colon).
    /// Examples: filename:, lineno:, custom-key:, nameOnCard:
    /// The slice includes the trailing colon. Keys must start with a lowercase ASCII letter
    /// per the beancount v3 spec. Keys starting with uppercase are rejected.
    ///
    /// At least TWO characters before the colon (`+`, not `*`) — beancount's
    /// key rule is a lowercase letter followed by one or more further
    /// characters, so a bare `k:` does not lex as a key there at all and the
    /// file fails to load. We accepted it (#1955).
    ///
    /// Only the LENGTH diverged. Every other part of this rule already matched:
    /// `kk`, `k1`, `k-` and `k_` are accepted by both tools, and an uppercase
    /// start like `A:` is rejected by both. So this is deliberately a minimal
    /// `*` -> `+` rather than a rewrite of the character classes.
    #[regex(r"[a-z][a-zA-Z0-9_-]+:")]
    MetaKey(&'src str),

    /// Indentation token (inserted by post-processing, not by Logos).
    /// Contains the number of leading spaces.
    /// This is a placeholder - actual indentation detection happens in [`tokenize`].
    Indent(usize),

    /// Deep indentation (3+ spaces) - used for posting-level metadata.
    DeepIndent(usize),

    /// A run of blanks (`[ \t\r]`) that starts its line, holds a stray `\r`
    /// (one not part of a CRLF line end) and has more of its line after it
    /// (inserted by post-processing, not by Logos). Trivia, but no indent:
    /// beancount's indent rule does not take a run holding a `\r`, so the line
    /// reads as if it started at column 0 (`\r2024-01-01 open Assets:A` is an
    /// `open`). See `TokenIter::stray_cr_trivia_end`.
    CrBlank(&'src str),

    /// Error token for unrecognized input.
    /// Contains the invalid source text for better error messages.
    Error(&'src str),
}

// ===== Hand-written scanners =====
//
// The rules whose regexes looped through two or more DFA states (see "No rule
// may loop through more than one DFA state" on `Token`). Each is called with
// the lexer standing after what the rule's own regex matched (the token's
// common shape, or its first characters), and extends the token to the end
// the old regex's longest match had, or fails where the old DFA failed. The
// small ones (`lex_upper`, `lex_account`, `lex_number`, `lex_to_line_end`)
// run for every token of their rule, so they test one byte before doing
// more; the scans of the rare shapes (`lex_word`, `lex_string`,
// `account_rest_end`) are out of line.
//
// They read bytes, not chars: the source is a `&str`, every byte of a
// non-ASCII character is `>= 0x80` and none of an ASCII one is, so a run of
// "ASCII class or any non-ASCII character" is a run of bytes in the class or
// `>= 0x80`, and it always ends on a char boundary.
//
// DELIBERATE COPY: these are a second implementation of the regexes quoted
// on each variant. `tests/lexer_scanner_drift.rs` keeps those regexes,
// verbatim, as a logos enum of its own and compares the two lexers token for
// token (kind, span, error) on every tracked ledger, the fuzz regressions,
// the fuzz corpus when it is extracted, and generated inputs. A change to a
// scanner here must be made to the reference rule there.

type Lex<'s> = logos::Lexer<'s, Token<'s>>;

/// `[A-Za-z0-9\-]|[\x{80}-\x{10FFFF}]`: an account component's characters.
const ACCOUNT: u8 = 1;
/// `[A-Z0-9]|[\x{80}-\x{10FFFF}]`: a sub-component's first character.
const SEGMENT_START: u8 = 2;
/// `[A-Z0-9'._-]`: a currency's characters.
const CURRENCY: u8 = 4;
/// `[A-Z0-9]`: the characters a currency may end with.
const CURRENCY_END: u8 = 8;

/// The classes above of every byte, so a scan tests one table entry.
static WORD_CLASS: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut byte: u8 = 0;
    loop {
        let (upper, digit) = (byte.is_ascii_uppercase(), byte.is_ascii_digit());
        let mut class = 0;
        if byte.is_ascii_alphanumeric() || byte == b'-' || byte >= 0x80 {
            class |= ACCOUNT;
        }
        if upper || digit || byte >= 0x80 {
            class |= SEGMENT_START;
        }
        if upper || digit || matches!(byte, b'\'' | b'.' | b'_' | b'-') {
            class |= CURRENCY;
        }
        if upper || digit {
            class |= CURRENCY_END;
        }
        table[byte as usize] = class;
        if byte == u8::MAX {
            break table;
        }
        byte += 1;
    }
};

#[inline]
fn class_at(bytes: &[u8], at: usize) -> u8 {
    bytes.get(at).map_or(0, |&b| WORD_CLASS[b as usize])
}

/// The end of the run of bytes from `from` whose class has a bit of `class`.
#[inline]
fn skip_class(bytes: &[u8], from: usize, class: u8) -> usize {
    let rest = bytes.get(from..).unwrap_or_default();
    from + rest
        .iter()
        .position(|&b| WORD_CLASS[b as usize] & class == 0)
        .unwrap_or(rest.len())
}

/// Extend the lexer's token to end at `end`.
#[inline]
fn bump_to(lex: &mut Lex<'_>, end: usize) {
    let at = lex.span().end;
    lex.bump(end - at);
}

/// The first byte at or after `from` that is `a` or `b`, eight bytes at a
/// time (a word with neither has no zero byte after XOR with either).
#[inline]
fn find_either(bytes: &[u8], from: usize, a: u8, b: u8) -> Option<usize> {
    const ONES: u64 = u64::from_ne_bytes([0x01; 8]);
    const HIGHS: u64 = u64::from_ne_bytes([0x80; 8]);
    let zero_bytes = |x: u64| x.wrapping_sub(ONES) & !x & HIGHS;
    let (wa, wb) = (ONES * u64::from(a), ONES * u64::from(b));
    let mut at = from;
    while let Some(chunk) = bytes.get(at..).and_then(<[u8]>::first_chunk::<8>) {
        let word = u64::from_le_bytes(*chunk);
        // The lowest flagged byte is exact: a false flag only ever sits
        // above a true one.
        let hits = zero_bytes(word ^ wa) | zero_bytes(word ^ wb);
        if hits != 0 {
            return Some(at + (hits.trailing_zeros() / 8) as usize);
        }
        at += 8;
    }
    bytes
        .get(at..)?
        .iter()
        .position(|&c| c == a || c == b)
        .map(|n| at + n)
}

/// `Number`'s rule after its `[0-9]+(\.[0-9]*)?` branch: the
/// `[0-9]{1,3}(,[0-9]{3})*(\.[0-9]*)?` branch, when it is longer. It is only
/// longer with at least one group, so only after a run of one to three digits
/// (the whole match so far) followed by `,ddd`; each group is then `,` and
/// exactly three digits, taken while they follow, and the decimals after the
/// last one.
#[inline]
fn lex_number<'s>(lex: &mut Lex<'s>) -> &'s str {
    let span = lex.span();
    let end = number_end(lex.source().as_bytes(), span.start, span.end);
    if end > span.end {
        bump_to(lex, end);
    }
    lex.slice()
}

/// `String`'s rule, `"([^"\\]|\\.)*"`, after its opening quote: up to the
/// first unescaped `"`. An escape is `\` and any character but `\n` (`.`).
/// With no closing quote, the error runs to where the old DFA stopped: the
/// `\n` after a `\`, or the end of the input.
// Out of line: only the shapes the DFA's own rules leave (see the variants'
// docs) reach it.
#[inline(never)]
fn lex_string<'s>(lex: &mut Lex<'s>) -> Result<&'s str, ()> {
    let bytes = lex.source().as_bytes();
    let mut at = lex.span().end;
    let failed_at = loop {
        match find_either(bytes, at, b'"', b'\\') {
            None => break bytes.len(),
            Some(quote) if bytes[quote] == b'"' => {
                bump_to(lex, quote + 1);
                return Ok(lex.slice());
            }
            // A `\`: the escaped character's first byte is skipped; any
            // further bytes of it are `>= 0x80`, neither `"` nor `\`.
            Some(backslash) => match bytes.get(backslash + 1) {
                None | Some(b'\n') => break backslash + 1,
                Some(_) => at = backslash + 2,
            },
        }
    };
    bump_to(lex, failed_at);
    Err(())
}

/// The comment rules, `<start>[^\n\r]*`: to the line's end.
#[inline]
fn lex_to_line_end<'s>(lex: &mut Lex<'s>) -> &'s str {
    let bytes = lex.source().as_bytes();
    let end = find_either(bytes, lex.span().end, b'\n', b'\r').unwrap_or(bytes.len());
    bump_to(lex, end);
    lex.slice()
}

/// The end of the longest `[A-Z0-9'._-]*[A-Z0-9]` from `from`, or `from` when
/// there is none: the end of the last letter or digit in the run.
#[inline]
fn currency_tail_end(bytes: &[u8], from: usize) -> usize {
    let (mut at, mut end) = (from, from);
    loop {
        let class = class_at(bytes, at);
        if class & CURRENCY == 0 {
            return end;
        }
        at += 1;
        if class & CURRENCY_END != 0 {
            end = at;
        }
    }
}

/// `Slash`'s rule and `Currency`'s `/` form,
/// `/[A-Z0-9'._-]*[A-Z]([A-Z0-9'._-]*[A-Z0-9])?`, after the `/`: a currency
/// when the run of currency characters after it holds an uppercase letter,
/// ending after the run's last letter or digit (which that letter is, or
/// follows); otherwise the slash alone.
#[inline]
fn lex_slash<'s>(lex: &mut Lex<'s>) -> Token<'s> {
    let bytes = lex.source().as_bytes();
    let from = lex.span().end;
    let mut at = from;
    while class_at(bytes, at) & CURRENCY != 0 {
        if bytes[at].is_ascii_uppercase() {
            bump_to(lex, currency_tail_end(bytes, from));
            return Token::Currency(lex.slice());
        }
        at += 1;
    }
    Token::Slash
}

/// `[A-Z][A-Z0-9]*`, the common start of a currency, a literal and an
/// account. When the byte after it can go on any of them (a letter, a
/// digit, `-`, `'`, `.`, `_`, `:` or a non-ASCII character), `lex_word`
/// decides the word; otherwise it is the currency or literal it spells.
#[allow(clippy::inline_always)]
#[inline(always)]
fn lex_upper<'s>(lex: &mut Lex<'s>) -> Result<Token<'s>, ()> {
    let bytes = lex.source().as_bytes();
    let end = lex.span().end;
    if class_at(bytes, end) & (ACCOUNT | CURRENCY) != 0 || bytes.get(end) == Some(&b':') {
        return lex_word(lex);
    }
    Ok(currency_or_literal(lex.slice()))
}

/// The literal `word` spells (a literal outranks a currency of the same
/// length), or the currency.
#[inline]
const fn currency_or_literal(word: &str) -> Token<'_> {
    match word.as_bytes() {
        b"TRUE" => Token::True,
        b"FALSE" => Token::False,
        b"NULL" => Token::Null,
        _ => Token::Currency(word),
    }
}

/// `Account`'s regex after its match: the account goes on when non-ASCII
/// text continues its last component, or a `:` and a sub-component's first
/// character follow (a fifth segment, or one that starts non-ASCII).
#[allow(clippy::inline_always)]
#[inline(always)]
fn lex_account<'s>(lex: &mut Lex<'s>) -> &'s str {
    let bytes = lex.source().as_bytes();
    let end = lex.span().end;
    let goes_on = match bytes.get(end) {
        Some(&b) if b >= 0x80 => true,
        Some(b':') => class_at(bytes, end + 1) & SEGMENT_START != 0,
        _ => false,
    };
    if goes_on {
        bump_to(lex, account_rest_end(bytes, end));
    }
    lex.slice()
}

/// The end of the account whose component goes on at `at`: the rest of that
/// component, then each `:` that a sub-component's first character follows,
/// with that component.
#[inline(never)]
fn account_rest_end(bytes: &[u8], at: usize) -> usize {
    let mut at = skip_class(bytes, at, ACCOUNT);
    while bytes.get(at) == Some(&b':') && class_at(bytes, at + 1) & SEGMENT_START != 0 {
        at = skip_class(bytes, at + 2, ACCOUNT);
    }
    at
}

/// Every word that starts with `[A-Z]` or a non-ASCII character other than a
/// BOM and that the DFA's rules do not decide (see [`Token::True`]), from
/// the start of the word whatever the lexer has matched of it: the longest match of `Account`, `Currency` (its `[A-Z]`
/// form) and the `TRUE`, `FALSE` and `NULL` literals, as logos chose it.
///
/// * An account is the first character, the run of component characters
///   after it, and then each `:` that a sub-component's first character
///   follows, with that component's run. It is a match with at least one
///   sub-component, and then always the longest: a currency or literal stops
///   at the first `:`, lowercase letter or non-ASCII character.
/// * Otherwise, after an uppercase letter, the currency
///   `[A-Z]([A-Z0-9'._-]*[A-Z0-9])?`, or the literal it spells (a literal
///   outranks a currency of the same length).
/// * Otherwise, after a non-ASCII character, no rule matched: the error runs
///   to where the old DFA stopped, the end of the component run, or the
///   character after it when that is a `:` (read, then nothing follows it).
///
/// One pass over the first component serves both the account and the
/// currency: it ends where the account's run does, and records where the
/// currency's run would end while that run lasts. The common shapes are
/// runs of one class (`USD`, `Assets`, `Bank`), each skipped by a plain
/// loop over the class table.
// Out of line: only the shapes the DFA's own rules leave (see the variants'
// docs) reach it.
#[inline(never)]
fn lex_word<'s>(lex: &mut Lex<'s>) -> Result<Token<'s>, ()> {
    let bytes = lex.source().as_bytes();
    let start = lex.span().start;
    let first_end = lex.span().end;
    // `[A-Z0-9]`: in both runs, and the currency may end after any of them.
    let mut at = skip_class(bytes, first_end, CURRENCY_END);
    let mut in_currency = bytes[start].is_ascii_uppercase();
    let mut currency_end = at;
    loop {
        let class = class_at(bytes, at);
        if class & ACCOUNT == 0 {
            break;
        }
        if class & CURRENCY == 0 {
            // A lowercase letter or a non-ASCII character: the currency's
            // run ends here, the account's goes on.
            in_currency = false;
            at = skip_class(bytes, at + 1, ACCOUNT);
            break;
        }
        // `-`, or a letter or digit after one: still in both runs.
        at += 1;
        if class & CURRENCY_END != 0 {
            currency_end = at;
        }
    }
    let root_end = at;
    let mut account_end = None;
    while bytes.get(at) == Some(&b':') && class_at(bytes, at + 1) & SEGMENT_START != 0 {
        at = skip_class(bytes, at + 2, ACCOUNT);
        account_end = Some(at);
    }
    if let Some(end) = account_end {
        bump_to(lex, end);
        return Ok(Token::Account(lex.slice()));
    }
    if !bytes[start].is_ascii_uppercase() {
        let failed_at = root_end + usize::from(bytes.get(root_end) == Some(&b':'));
        bump_to(lex, failed_at);
        return Err(());
    }
    if in_currency {
        // The run goes on past the component with `'`, `.` or `_`.
        let tail_end = currency_tail_end(bytes, root_end);
        if tail_end > root_end {
            currency_end = tail_end;
        }
    }
    bump_to(lex, currency_end);
    Ok(currency_or_literal(lex.slice()))
}

// ===== The first-byte fast path =====
//
// logos's generated lexer pays for every token in calls: a call into the
// root state, a tail call into each state the token passes through, a
// dispatch on the matched rule, and a callback for the hand-scanned rules
// above, which `TokenIter` then dispatches on again. About 70 instructions a
// token on a 10K-transaction ledger, for tokens of about five bytes. Most
// tokens of a ledger are of a few shapes whose rule the first byte alone
// decides, or decides between rules whose longest match one short scan
// settles: blanks, line breaks, dates and numbers, ASCII strings and
// accounts, currencies, keywords and metadata keys, and the punctuation.
// `RawLexer` lexes those itself, and hands every other token to logos, which
// lexes it as it always has. `TokenIter::next_kind` runs the same shapes for
// the CST, which keeps only each token's kind and span, without building
// their text at all.
//
// DELIBERATE COPY of those rules, kept exact by construction where it can
// be: each shape below is taken only where the token it makes is certain to
// be the one logos makes (its longest match, and the callback's extension),
// and anything else (a non-ASCII byte in an account, a keyword glued to a
// letter, an unterminated or escaped string, a lone `\r`, a `/`, every
// error) returns `None` and goes to logos. `raw_tokens` exposes this lexer
// so `tests/lexer_scanner_drift.rs` compares it with logos and with the
// reference rules on every input that test lexes, and the unit test
// `rewrite_free_tokens_lex_as_before` compares `TokenIter`'s tokens and the
// CST's kinds with and without every fast path. Change a rule of `Token` and
// the shapes here that it competes with, together.

/// `[A-Za-z0-9\-]`: an account component's ASCII characters.
const ASCII_ACCOUNT: u8 = 16;
/// `[a-zA-Z0-9_-]`: a metadata key's characters after the first.
const KEY: u8 = 32;
/// `[a-zA-Z0-9-_/.]`: a tag's or link's characters.
const TAG: u8 = 64;
/// `[0-9]`.
const DIGIT: u8 = 128;

/// The fast path's classes of every byte (`WORD_CLASS` holds the scanners').
static FAST_CLASS: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut byte: u8 = 0;
    loop {
        let mut class = 0;
        if byte.is_ascii_alphanumeric() || byte == b'-' {
            class |= ASCII_ACCOUNT;
        }
        if byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_' {
            class |= KEY;
        }
        if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'/' | b'.') {
            class |= TAG;
        }
        if byte.is_ascii_digit() {
            class |= DIGIT;
        }
        table[byte as usize] = class;
        if byte == u8::MAX {
            break table;
        }
        byte += 1;
    }
};

/// The end of the run of bytes from `from` in the fast path's `class`.
#[inline]
fn skip_fast(bytes: &[u8], from: usize, class: u8) -> usize {
    let rest = bytes.get(from..).unwrap_or_default();
    from + rest
        .iter()
        .position(|&b| FAST_CLASS[b as usize] & class == 0)
        .unwrap_or(rest.len())
}

const LOW7: u64 = u64::from_ne_bytes([0x7f; 8]);
const HIGH: u64 = u64::from_ne_bytes([0x80; 8]);
const fn splat(byte: u8) -> u64 {
    u64::from_ne_bytes([byte; 8])
}

/// The high bit of each byte of `x` that is zero, and no other bit. Exact
/// for every byte (no borrow runs from one byte into the next).
#[inline]
const fn zero_bytes(x: u64) -> u64 {
    !(((x & LOW7) + LOW7) | x | LOW7)
}

/// The first byte at or after `from` that `hits` flags in its 8-byte word
/// (the high bit of each byte that ends the run), or the end of `bytes`.
#[inline]
fn find_word(
    bytes: &[u8],
    from: usize,
    hits: impl Fn(u64) -> u64,
    scalar: impl Fn(u8) -> bool,
) -> usize {
    let mut at = from;
    while let Some(chunk) = bytes.get(at..).and_then(<[u8]>::first_chunk::<8>) {
        let found = hits(u64::from_le_bytes(*chunk));
        if found != 0 {
            return at + (found.trailing_zeros() / 8) as usize;
        }
        at += 8;
    }
    let rest = bytes.get(at..).unwrap_or_default();
    at + rest.iter().position(|&b| scalar(b)).unwrap_or(rest.len())
}

/// The end of a `YYYY-MM-DD` date at `at` (a digit), the common shape of
/// the `Date` rule, read as two words; `None` for any other shape.
#[inline]
fn iso_date_end(bytes: &[u8], at: usize) -> Option<usize> {
    let head = u64::from_le_bytes(*bytes.get(at..)?.first_chunk::<8>()?);
    // Each byte minus what it must be (`0` or `-`): a date's are all at
    // most 9, and those of its two `-` zero.
    let pattern = u64::from_le_bytes(*b"0000-00-");
    let offset = head ^ pattern;
    let dashes = 0xff00_00ff_0000_0000;
    if (((offset & LOW7) + splat(0x7f - 9)) | offset) & HIGH != 0 || offset & dashes != 0 {
        return None;
    }
    match bytes.get(at + 8..at + 11) {
        Some([a, b, c]) if a.is_ascii_digit() && b.is_ascii_digit() && !c.is_ascii_digit() => {
            Some(at + 10)
        }
        None if bytes.len() == at + 10 && bytes[at + 8..].iter().all(u8::is_ascii_digit) => {
            Some(at + 10)
        }
        _ => None,
    }
}

/// Whether the byte at `at` is in the fast path's `class`.
#[inline]
fn fast_is(bytes: &[u8], at: usize, class: u8) -> bool {
    bytes
        .get(at)
        .is_some_and(|&b| FAST_CLASS[b as usize] & class != 0)
}

/// The end of a `Number` from `at` whose `[0-9]+(\.[0-9]*)?` match ends at
/// `end`: that match, or the longer one of the thousands-groups branch (see
/// `lex_number`, the rule's callback, which this serves too).
#[inline]
fn number_end(bytes: &[u8], at: usize, end: usize) -> usize {
    let is_group = |i: usize| {
        bytes.get(i) == Some(&b',')
            && bytes
                .get(i + 1..i + 4)
                .is_some_and(|g| g.iter().all(u8::is_ascii_digit))
    };
    if end - at <= 3 && is_group(end) && bytes[at..end].iter().all(u8::is_ascii_digit) {
        let mut end = end + 4;
        while is_group(end) {
            end += 4;
        }
        if bytes.get(end) == Some(&b'.') {
            end = skip_fast(bytes, end + 1, DIGIT);
        }
        return end;
    }
    end
}

/// The keyword `word` spells, if any.
#[inline]
const fn keyword(word: &[u8]) -> Option<Token<'static>> {
    Some(match word {
        b"txn" => Token::Txn,
        b"balance" => Token::Balance,
        b"open" => Token::Open,
        b"close" => Token::Close,
        b"commodity" => Token::Commodity,
        b"pad" => Token::Pad,
        b"event" => Token::Event,
        b"query" => Token::Query,
        b"note" => Token::Note,
        b"document" => Token::Document,
        b"price" => Token::Price,
        b"custom" => Token::Custom,
        b"option" => Token::Option_,
        b"include" => Token::Include,
        b"plugin" => Token::Plugin,
        b"pushtag" => Token::Pushtag,
        b"poptag" => Token::Poptag,
        b"pushmeta" => Token::Pushmeta,
        b"popmeta" => Token::Popmeta,
        _ => return None,
    })
}

/// A token's text, `source[at..end]`, when `TEXT`; otherwise none (`""`),
/// for a caller that keeps only the token's kind and span
/// (`TokenIter::next_kind`), which then pays nothing for it.
#[inline]
fn text<const TEXT: bool>(source: &str, at: usize, end: usize) -> &str {
    if TEXT { &source[at..end] } else { "" }
}

/// The token logos makes at `at` (a char boundary before the end of
/// `source`) and its end, when it is one of the shapes the fast path takes;
/// `None` for any other.
#[allow(clippy::inline_always)]
#[inline(always)]
fn lex_fast<const TEXT: bool>(source: &str, at: usize) -> Option<(Token<'_>, usize)> {
    let bytes = source.as_bytes();
    let one = |token| Some((token, at + 1));
    match bytes[at] {
        // `Whitespace`, the only rule that starts with a blank.
        b' ' | b'\t' => {
            let end = if matches!(bytes.get(at + 1), Some(b' ' | b'\t')) {
                find_word(
                    bytes,
                    at + 2,
                    |w| !(zero_bytes(w ^ splat(b' ')) | zero_bytes(w ^ splat(b'\t'))) & HIGH,
                    |b| b != b' ' && b != b'\t',
                )
            } else {
                at + 1
            };
            Some((Token::Whitespace(text::<TEXT>(source, at, end)), end))
        }
        // `Newline`, the only rule that starts with `\n` or `\r`; a `\r`
        // with no `\n` after it is an error.
        b'\n' => one(Token::Newline),
        b'\r' if bytes.get(at + 1) == Some(&b'\n') => Some((Token::Newline, at + 2)),
        // `Date` or `Number`, the only rules that start with a digit. The
        // date's separators are no part of a number's regex match, so a
        // date, when there is one, is the longer match.
        b'0'..=b'9' => {
            if let Some(end) = iso_date_end(bytes, at) {
                return Some((Token::Date(text::<TEXT>(source, at, end)), end));
            }
            let digits_end = skip_fast(bytes, at + 1, DIGIT);
            if digits_end - at >= 4
                && matches!(bytes.get(digits_end), Some(b'-' | b'/'))
                && fast_is(bytes, digits_end + 1, DIGIT)
            {
                let month_end = skip_fast(bytes, digits_end + 2, DIGIT);
                if matches!(bytes.get(month_end), Some(b'-' | b'/'))
                    && fast_is(bytes, month_end + 1, DIGIT)
                {
                    let end = skip_fast(bytes, month_end + 2, DIGIT);
                    return Some((Token::Date(text::<TEXT>(source, at, end)), end));
                }
            }
            let mut end = digits_end;
            if bytes.get(end) == Some(&b'.') {
                end = skip_fast(bytes, end + 1, DIGIT);
            }
            let end = number_end(bytes, at, end);
            Some((Token::Number(text::<TEXT>(source, at, end)), end))
        }
        // A `String` of ASCII text with no escape: the first regex's match,
        // which nothing else starting with `"` outruns.
        b'"' => {
            let end = find_word(
                bytes,
                at + 1,
                |w| zero_bytes(w ^ splat(b'"')) | zero_bytes(w ^ splat(b'\\')) | (w & HIGH),
                |b| b == b'"' || b == b'\\' || b >= 0x80,
            );
            (bytes.get(end) == Some(&b'"'))
                .then(|| (Token::String(text::<TEXT>(source, at, end + 1)), end + 1))
        }
        b'A'..=b'Z' => {
            // An ASCII `Account`: its regex matches, and then always
            // longer than the `[A-Z][A-Z0-9]*` rule; `lex_account` goes on
            // over every further ASCII segment, so all are taken here. A
            // non-ASCII byte where the account could go on is left to
            // `lex_account` / `lex_word`.
            let root_end = skip_fast(bytes, at + 1, ASCII_ACCOUNT);
            if bytes.get(root_end) == Some(&b':') {
                if !matches!(bytes.get(root_end + 1), Some(b'A'..=b'Z' | b'0'..=b'9')) {
                    return None;
                }
                let mut end = skip_fast(bytes, root_end + 2, ASCII_ACCOUNT);
                loop {
                    match bytes.get(end) {
                        Some(b':') => match bytes.get(end + 1) {
                            Some(b'A'..=b'Z' | b'0'..=b'9') => {
                                end = skip_fast(bytes, end + 2, ASCII_ACCOUNT);
                            }
                            Some(&b) if b >= 0x80 => return None,
                            _ => break,
                        },
                        Some(&b) if b >= 0x80 => return None,
                        _ => break,
                    }
                }
                return Some((Token::Account(text::<TEXT>(source, at, end)), end));
            }
            // No account: the longest match is `[A-Z][A-Z0-9]*` (priority 3
            // over a one-letter `Flag`). With nothing after it that a word
            // may hold, `lex_upper`'s currency or literal; otherwise
            // `lex_word`'s.
            let end = skip_class(bytes, at + 1, CURRENCY_END);
            if class_at(bytes, end) & (ACCOUNT | CURRENCY) != 0 || bytes.get(end) == Some(&b':') {
                return None;
            }
            // Decided from the bytes: the text may be left out (`TEXT`).
            let token = match &bytes[at..end] {
                b"TRUE" => Token::True,
                b"FALSE" => Token::False,
                b"NULL" => Token::Null,
                _ => Token::Currency(text::<TEXT>(source, at, end)),
            };
            Some((token, end))
        }
        // A keyword, or a `MetaKey` (`[a-z][a-zA-Z0-9_-]+:`), the only rules
        // that start with a lowercase letter. A key is the longer match
        // wherever its `:` follows; a keyword is taken only when it is the
        // whole run, so no longer key or keyword can match.
        b'a'..=b'z' => {
            let end = skip_fast(bytes, at + 1, KEY);
            if bytes.get(end) == Some(&b':') {
                return (end - at >= 2)
                    .then(|| (Token::MetaKey(text::<TEXT>(source, at, end + 1)), end + 1));
            }
            keyword(&bytes[at..end]).map(|token| (token, end))
        }
        // A `Comment`, to its line's end (its regex and `lex_to_line_end`).
        b';' => {
            let end = find_either(bytes, at + 1, b'\n', b'\r').unwrap_or(bytes.len());
            Some((Token::Comment(text::<TEXT>(source, at, end)), end))
        }
        // A `Tag` or `Link` of at least one character; a `#` that starts
        // anything else is left to logos.
        b'#' | b'^' if fast_is(bytes, at + 1, TAG) => {
            let end = skip_fast(bytes, at + 2, TAG);
            let text = text::<TEXT>(source, at, end);
            Some((
                if bytes[at] == b'#' {
                    Token::Tag(text)
                } else {
                    Token::Link(text)
                },
                end,
            ))
        }
        b'{' => match bytes.get(at + 1) {
            Some(b'{') => Some((Token::LDoubleBrace, at + 2)),
            Some(b'#') => Some((Token::LBraceHash, at + 2)),
            _ => one(Token::LBrace),
        },
        b'}' if bytes.get(at + 1) == Some(&b'}') => Some((Token::RDoubleBrace, at + 2)),
        b'}' => one(Token::RBrace),
        b'@' if bytes.get(at + 1) == Some(&b'@') => Some((Token::AtAt, at + 2)),
        b'@' => one(Token::At),
        b'(' => one(Token::LParen),
        b')' => one(Token::RParen),
        b':' => one(Token::Colon),
        b',' => one(Token::Comma),
        b'~' => one(Token::Tilde),
        b'|' => one(Token::Pipe),
        b'+' => one(Token::Plus),
        b'-' => one(Token::Minus),
        b'*' => one(Token::Star),
        b'!' => one(Token::Pending),
        b'?' | b'&' => one(Token::Flag(text::<TEXT>(source, at, at + 1))),
        _ => None,
    }
}

/// The lexer `TokenIter` runs: [`lex_fast`] for the shapes it takes, and
/// logos for every other token. The same tokens, spans and errors as
/// logos's `Token::lexer` over the same source, and the subset of its API
/// that `TokenIter` uses.
///
/// `lex_fast` is a fast path ([`FastPath::Lexer`]): switched off, every
/// token comes from logos. Verify mode compares a whole file's tokens both
/// ways, out of the per-token path ([`crate::verify_lexer`]).
#[derive(Clone)]
pub(crate) struct RawLexer<'src> {
    source: &'src str,
    start: usize,
    end: usize,
    /// Where `TokenIter::next_kind` last found no `lex_fast` shape: the
    /// token there goes straight to logos, not through `lex_fast` again.
    ///
    /// With `lex_fast` switched off (`fast` false) it is kept at the start
    /// of the next token, wherever that moves, so every token goes to logos
    /// through the test [`Self::next`] already makes, and the switch costs
    /// the lexer's per-token path nothing.
    logos_at: usize,
    /// Whether `lex_fast` runs ([`FastPath::Lexer`]).
    fast: bool,
}

impl<'src> RawLexer<'src> {
    /// A lexer at the start of `source`, `lex_fast` on as the process's
    /// setting has it ([`FastPath::Lexer`]).
    pub(crate) fn new(source: &'src str) -> Self {
        Self::with_fast(source, fast_paths::on(FastPath::Lexer))
    }

    /// A lexer at the start of `source`, `lex_fast` on or off.
    pub(crate) const fn with_fast(source: &'src str, fast: bool) -> Self {
        Self {
            source,
            start: 0,
            end: 0,
            // Off: the first token starts at 0 (see the field).
            logos_at: if fast { usize::MAX } else { 0 },
            fast,
        }
    }

    /// The span of the last token.
    #[inline]
    pub(crate) const fn span(&self) -> Range<usize> {
        self.start..self.end
    }

    /// The source after the last token.
    #[inline]
    pub(crate) fn remainder(&self) -> &'src str {
        &self.source[self.end..]
    }

    /// The first byte after the last token.
    #[inline]
    pub(crate) fn next_byte(&self) -> Option<u8> {
        self.source.as_bytes().get(self.end).copied()
    }

    /// Extend the last token by `n` bytes, to a char boundary.
    pub(crate) fn bump(&mut self, n: usize) {
        self.end += n;
        assert!(self.source.is_char_boundary(self.end), "Invalid Lexer bump");
        if !self.fast {
            self.logos_at = self.end;
        }
    }

    /// The next token, as logos's lexer makes it.
    #[allow(clippy::inline_always, clippy::should_implement_trait)]
    #[inline(always)]
    pub(crate) fn next(&mut self) -> Option<Result<Token<'src>, ()>> {
        self.start = self.end;
        if self.start >= self.source.len() {
            return None;
        }
        #[cfg(test)]
        let fast = !test_counters::LOGOS_ONLY.with(std::cell::Cell::get);
        #[cfg(not(test))]
        let fast = true;
        // `logos_at` also carries the switch: see the field.
        if fast
            && self.start != self.logos_at
            && let Some((token, end)) = lex_fast::<true>(self.source, self.start)
        {
            self.end = end;
            return Some(Ok(token));
        }
        self.next_logos()
    }

    /// The next token, from logos.
    #[inline(never)]
    fn next_logos(&mut self) -> Option<Result<Token<'src>, ()>> {
        let mut lexer = Token::lexer(self.source);
        lexer.bump(self.start);
        let result = lexer.next();
        let span = lexer.span();
        self.start = span.start;
        self.end = span.end;
        if !self.fast {
            self.logos_at = self.end;
        }
        result
    }
}

/// Every token [`RawLexer`] makes of `source`, with its span: what
/// `Token::lexer(source).spanned()` makes. For the drift test
/// (`tests/lexer_scanner_drift.rs`), which compares the two.
#[doc(hidden)]
#[must_use]
pub fn raw_tokens(source: &str) -> Vec<(Result<Token<'_>, ()>, Range<usize>)> {
    let mut lexer = RawLexer::new(source);
    let mut out = Vec::new();
    while let Some(result) = lexer.next() {
        out.push((result, lexer.span()));
    }
    out
}

impl Token<'_> {
    /// Returns true if this is a transaction flag (* or !).
    /// Single-character currencies (e.g., T, P, C) can also be used as flags.
    pub const fn is_txn_flag(&self) -> bool {
        match self {
            Self::Star | Self::Pending | Self::Flag(_) | Self::Hash => true,
            // Single-char currencies can be used as transaction flags
            Self::Currency(s) => s.len() == 1,
            _ => false,
        }
    }

    /// Returns true if this is a keyword that starts a directive.
    pub const fn is_directive_keyword(&self) -> bool {
        matches!(
            self,
            Self::Txn
                | Self::Balance
                | Self::Open
                | Self::Close
                | Self::Commodity
                | Self::Pad
                | Self::Event
                | Self::Query
                | Self::Note
                | Self::Document
                | Self::Price
                | Self::Custom
                | Self::Option_
                | Self::Include
                | Self::Plugin
                | Self::Pushtag
                | Self::Poptag
                | Self::Pushmeta
                | Self::Popmeta
        )
    }
}

impl fmt::Display for Token<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Date(s) => write!(f, "{s}"),
            Self::Number(s) => write!(f, "{s}"),
            Self::String(s) => write!(f, "{s}"),
            Self::Account(s) => write!(f, "{s}"),
            Self::Currency(s) => write!(f, "{s}"),
            Self::Tag(s) => write!(f, "{s}"),
            Self::Link(s) => write!(f, "{s}"),
            Self::Txn => write!(f, "txn"),
            Self::Balance => write!(f, "balance"),
            Self::Open => write!(f, "open"),
            Self::Close => write!(f, "close"),
            Self::Commodity => write!(f, "commodity"),
            Self::Pad => write!(f, "pad"),
            Self::Event => write!(f, "event"),
            Self::Query => write!(f, "query"),
            Self::Note => write!(f, "note"),
            Self::Document => write!(f, "document"),
            Self::Price => write!(f, "price"),
            Self::Custom => write!(f, "custom"),
            Self::Option_ => write!(f, "option"),
            Self::Include => write!(f, "include"),
            Self::Plugin => write!(f, "plugin"),
            Self::Pushtag => write!(f, "pushtag"),
            Self::Poptag => write!(f, "poptag"),
            Self::Pushmeta => write!(f, "pushmeta"),
            Self::Popmeta => write!(f, "popmeta"),
            Self::True => write!(f, "TRUE"),
            Self::False => write!(f, "FALSE"),
            Self::Null => write!(f, "NULL"),
            Self::LDoubleBrace => write!(f, "{{{{"),
            Self::RDoubleBrace => write!(f, "}}}}"),
            Self::LBraceHash => write!(f, "{{#"),
            Self::LBrace => write!(f, "{{"),
            Self::RBrace => write!(f, "}}"),
            Self::LParen => write!(f, "("),
            Self::RParen => write!(f, ")"),
            Self::AtAt => write!(f, "@@"),
            Self::At => write!(f, "@"),
            Self::Colon => write!(f, ":"),
            Self::Comma => write!(f, ","),
            Self::Tilde => write!(f, "~"),
            Self::Pipe => write!(f, "|"),
            Self::Plus => write!(f, "+"),
            Self::Minus => write!(f, "-"),
            Self::Star => write!(f, "*"),
            Self::Slash => write!(f, "/"),
            Self::Pending => write!(f, "!"),
            Self::Flag(s) => write!(f, "{s}"),
            Self::Whitespace(s) | Self::CrBlank(s) => write!(f, "{s}"),
            Self::Newline => write!(f, "\\n"),
            Self::Comment(s) => write!(f, "{s}"),
            Self::Hash => write!(f, "#"),
            Self::PercentComment(s) => write!(f, "{s}"),
            Self::Shebang(s) => write!(f, "{s}"),
            Self::EmacsDirective(s) => write!(f, "{s}"),
            Self::MetaKey(s) => write!(f, "{s}"),
            Self::Indent(n) => write!(f, "<indent:{n}>"),
            Self::DeepIndent(n) => write!(f, "<deep-indent:{n}>"),
            Self::Error(s) => {
                // Strip any embedded U+FEFF bytes (a mid-file BOM
                // captured into a lexer error span) so diagnostics
                // rendering this token stay human-readable. LSP problem
                // panels, CLI stderr, and GitHub-rendered bug reports
                // all silently drop or strip literal BOM bytes — the
                // `<BOM>` placeholder makes the failure mode visible.
                //
                // Streamed (rather than `s.replace(...)`) so this
                // Display impl is zero-allocation. LSP problem panels
                // re-render diagnostics on every keystroke during
                // interactive editing; a `String` allocation per
                // render showed up in flame graphs for files with
                // many BOM-containing Token::Error tokens. The fast
                // path (no BOM in `s`) is one `f.write_str(s)` call.
                if s.contains(crate::bom::BOM_CHAR) {
                    let mut chunks = s.split(crate::bom::BOM_CHAR);
                    // Interleave chunks with "<BOM>" between them.
                    // `split` yields N+1 chunks for N matches, so the
                    // first chunk is emitted as-is and each subsequent
                    // chunk gets a `<BOM>` prefix. Final output is
                    // chunk0 + "<BOM>" + chunk1 + "<BOM>" + chunkN —
                    // matching the (allocating) `s.replace(...)`
                    // behavior exactly.
                    if let Some(first) = chunks.next() {
                        f.write_str(first)?;
                    }
                    for chunk in chunks {
                        f.write_str("<BOM>")?;
                        f.write_str(chunk)?;
                    }
                    Ok(())
                } else {
                    f.write_str(s)
                }
            }
        }
    }
}

/// Apply mid-file BOM layout-transparency rules to lexer-state from
/// inside the `Err` arm of `tokenize`.
///
/// A mid-file BOM (U+FEFF) is layout-transparent: it produces an
/// error diagnostic via the parser's classifier, but must NOT clobber
/// `at_line_start` or move `last_newline_end` past the BOM, otherwise
/// the next token on the same logical line (e.g. an indented posting
/// from a concatenated Windows file) loses its indent classification
/// and the parser mistypes it. Leading-BOM is handled at the
/// `crate::parse` boundary and never reaches this code path; only
/// mid-file BOMs that survived the strip do.
///
/// We use `trim_start_matches` (rather than `starts_with` + a single
/// `BOM_LEN` advance) so a multi-BOM run — e.g., a hypothetical
/// coalesced `\u{FEFF}\u{FEFF}` Err span from a triple-concatenated
/// Windows file — is ENTIRELY layout-transparent. Advancing
/// `last_newline_end` past only the first BOM but then clobbering
/// `at_line_start` because of the second BOM would cascade into
/// misclassifying the next real token. The contract is: every BOM
/// byte is layout-transparent; `at_line_start` is preserved iff the
/// entire error span is BOM bytes; `last_newline_end` advances past
/// the full run of leading BOMs.
///
/// Extracted as a private helper so the multi-BOM defensive code path
/// can be unit-tested independently of logos's emission strategy.
/// Today logos emits one Err per unrecognized char, so the coalesced
/// path is unreachable from real input; the unit tests at the bottom
/// of this file feed the helper synthetic `invalid_text` values that
/// exercise the coalesced case directly.
fn apply_err_layout_transparency(
    invalid_text: &str,
    span_start: usize,
    at_line_start: &mut bool,
    last_newline_end: &mut usize,
) {
    // Round-17 fix: the contract documented above says "every BOM
    // byte is layout-transparent" — i.e., a span like
    // `\u{FEFF}@@\u{FEFF}` should classify its non-BOM bytes for the
    // at_line_start decision, not its BOM bytes. The previous impl
    // only inspected the LEADING run of BOMs and clobbered
    // `at_line_start` for any non-empty tail. That sub-case worked
    // because a coalesced span starting with BOM + non-BOM tail
    // really does break the indent contract. But a coalesced span
    // like `@@\u{FEFF}` (non-BOM head followed by BOM tail) would
    // also clobber — the BOM in the tail is layout-transparent per
    // contract, but the head is real content so the clobber is
    // already correct. The genuinely-wrong case (currently
    // unreachable but reachable under a future logos upgrade that
    // coalesces error sequences) is when the ENTIRE span is BOMs,
    // possibly interleaved with whitespace: those should be fully
    // layout-transparent. We now extract the LEADING run of BOM
    // bytes for `last_newline_end` advancement, and consult the
    // FULL invalid_text minus all BOM bytes for the at_line_start
    // decision.
    let after_leading_bom = invalid_text.trim_start_matches(crate::bom::BOM_CHAR);
    let leading_bom_bytes = invalid_text.len() - after_leading_bom.len();
    if leading_bom_bytes > 0 && *at_line_start && span_start == *last_newline_end {
        *last_newline_end = span_start + leading_bom_bytes;
    }

    // Any non-BOM byte ANYWHERE in the span is "real content" for
    // indent purposes. An all-BOM span (possibly interleaving BOMs
    // at any position) leaves `at_line_start` untouched. The
    // previous `is_empty()` check on JUST the after-leading-BOM
    // tail had a latent gap for a coalesced `@<BOM>` span: the
    // leading run is empty, so the `else` arm clobbered — which
    // happens to be correct for that case, but the path was
    // accidental rather than principled. Walking the whole span
    // makes the rule explicit.
    let has_non_bom_byte = invalid_text.chars().any(|c| c != crate::bom::BOM_CHAR);
    if has_non_bom_byte {
        *at_line_start = false;
    }
}

/// Whether `name` is a valid beancount account name, as an account token in
/// a ledger is judged.
///
/// This is the CANONICAL rule for an account a ledger can hold, shared by
/// every surface that admits one from ledger text or as ledger text: the
/// validator's Open and account-reference checks, which report `E1005`; the
/// FFI directive builder; a budget's quoted account; the CLI's `--account`.
/// Configuration values that beancount validates with its STRICTER
/// `account.is_valid` family (a plugin's base account, the `account_*` and
/// `name_*` options) use [`is_valid_account_name_strict`] instead.
///
/// Two parts, both needed, as in beancount (#2906):
///
/// 1. `name` lexes to exactly one [`Token::Account`] spanning the whole
///    input. Implemented by running the actual lexer, so this predicate
///    CANNOT drift from what the parser accepts, and a valid name always
///    round-trips through the language. (Before this existed, the validator
///    and loader each hand-implemented the rule with different accepted
///    character sets, and accounts that could never be parsed back could
///    enter through synthesized-directive surfaces.)
/// 2. The name check beancount's grammar applies to every account token it
///    lexed (`valid_account_regexp` in `beancount/parser/grammar.py`, a
///    `regex.match`, so anchored at the start only): the root is one of the
///    configured roots, and the FIRST sub-component starts with `\p{Lu}` or
///    `\p{Nd}` (`ACC_COMP_NAME_RE`). Because the match is a prefix match,
///    later sub-components take anything the lexer takes: `Assets:A:éclair`
///    is valid there and here. The root list is ledger configuration, so it
///    is checked by the caller (the validator, against `name_*`); here the
///    root must start with `\p{Lu}`, which is what beancount requires of a
///    root name (`is_valid_root`, `ACC_COMP_TYPE_RE`).
///
/// So `Assets:٣` (`\p{Nd}`) is valid, while `Assets:éclair` (lowercase),
/// `Assets:😀`, `Assets:²` (`\p{No}`) and a combining-mark start lex as an
/// account but are invalid names, as in bean-check.
///
/// Deliberately broader than beancount in one place, kept from #816 (PR
/// #817): a component may also start with a caseless letter (`\p{Lo}`: CJK,
/// Arabic, Hebrew, ...) or a titlecase letter (`\p{Lt}`), so `資産:現金` and
/// `Assets:日本` are valid here and `Invalid account name` in beancount. Its
/// `\p{Lu}` start is an artifact of scripts with case; rejecting every
/// caseless script would break the non-Latin ledgers #816 was fixed for
/// (beancount/beancount#161, #398, #733). [`is_valid_account_name_strict`]
/// keeps the same extension. Pinned by `is_valid_account_name_matches_beancount`
/// below.
#[must_use]
pub fn is_valid_account_name(name: &str) -> bool {
    if !lexes_as_one_account(name) {
        return false;
    }
    // A lexed account has a root and at least one sub-component, each
    // non-empty, so both starts exist.
    let mut components = name.split(':');
    let starts_validly = |component: Option<&str>, is_root: bool| {
        component
            .and_then(|c| c.chars().next())
            .is_some_and(|c| is_valid_component_start(c, is_root))
    };
    starts_validly(components.next(), true) && starts_validly(components.next(), false)
}

/// Whether `name` is a valid account name by beancount's STRICT check.
///
/// That check is `account.is_valid`: a full match of `ACCOUNT_RE`, so EVERY
/// component starts with `\p{Lu}` (or, after the root, `\p{Nd}`) and holds only
/// letters, decimal digits and `-` (`[\p{L}\p{Nd}\-]`).
///
/// beancount applies it where a value is configuration rather than ledger
/// text: the `currency_accounts` plugin's base account (`account.is_valid`,
/// falling back to `Equity:CurrencyAccounts`), the `account_*` options
/// (`is_valid_leaf`, every component a full `ACC_COMP_NAME_RE` match) and
/// the `name_*` options (`is_valid_root`, a full `ACC_COMP_TYPE_RE` match).
/// Those callers check `Assets:<leaf>` and `<root>:X` through this function.
/// So `Equity:CA:é`, `Conv:😀` and `A😀` are rejected here although
/// [`is_valid_account_name`] accepts the first two as ledger accounts.
///
/// Keeps the `\p{Lo}`/`\p{Lt}` start of [`is_valid_account_name`] (#816), on
/// every component, so a CJK root or leaf configured by option stays usable
/// (`option "name_liabilities" "負債"`), as it was before #2906.
///
/// Implies [`is_valid_account_name`], which it runs first, so a name that
/// passes still round-trips through the lexer.
#[must_use]
pub fn is_valid_account_name_strict(name: &str) -> bool {
    is_valid_account_name(name)
        && name.split(':').enumerate().all(|(i, component)| {
            let mut chars = component.chars();
            chars
                .next()
                .is_some_and(|c| is_valid_component_start(c, i == 0))
                && chars.all(|c| account_char_class(c).is_some())
        })
}

/// A run of BOMs that starts `text`, with nothing else: its length. Every BOM
/// run the lexer and the error recovery look at is trimmed here, so the test
/// counters see each byte it costs.
pub(crate) fn leading_bom_run(text: &str) -> usize {
    let run = text.len() - text.trim_start_matches(crate::bom::BOM_CHAR).len();
    #[cfg(test)]
    test_counters::ERROR_SCANNED_BYTES.with(|c| c.set(c.get() + run));
    run
}

/// When `text` starts with a run of BOMs that beancount reads as the start of
/// an account, the run's length and the account's end (both in bytes from
/// the start of `text`). `None` otherwise.
///
/// beancount's account type is `([A-Z]|{UTF-8-ONLY})` followed by its
/// continuation class, so a BOM, being non-ASCII, may be an account's first
/// character: `\u{feff}Assets:A`, `\u{feff}assets:A`, `\u{feff}1:A` and
/// `\u{feff}:A` are each ONE account there, whose name is rejected only
/// when the file loads. The lexer's own account rule decides it here, on the
/// word with a stand-in non-ASCII character in the BOMs' place (the run's
/// other BOMs are continuation characters, which the stand-in covers too).
///
/// Linear: it reads only the characters an account may hold (ASCII letters
/// and digits, `-`, `:` and any non-ASCII character), so it stops at the
/// first one that ends the account, whatever else the blank-free run holds.
/// Each byte it reads is one the token it decides (the BOMs and the account
/// beancount reads them into) then consumes, so a run of BOM-led accounts
/// (`<BOM>1:A~<BOM>1:A~...`) is read once over, not once per account.
pub(crate) fn bom_led_account(text: &str) -> Option<(usize, usize)> {
    const STAND_IN: char = '\u{dc}'; // Ü
    let run = leading_bom_run(text);
    if run == 0 {
        return None;
    }
    let after = &text[run..];
    let in_account = |c: char| c.is_ascii_alphanumeric() || c == '-' || c == ':' || !c.is_ascii();
    let word = &after[..after.find(|c: char| !in_account(c)).unwrap_or(after.len())];
    #[cfg(test)]
    test_counters::ERROR_SCANNED_BYTES.with(|c| c.set(c.get() + word.len()));
    let stand_in = format!("{STAND_IN}{word}");
    match Token::lexer(&stand_in).next() {
        Some(Ok(Token::Account(account))) => Some((run, run + account.len() - STAND_IN.len_utf8())),
        _ => None,
    }
}

/// Whether an account begins right where the BOMs that start `text` end, as
/// a token of its own (`\u{feff}Assets:A`, but not `\u{feff}assets:A`, which
/// is an account only with its BOM). See [`bom_led_account`].
pub(crate) fn account_follows_bom_run(text: &str) -> bool {
    bom_led_account(text).is_some_and(|(run, end)| {
        let rest = &text[run..end];
        let mut lexer = Token::lexer(rest);
        matches!(lexer.next(), Some(Ok(Token::Account(_)))) && lexer.span().end == rest.len()
    })
}

/// Whether `name` lexes to exactly one [`Token::Account`] spanning it.
fn lexes_as_one_account(name: &str) -> bool {
    let mut lexer = Token::lexer(name);
    let Some(Ok(Token::Account(_))) = lexer.next() else {
        return false;
    };
    lexer.span() == (0..name.len()) && lexer.next().is_none()
}

/// Whether `c` validly starts an account component (the root when
/// `is_root`): `\p{Lu}`, a decimal digit after the root, or the `\p{Lo}` /
/// `\p{Lt}` extension (#816). See [`is_valid_account_name`].
fn is_valid_component_start(c: char, is_root: bool) -> bool {
    match account_char_class(c) {
        Some(AccountChar::Uppercase | AccountChar::CaselessOrTitlecase) => true,
        Some(AccountChar::Digit) => !is_root,
        Some(AccountChar::OtherLetterOrHyphen) | None => false,
    }
}

/// The characters beancount allows in an account component
/// (`[\p{L}\p{Nd}\-]`), by the class that decides where they may stand:
/// see [`is_valid_account_name`] and [`is_valid_account_name_strict`].
#[derive(Logos, Debug, Clone, Copy, PartialEq, Eq)]
enum AccountChar {
    /// `\p{Lu}`, a valid start in beancount for the root and a sub-component.
    #[regex(r"\p{Lu}")]
    Uppercase,
    /// `\p{Nd}`, a valid sub-component start in beancount (not a root start).
    #[regex(r"\p{Nd}")]
    Digit,
    /// `\p{Lo}` or `\p{Lt}`: a start only by rledger's deliberate extension
    /// (#816).
    #[regex(r"[\p{Lo}\p{Lt}]")]
    CaselessOrTitlecase,
    /// The rest of `[\p{L}\p{Nd}\-]`: `\p{Ll}`, `\p{Lm}` and `-`, never a
    /// start.
    #[regex(r"[\p{Ll}\p{Lm}\-]")]
    OtherLetterOrHyphen,
}

/// The [`AccountChar`] class of `c`, if it has one. Classified by logos, so
/// the Unicode categories are the same tables the lexer uses.
fn account_char_class(c: char) -> Option<AccountChar> {
    let mut buf = [0u8; 4];
    let text = c.encode_utf8(&mut buf);
    let mut lexer = AccountChar::lexer(text);
    match lexer.next() {
        Some(Ok(class)) if lexer.span().end == text.len() => Some(class),
        _ => None,
    }
}

/// The byte length of the date `text` starts with, or `None` if it does not
/// start with one.
///
/// Implemented by running the lexer, as [`is_valid_account_name`] is, so it is
/// the parser's own rule (beancount's `DATE`, `[0-9]{4,}[-/][0-9]+[-/][0-9]+`):
/// `2024-1-5`, `2024/01/05` and `02024-01-01` are dates, `24-01-15` is not.
/// Says nothing about whether the fields form a real calendar date; see
/// [`crate::parse_date`] for that.
#[must_use]
pub fn leading_date_len(text: &str) -> Option<usize> {
    let mut lexer = Token::lexer(text);
    let Some(Ok(Token::Date(date))) = lexer.next() else {
        return None;
    };
    Some(date.len())
}

/// Whether `name` is a valid commodity (currency) name.
///
/// Implemented by running the lexer, so it is the same rule the parser
/// applies: a configured currency the parser would reject is caught where it
/// is configured rather than when the emitted ledger fails to re-parse.
///
/// This is the canonical currency-name check; route new callers here.
/// The one surface that cannot is `rustledger-core`'s `Amount::from_str`
/// (core is below the parser), which keeps a documented copy
/// (`is_valid_commodity` in `rustledger-core/src/amount.rs`) pinned to
/// this function by the `amount_from_str_currency_matches_lexer` test.
#[must_use]
pub fn is_valid_currency(name: &str) -> bool {
    let mut lexer = Token::lexer(name);
    let Some(Ok(Token::Currency(_))) = lexer.next() else {
        return false;
    };
    lexer.span() == (0..name.len()) && lexer.next().is_none()
}

/// Tokenize source code into a vector of (Token, Span) pairs for the
/// AST-style parser.
///
/// Filters out [`Token::Whitespace`] (mid-line horizontal whitespace)
/// but otherwise emits everything the lexer produces, with
/// post-processing for line-start `#` comments, org-mode `*` headings
/// and indentation.
/// Callers that need a fully-lossless token stream (the CST builder)
/// use [`tokenize_lossless`] instead.
pub fn tokenize(source: &str) -> Vec<(Token<'_>, Span)> {
    tokenize_inner(source, /* keep_whitespace = */ false)
}

/// Tokenize source code losslessly: every byte of `source` appears in
/// exactly one emitted `(Token, Span)` entry. This is the input to
/// the CST builder.
///
/// Differs from [`tokenize`] in that [`Token::Whitespace`] tokens are
/// preserved (the AST-style parser drops them; the CST keeps them so
/// the round-trip stays byte-identical).
pub fn tokenize_lossless(source: &str) -> Vec<(Token<'_>, Span)> {
    tokenize_inner(source, /* keep_whitespace = */ true)
}

/// Upper bound on the up-front token-vector reservation (see `tokenize_inner` /
/// `lossless_kind_tokens`). ~4M entries (~100 MB for a `(kind, span)` tuple) is
/// far above any real ledger's token count, but stops a pathological input from
/// turning `source.len() / 4` into a multi-GB reservation.
pub(crate) const TOKEN_CAPACITY_CAP: usize = 4 << 20;

/// Pull-based tokenizer: the former `tokenize_inner` loop body as an
/// iterator, so the CST path can consume tokens one at a time.
///
/// Materializing the whole-file `Vec<(Token, Span)>` peaked at 2.6 GB
/// of heap on a 173 MB ledger (profiling, issue #2742), and the CST
/// immediately projected it into a second whole-file
/// `Vec<(SyntaxKind, Range)>` (1.6 GB more). [`tokenize`] /
/// [`tokenize_lossless`] keep their `Vec` API by collecting from this
/// iterator; the structured parser streams it instead.
///
/// `Clone` so `stray_cr_trivia_end` can read the token after a run of stray
/// `\r` bytes exactly as this iterator would emit it (#2966).
#[derive(Clone)]
pub(crate) struct TokenIter<'src> {
    lexer: RawLexer<'src>,
    source: &'src str,
    /// End of the text the current `lexer` sees: the whole source, or, in
    /// line-at-a-time mode, the end of the current line (#2784).
    lex_end: usize,
    /// How far line-at-a-time mode lasts: the furthest end of any failed
    /// string scan that was cut at its line (#2784). Before it, every `"`
    /// is escaped in the cut scan's alignment, so no later scan can close
    /// earlier; lexing one line at a time keeps each of them on its line.
    chunk_until: usize,
    keep_whitespace: bool,
    at_line_start: bool,
    last_newline_end: usize,
    /// End of the last `[ \t\r]` run that `stray_cr_trivia_end` scanned and
    /// found not to reach a line ending (#2804 review). A token that starts
    /// before it lies inside that run, so its own scan would stop at the same
    /// byte and fail too; skipping it keeps a long run linear instead of
    /// rescanning the rest of the run for each of its `\r` bytes.
    stray_cr_failed_until: usize,
    /// End of the last run of non-blank characters that `error_later_in_run`
    /// lexed after a lone capital and found free of errors. A lone capital
    /// before it is in that run, so its own lookahead would find no error
    /// either; skipping it keeps a long run of glued one-letter tokens
    /// (`V,V,V,...`) linear.
    capital_run_clean_until: usize,
    /// End of the last run of non-blank characters that a transaction's flag
    /// leads (`capital_rule_applies` false for it, #2982). A lone capital
    /// before it is in that run, where the glued-capital rule never applies;
    /// skipping it keeps a long flag-led run (`P"x"T"x"T...`) linear instead of
    /// rescanning the run back to its start for each of its capitals.
    flag_led_run_until: usize,
    /// End of the last lone capital emitted as a token (a one-letter
    /// `Currency` or `Flag`), if any. A comment marker that starts there is
    /// glued to it (`T;c`): the inside of beancount's invalid token, not a
    /// comment, so the comment step leaves its `\r` alone. Read from the
    /// token, not the bytes: a tag, a link or a longer currency can end in a
    /// capital too (`#O;`, `^O;`, `X9B;`), and a comment after one runs
    /// through a mid-line `\r` like any other (#3612).
    lone_capital_end: Option<usize>,
    pending: Option<(Token<'src>, Span)>,
    /// Whether [`Self::next_kind`] runs: `keep_whitespace` (the CST path
    /// only) with `lex_fast` on ([`FastPath::Lexer`]). One field, so the
    /// switch costs `next_kind` no test it did not already make.
    kind_fast: bool,
}

impl<'src> TokenIter<'src> {
    /// Tokenize `source`, preserving or dropping mid-line
    /// [`Token::Whitespace`] per `keep_whitespace` (the AST path drops
    /// it, the CST path keeps it). Layout post-processing (line-start
    /// `#` comments, `*` headings and `Indent`/`DeepIndent` synthesis)
    /// is identical on both paths. `lex_fast` is on as the process's
    /// setting has it ([`FastPath::Lexer`]).
    pub(crate) fn new(source: &'src str, keep_whitespace: bool) -> Self {
        Self::with_fast(source, keep_whitespace, fast_paths::on(FastPath::Lexer))
    }

    /// [`Self::new`] with `lex_fast` on or off.
    pub(crate) const fn with_fast(source: &'src str, keep_whitespace: bool, fast: bool) -> Self {
        Self {
            lexer: RawLexer::with_fast(source, fast),
            kind_fast: keep_whitespace && fast,
            source,
            lex_end: source.len(),
            chunk_until: 0,
            keep_whitespace,
            at_line_start: true,
            last_newline_end: 0,
            stray_cr_failed_until: 0,
            capital_run_clean_until: 0,
            flag_led_run_until: 0,
            lone_capital_end: None,
            pending: None,
        }
    }

    /// Tokenize `source` from `from`, a char boundary in the middle of a
    /// line: no line-start rule (`#` comment, `*` heading, indentation)
    /// applies to the first token, as none would to a token there.
    pub(crate) fn new_mid_line(source: &'src str, keep_whitespace: bool, from: usize) -> Self {
        let mut tokens = Self::new(source, keep_whitespace);
        tokens.lexer.bump(from);
        tokens.at_line_start = false;
        tokens
    }

    /// Tokenize `source` from `from`, the start of a line (0, or just past a
    /// `\n`), as [`Self::new`] would go on from there when nothing it lexed
    /// before `from` reaches past it ([`Self::lexes_whole_from`]): the
    /// parallel parse (`cst::convert::parallel`) starts a region there.
    pub(crate) fn new_at_line_start(source: &'src str, keep_whitespace: bool, from: usize) -> Self {
        let mut tokens = Self::new(source, keep_whitespace);
        tokens.lexer.bump(from);
        tokens.last_newline_end = from;
        tokens
    }

    /// Whether this lexer's state carries nothing across `at`, a line start
    /// it has lexed past: no line-at-a-time span (a stray quote's failed
    /// string scan, #2784) runs over it, so a lexer started there with
    /// [`Self::new_at_line_start`] emits what this one emits after it.
    pub(crate) const fn lexes_whole_from(&self, at: usize) -> bool {
        self.chunk_until <= at
    }

    /// Replace the lexer with one over `source[..lex_end]`, positioned at
    /// `from`. In tests, count the bytes the new lexer can see, so the
    /// linear-cost guard can tell a restart over the rest of the file from
    /// a restart over one line (#2784).
    fn restart_lexer(&mut self, from: usize) {
        #[cfg(test)]
        test_counters::RESTART_VISIBLE_BYTES.with(|c| c.set(c.get() + (self.lex_end - from)));
        let mut lexer = RawLexer::with_fast(&self.source[..self.lex_end], self.lexer.fast);
        lexer.bump(from);
        self.lexer = lexer;
    }

    /// A lexer over the visible source standing at `at`: its span ends there,
    /// so a caller that sizes a token by the lexer's span ends it at `at`.
    fn lexer_at(&self, at: usize) -> RawLexer<'src> {
        let mut lexer = RawLexer::with_fast(&self.source[..self.lex_end], self.lexer.fast);
        lexer.bump(at);
        lexer
    }

    /// Emit `token`, which no rewrite of [`Iterator::next`] applies to, as
    /// lexed: after an `Indent` / `DeepIndent` for the indentation before it
    /// when it is the first token of an indented line.
    // Always: the per-token call is what the fast path saves. A plain
    // `#[inline]` left it out of line, measured at a third of the gain.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn emit_token(&mut self, token: Token<'src>, span: Range<usize>) -> (Token<'src>, Span) {
        let source = self.source;
        // Check for indentation at line start
        if self.at_line_start && span.start > self.last_newline_end {
            // Count leading whitespace between last newline and this token
            // Tabs count as indentation (treat 1 tab as 4 spaces for counting purposes)
            let leading = &source[self.last_newline_end..span.start];
            let mut space_count = 0;
            let mut char_count = 0;
            for c in leading.chars() {
                match c {
                    ' ' => {
                        space_count += 1;
                        char_count += 1;
                    }
                    '\t' => {
                        space_count += 4; // Treat tab as 4 spaces
                        char_count += 1;
                    }
                    _ => break,
                }
            }
            // Python beancount accepts 1+ space for metadata indentation, but
            // not a run of blanks holding a stray `\r` (a `Token::CrBlank`).
            if space_count >= 1 && !leading[char_count..].starts_with('\r') {
                let indent_start = self.last_newline_end;
                let indent_end = self.last_newline_end + char_count;
                // Use DeepIndent for 3+ spaces (posting metadata level).
                // Python beancount allows flexible indentation where posting
                // metadata just needs to be more indented than the posting.
                // Common patterns: 2-space posting / 4-space meta, or
                // 1-space posting / 3-space meta (as in beancount_reds_plugins).
                let indent_token = if space_count >= 3 {
                    Token::DeepIndent(space_count)
                } else {
                    Token::Indent(space_count)
                };
                self.pending = Some((token, span.into()));
                self.at_line_start = false;
                return (
                    indent_token,
                    Span {
                        start: indent_start,
                        end: indent_end,
                    },
                );
            }
        }
        self.at_line_start = false;
        (token, span.into())
    }

    /// Emit a line break, the start of the next line.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn emit_newline(&mut self, span: Range<usize>) -> (Token<'src>, Span) {
        self.at_line_start = true;
        self.last_newline_end = span.end;
        (Token::Newline, span.into())
    }

    /// Whether a token that starts at `start` is at column 0, where the
    /// line-start rules apply.
    #[inline]
    const fn at_column_0(&self, start: usize) -> bool {
        self.at_line_start && start == self.last_newline_end
    }

    /// Whether the blanks the lexer just made at `span` are not followed by
    /// more blanks or a `\r`, so the stray-`\r` step
    /// (`stray_cr_trivia_end`) would scan an empty run, find no `\r`, and
    /// only record the run as failed; it is recorded here instead. Nothing
    /// after that step touches a `Whitespace` but the AST path's dropping.
    #[inline]
    fn plain_blanks(&mut self, span: &Range<usize>) -> bool {
        if matches!(
            self.source.as_bytes().get(span.end),
            Some(b' ' | b'\t' | b'\r')
        ) {
            return false;
        }
        if span.start >= self.stray_cr_failed_until {
            self.stray_cr_failed_until = span.end;
        }
        true
    }

    /// The one-character token `next` splits off a `#!`, `#+` or `%`
    /// comment token that starts where the lexer stands, when it would split
    /// it: a `#` (HASH) for a `#!` or `#+` that is not at column 0, and a `%`
    /// (FLAG) unless it starts a column-0 line beancount ignores. The same
    /// conditions as the rewrites in `next`, decided from the bytes so the
    /// comment is never lexed to its line end only to be thrown away (#2989).
    fn split_comment_start(&self) -> Option<Token<'src>> {
        let start = self.lex_end - self.lexer.remainder().len();
        // Every other first byte is no split: decided before the column test
        // and the slice, as nearly every token starts with one.
        if !matches!(self.lexer.remainder().as_bytes().first(), Some(b'#' | b'%')) {
            return None;
        }
        let at_column_0 = self.at_line_start && start == self.last_newline_end;
        match &self.source.as_bytes()[start..self.lex_end] {
            [b'#', b'!' | b'+', ..] if !at_column_0 => Some(Token::Hash),
            [b'%', ..] if !(at_column_0 && beancount_ignores_line(&self.source[start..])) => {
                Some(Token::Flag(&self.source[start..=start]))
            }
            _ => None,
        }
    }

    /// The first lexer error in the run of non-blank characters that goes on
    /// at `from`, right after a lone capital: its start, and a lexer that has
    /// just produced it. `None`, and the run remembered as clean, when every
    /// token that starts in the run lexes, or the first error is a `\r`
    /// (which keeps its own extent; see the `Err` arm). A BOM is an error
    /// like any other here: it keeps its own extent only at the start of a
    /// line, and a run that goes on after a lone capital is never there.
    ///
    /// Lexes on a clone of the lexer, dropped unless it is returned. Linear:
    /// a run with an error becomes one error token, so it is not lexed again,
    /// and a clean run is skipped by every later lone capital in it.
    fn error_later_in_run(&mut self, from: usize) -> Option<(usize, RawLexer<'src>)> {
        let rest = &self.source.as_bytes()[from..self.lex_end];
        let run_end = from
            + rest
                .iter()
                .position(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
                .unwrap_or(rest.len());
        #[cfg(test)]
        test_counters::CAPITAL_RUN_SCANNED_BYTES.with(|c| c.set(c.get() + (run_end - from)));
        let bytes = self.source.as_bytes();
        let mut peek = self.lexer.clone();
        loop {
            // No blank inside the run, so the next token starts right where
            // the last one ended.
            let pos = peek.span().end;
            if pos >= run_end {
                break;
            }
            // Tokens that can reach past the run are decided from the run's
            // own bytes, never lexed to their end: lexing a comment to its
            // line's end, or a string to its closing quote, for every capital
            // on a line of `A;x A;x ...` cost the rest of the line each time
            // (quadratic). A comment (`;`, `%`, `#!`, `#+`) runs to the line
            // break, so it reaches past the run exactly when the run ends at
            // a blank; a string does when no unescaped `"` closes it inside
            // the run (#2977: see the hand-back below).
            match bytes[pos] {
                b';' | b'%' => {
                    if matches!(bytes.get(run_end), Some(b' ' | b'\t')) {
                        return Some((run_end, self.lexer_at(run_end)));
                    }
                    // A comment to the run's end: nothing after it in the run.
                    break;
                }
                // A `#!` or `#+` here is mid-line, so it is a `#` and the
                // token after it (the rewrite in `next`), and an error later
                // in its line is in the run: lex on right after the `#`.
                b'#' if matches!(bytes.get(pos + 1), Some(b'!' | b'+')) => {
                    peek = RawLexer::with_fast(&self.source[..self.lex_end], self.lexer.fast);
                    peek.bump(pos + 1);
                    continue;
                }
                b'"' => {
                    let mut i = pos + 1;
                    let mut closed = false;
                    while i < run_end {
                        match bytes[i] {
                            b'\\' => i += 2,
                            b'"' => {
                                closed = true;
                                break;
                            }
                            _ => i += 1,
                        }
                    }
                    #[cfg(test)]
                    test_counters::CAPITAL_PEEK_LEXED_BYTES.with(|c| c.set(c.get() + (i - pos)));
                    if !closed {
                        return Some((run_end, self.lexer_at(run_end)));
                    }
                }
                _ => {}
            }
            let Some(result) = peek.next() else { break };
            #[cfg(test)]
            test_counters::CAPITAL_PEEK_LEXED_BYTES
                .with(|c| c.set(c.get() + (peek.span().end - pos)));
            let at = peek.span().start;
            if result.is_err() {
                if self.source[at..].starts_with('\r') {
                    break;
                }
                return Some((at, peek));
            }
            // A token that starts in the run and reaches past its end: a
            // string with a blank or a line break inside it (`A@"x` then
            // `foo"` on the next line), or a comment (`A;x y`), both caught
            // above before they are lexed. beancount's invalid token is
            // `[^ \t\n\r]+`, so its run ends at the blank and the quote or
            // `;` is part of it, opening nothing; the next line lexes on its
            // own (#2977). That run is one invalid token here too: the error
            // ends at the run's end, and lexing resumes there. The lexer
            // handed back stands at the run's end (its span ends there), so
            // the `Err` arm sizes the error to the run and does not take it
            // for a stray quote's (`error_start` is past the quote).
            if peek.span().end > run_end {
                return Some((run_end, self.lexer_at(run_end)));
            }
            // The run's last token a lone capital glued to a stray `\r` that
            // the capital rule in `next` makes an invalid token (#2966):
            // that is an error in the run too, so the run from the first
            // capital on is ONE invalid token, as beancount's `P@T` and
            // `B,B` are, not a token run and then the last capital's own
            // error. The `\r` after it is mid-line, so it is a blank.
            if peek.span().end == run_end
                && result.as_ref().is_ok_and(is_lone_capital_token)
                && self.stray_cr_follows(run_end)
                && self.capital_rule_applies(at)
            {
                return Some((at, peek));
            }
        }
        self.capital_run_clean_until = run_end;
        None
    }
}

impl TokenIter<'_> {
    /// Where a run of stray `\r` bytes ends, if the token the lexer just
    /// produced starts one (#2774), and whether the run is a [`Token::CrBlank`]
    /// rather than a `Whitespace`. Such a run is always trivia.
    ///
    /// Beancount's lexer skips `\r` as whitespace (`[ \t\r]+`). Ours has no
    /// rule for a lone `\r`: the `Newline` token (`\r?\n`) claims only the
    /// one right before the `\n`, so every other `\r` came out as an error
    /// token. This turns the whole `[ \t\r]` run, starting at a `Whitespace`
    /// token or a lone-`\r` error, into one `Whitespace` token when it
    /// contains a stray `\r` (stopping before the `\r` of a `\r\n`, which
    /// stays in the `Newline`). The bytes stay in the token stream, as
    /// trivia, so the CST still reproduces the source.
    ///
    /// Such a run is trivia wherever it stands after the first token of its
    /// line, as in beancount: a separator between two tokens
    /// (`Assets:A  10\r USD`, `@@\r 9 EUR`, `open\rAssets:Cash`), the
    /// blank before a comment, or what is left before the line ending
    /// (`\r\r\n`) or the end of the file. It used to be an error between
    /// two tokens (#2804), on the grounds that the formatter folded a bare
    /// `\r` into a line break; the formatter reads the source as written
    /// now, and the error cost more than a count: the parser dropped what
    /// came after the `\r` from the posting (its units, its price), a
    /// meaning change.
    ///
    /// A run that STARTS its line is different in beancount: its indent rule
    /// does not take a run holding a `\r`, so the line reads as if it were
    /// not indented (`\r  Assets:A  1 USD` in a transaction is `unexpected
    /// ACCOUNT` there, `\r2024-01-01 open Assets:A` a directive). Here an
    /// indent is a leading `Whitespace` token, so such a run, with more of its
    /// line after it, is a [`Token::CrBlank`] instead: trivia no rule takes
    /// as an indent, so the line reads as beancount reads it. (It used to be
    /// an error of its own, a deliberate difference that was P3 in
    /// `docs/reference/compatibility.md`, and the
    /// directive after it was dropped.) A run that ends its line is a blank
    /// line, as `"  \r\n"` is in both, and stays a `Whitespace`.
    ///
    /// Returns `None`, after one byte comparison, for an ordinary
    /// `Whitespace` token. Linear: a run with a stray `\r` is consumed by the
    /// token, and a run that is not is remembered in `stray_cr_failed_until`,
    /// so later tokens inside it (its `\r` bytes and spaces, each a suffix
    /// of the run that would stop at the same byte) return `None` without
    /// scanning. Each byte is scanned at most once.
    ///
    /// The offsets are absolute, like the spans. A restart never re-lexes
    /// before a failed run's end: line-at-a-time mode restarts at the old
    /// `lex_end`, and the `Err` arm at the end of the line of a `"` token,
    /// which the lexer only reached by passing the run.
    fn stray_cr_trivia_end(
        &mut self,
        result: &Result<Token<'_>, ()>,
        span: &Range<usize>,
    ) -> Option<(usize, bool)> {
        let bytes = self.source.as_bytes();
        let has_cr = match result {
            Ok(Token::Whitespace(_)) => false,
            Err(()) if &bytes[span.clone()] == b"\r" => true,
            _ => return None,
        };
        if span.start < self.stray_cr_failed_until {
            return None;
        }
        let run = self.stray_run(span.end);
        if has_cr || run.has_cr {
            let starts_line = self.at_line_start && span.start == self.last_newline_end;
            Some((run.end, starts_line && !run.at_line_end))
        } else {
            self.stray_cr_failed_until = run.end;
            None
        }
    }

    /// The `[ \t\r]` run that goes on at `from`: where it ends (before the
    /// `\r` of a `\r\n`, which stays in the `Newline`), whether it holds a
    /// stray `\r`, and whether it ends its line.
    fn stray_run(&self, from: usize) -> StrayRun {
        let bytes = self.source.as_bytes();
        let mut has_cr = false;
        let mut end = from;
        while end < self.lex_end {
            match bytes[end] {
                b' ' | b'\t' => end += 1,
                b'\r' if bytes.get(end + 1) != Some(&b'\n') => {
                    has_cr = true;
                    end += 1;
                }
                _ => break,
            }
            #[cfg(test)]
            test_counters::STRAY_CR_SCANNED_BYTES.with(|c| c.set(c.get() + 1));
        }
        // The run ends at a `\n`, at the `\r` of a `\r\n`, or at the end of
        // the source. Line-at-a-time mode ends each chunk after a `\n`, so
        // the scan stops at that `\n` before it reaches a chunk end.
        let at_line_end = if end == self.lex_end {
            end == self.source.len()
        } else {
            matches!(bytes[end], b'\n' | b'\r')
        };
        StrayRun {
            end,
            has_cr,
            at_line_end,
        }
    }

    /// Whether a `\r` that is not part of a `\r\n` starts at `at`.
    fn stray_cr_follows(&self, at: usize) -> bool {
        let after = &self.source.as_bytes()[at..self.lex_end];
        after.first() == Some(&b'\r') && after.get(1) != Some(&b'\n')
    }

    /// Whether a lone capital glued to a stray `\r`, starting at `at`, is
    /// made an invalid token (#2966): everywhere but a transaction's flag
    /// position, a capital after a column-0 date and blanks
    /// (`2024-01-02 P\r`). There the parser's glued one-letter rule
    /// (`txn_header::first_header_defect_in`, `GluedLetterFlag`) already
    /// reports it, as the flag of a transaction it keeps, so the postings
    /// and metadata under it stay quiet; an invalid token there would drop
    /// the header and report every indented line under it.
    ///
    /// A capital glued straight to a date that starts its line, indented or
    /// not (`2024-01-02P\r`, `  2024-1-2Z\r`), is left alone too: the parser
    /// reads it as that line's transaction flag, as on main
    /// (`parser::identify_directive`), and an invalid token there would
    /// drop the transaction the same way. After an indented date and blanks
    /// (`  2024-01-02 P\r`) the parser takes the invalid token as the flag
    /// itself, so the rule applies there.
    ///
    /// The last capital of a blank-free run that a lone capital in a flag
    /// position starts (`2024-01-02 P@T\r`, `  2024-01-02 P@Z\r`) is left
    /// alone too: the header's glued one-letter rule reports that run, as
    /// on main, where beancount has one invalid token.
    ///
    /// Reads back only over the blanks before `at`, the date-like run
    /// before them and the indentation before that, each bounded by the
    /// token before it; and, for a capital that is in no flag position, over
    /// its own blank-free run, which a later capital glued to a stray `\r`
    /// cannot share (the `\r` ends the run).
    fn capital_rule_applies(&self, at: usize) -> bool {
        if let Some(position) = self.flag_position(at) {
            return !(position.column_0 || position.glued);
        }
        let bytes = self.source.as_bytes();
        let run_start = bytes[..at]
            .iter()
            .rposition(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
            .map_or(0, |i| i + 1);
        #[cfg(test)]
        test_counters::CAPITAL_RULE_SCANNED_BYTES.with(|c| c.set(c.get() + (at - run_start)));
        // A run glued to a date (`2024-01-02P@T`) is led by what follows it.
        let lead = match leading_date_len(&self.source[run_start..at]) {
            Some(n) => run_start + n,
            None => run_start,
        };
        let lone_capital_leads = lead < at
            && bytes[lead].is_ascii_uppercase()
            && !matches!(
                bytes.get(lead + 1),
                Some(b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'\'' | b'.' | b'_' | b'-')
            );
        !(lone_capital_leads && self.flag_position(lead).is_some())
    }

    /// Whether a token at `at` stands where a transaction's flag does: after
    /// a date that starts its line (after any indentation), glued to it or
    /// after blanks. `None` when it does not.
    fn flag_position(&self, at: usize) -> Option<FlagPosition> {
        let bytes = self.source.as_bytes();
        let blanks_start = bytes[..at]
            .iter()
            .rposition(|b| !matches!(b, b' ' | b'\t'))
            .map_or(0, |i| i + 1);
        let date_start = bytes[..blanks_start]
            .iter()
            .rposition(|b| !matches!(b, b'0'..=b'9' | b'-' | b'/'))
            .map_or(0, |i| i + 1);
        if date_start == blanks_start
            || leading_date_len(&self.source[date_start..]) != Some(blanks_start - date_start)
        {
            return None;
        }
        let indent_start = bytes[..date_start]
            .iter()
            .rposition(|b| !matches!(b, b' ' | b'\t'))
            .map_or(0, |i| i + 1);
        if !(indent_start == 0 || bytes[indent_start - 1] == b'\n') {
            return None;
        }
        Some(FlagPosition {
            column_0: date_start == 0 || bytes[date_start - 1] == b'\n',
            glued: blanks_start == at,
        })
    }
}

/// Where a flag position is, as `TokenIter::flag_position` reads it.
struct FlagPosition {
    /// The date is at column 0.
    column_0: bool,
    /// The token is glued to the date, with no blank between.
    glued: bool,
}

/// A `[ \t\r]` run, as `TokenIter::stray_run` reads it.
struct StrayRun {
    end: usize,
    has_cr: bool,
    at_line_end: bool,
}

#[cfg(test)]
pub(crate) mod test_counters {
    thread_local! {
        /// Set to make `TokenIter::next` skip its fast paths, so a test can
        /// compare them with the full rewrite chain (`rewrite_free`).
        pub(crate) static SLOW_PATH_ONLY: std::cell::Cell<bool> =
            const { std::cell::Cell::new(false) };
        /// Set to make `RawLexer` hand every token to logos, so a test can
        /// compare its first-byte fast path (`lex_fast`) with logos.
        pub(crate) static LOGOS_ONLY: std::cell::Cell<bool> =
            const { std::cell::Cell::new(false) };
        /// Total bytes visible to the lexers `TokenIter::restart_lexer`
        /// created on this thread.
        pub(crate) static RESTART_VISIBLE_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Bytes `TokenIter::stray_cr_trivia_end` stepped over on this thread.
        pub(crate) static STRAY_CR_SCANNED_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Bytes `TokenIter::error_later_in_run` scanned for the end of a run
        /// after a lone capital, on this thread.
        pub(crate) static CAPITAL_RUN_SCANNED_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Bytes `TokenIter::error_later_in_run`'s lookahead lexed or
        /// stepped over inside a run (the tokens it lexed, wherever they
        /// end, and the string bytes it read for a closing quote), on this
        /// thread.
        pub(crate) static CAPITAL_PEEK_LEXED_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Bytes `TokenIter::capital_rule_applies` scanned back for the start
        /// of a run, and the glued-capital rule scanned forward for its end, on
        /// this thread (#2982).
        pub(crate) static CAPITAL_RULE_SCANNED_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Bytes logos scanned into the error spans the `Err` arm received,
        /// and bytes the BOM-run and account lookaheads looked at, on this
        /// thread.
        pub(crate) static ERROR_SCANNED_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Bytes of `#!`, `#+` and `%` comment tokens logos lexed to their
        /// line end only for `TokenIter::next` to split off their first
        /// character, on this thread (#2989).
        pub(crate) static SPLIT_COMMENT_LEXED_BYTES: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
        /// Source bytes and errors `name_mid_line_hash_comments` stepped over
        /// for its markers, on this thread (#2989).
        pub(crate) static MID_LINE_MARKER_STEPS: std::cell::Cell<usize> =
            const { std::cell::Cell::new(0) };
    }
}

impl<'src> TokenIter<'src> {
    /// The next token's kind and span, without its text, when it is one
    /// that [`lex_fast`] makes and [`Iterator::next`] would emit as lexed;
    /// `None`, with nothing consumed, for any other (the caller then calls
    /// [`Iterator::next`], which lexes it as always). The token is the one
    /// `next` would return, its text replaced by `""`: `KindTokenIter`
    /// keeps only the kind and span, and building neither the text nor the
    /// `Result` around it is most of what this saves.
    ///
    /// The same state updates as `next`'s steps for those tokens: a line
    /// break's (`emit_newline`), the stray-`\r` step's record of plain
    /// blanks (`plain_blanks`), and `emit_token`'s, for a token that gets
    /// no `Indent` (one that does is left to `next`). Only the CST path's
    /// tokens are taken: on the AST path blanks are dropped, not emitted.
    // Always: as `next`, a call per token is what this saves.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    pub(crate) fn next_kind(&mut self) -> Option<(Token<'src>, Range<usize>)> {
        #[cfg(test)]
        if test_counters::SLOW_PATH_ONLY.with(std::cell::Cell::get)
            || test_counters::LOGOS_ONLY.with(std::cell::Cell::get)
        {
            return None;
        }
        let source = self.lexer.source;
        let at = self.lexer.end;
        if self.pending.is_some() || !self.kind_fast || at >= source.len() {
            return None;
        }
        let Some((token, end)) = lex_fast::<false>(source, at) else {
            self.lexer.logos_at = at;
            return None;
        };
        match token {
            Token::Newline => {
                self.at_line_start = true;
                self.last_newline_end = end;
            }
            Token::Whitespace(_) => {
                // `plain_blanks`: the run is maximal, so only a `\r` can
                // follow it that the stray-`\r` step would take.
                if source.as_bytes().get(end) == Some(&b'\r')
                    || (self.at_line_start && at > self.last_newline_end)
                {
                    return None;
                }
                if at >= self.stray_cr_failed_until {
                    self.stray_cr_failed_until = end;
                }
                self.at_line_start = false;
            }
            // The kinds a rewrite step looks at (`rewrite_free`): a lone
            // capital (a one-letter currency here, as `lex_fast` makes no
            // `Flag` of a letter), a comment, a `?` or `&` flag; and a `*`,
            // `!` or `:` at column 0.
            Token::Currency(_) if end - at == 1 => return None,
            Token::Comment(_) | Token::Flag(_) => return None,
            Token::Star | Token::Pending | Token::Colon if self.at_column_0(at) => return None,
            _ => {
                if self.at_line_start && at > self.last_newline_end {
                    return None;
                }
                self.at_line_start = false;
            }
        }
        self.lexer.start = at;
        self.lexer.end = end;
        Some((token, at..end))
    }
}

impl<'src> Iterator for TokenIter<'src> {
    type Item = (Token<'src>, Span);

    /// The common case inline, so a consumer's loop runs it without a call
    /// of its own: nothing pending, a first byte that no comment split
    /// (`split_comment_start`) looks at, and a token no rewrite applies to
    /// (`rewrite_free`). Any other token goes through the same steps as
    /// before, out of line (`finish_lexed`, `next_slow`).
    // Always: a plain `#[inline]` left it out of line, a call per token.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        #[cfg(test)]
        let fast = !test_counters::SLOW_PATH_ONLY.with(std::cell::Cell::get);
        #[cfg(not(test))]
        let fast = true;
        if fast
            && self.pending.is_none()
            && let Some(first) = self.lexer.next_byte()
            && first != b'#'
            && first != b'%'
        {
            // Not `None`: the lexer has input left, so it makes a token or
            // an error.
            let result = self.lexer.next()?;
            let span = self.lexer.span();
            match result {
                Ok(token) if rewrite_free(&token) => return Some(self.emit_token(token, span)),
                // Three more kinds the steps leave as lexed, decided as they
                // decide them: a line break (only its own arm asks for it);
                // a `*`, `!` or `:` that is not at column 0 (only the
                // column-0 arms ask for those); and, on the CST path, blanks
                // the stray-`\r` step has nothing to do for.
                Ok(Token::Newline) => return Some(self.emit_newline(span)),
                Ok(token @ (Token::Star | Token::Pending | Token::Colon))
                    if !self.at_column_0(span.start) =>
                {
                    return Some(self.emit_token(token, span));
                }
                Ok(Token::Whitespace(blanks))
                    if self.keep_whitespace && self.plain_blanks(&span) =>
                {
                    return Some(self.emit_token(Token::Whitespace(blanks), span));
                }
                result => {
                    if let Some(item) = self.finish_lexed(result, span) {
                        return Some(item);
                    }
                }
            }
        }
        self.next_slow()
    }
}

impl<'src> TokenIter<'src> {
    /// [`Iterator::next`] after its inline fast path: the pending token,
    /// the comment splits, the end of a line-at-a-time chunk, and every
    /// token the lexer makes from there on, until one is emitted.
    #[inline(never)]
    fn next_slow(&mut self) -> Option<(Token<'src>, Span)> {
        if let Some(pending) = self.pending.take() {
            return Some(pending);
        }
        let source = self.source;
        loop {
            // A `#!`, `#+` or `%` that the rewrites below would split into
            // its first character: emit that character here, before logos
            // lexes the comment token to its line end only for it to be
            // thrown away. On a line repeating `1#!` or `x %`, each split
            // relexed the rest of the line, which was quadratic (#2989). The
            // token then goes through every step below, as the split one did,
            // so an indented one still gets its `Indent`.
            let (result, span) = if let Some(token) = self.split_comment_start() {
                let start = self.lex_end - self.lexer.remainder().len();
                self.lexer.bump(1);
                (Ok(token), start..start + 1)
            } else {
                let Some(result) = self.lexer.next() else {
                    // Line-at-a-time mode (see the `Err` arm): move on to the
                    // next line while still before `chunk_until`, then back to
                    // the whole rest of the source; stop at its real end.
                    if self.lex_end < source.len() {
                        let from = self.lex_end;
                        self.lex_end = if from < self.chunk_until {
                            line_chunk_end(source, from)
                        } else {
                            source.len()
                        };
                        self.restart_lexer(from);
                        continue;
                    }
                    return None;
                };
                let span = self.lexer.span();
                #[cfg(test)]
                let fast = !test_counters::SLOW_PATH_ONLY.with(std::cell::Cell::get);
                #[cfg(not(test))]
                let fast = true;
                // Fast path: a token every step below leaves as lexed goes
                // straight to the `Ok(token)` arm's emission (`emit_token`).
                // Exact, not a heuristic: each skipped step tests for one of
                // the kinds `rewrite_free` excludes before it does anything.
                // Nearly every token of a clean ledger takes it.
                match result {
                    Ok(token) if fast && rewrite_free(&token) => {
                        return Some(self.emit_token(token, span));
                    }
                    _ => {}
                }
                (result, span)
            };
            if let Some(item) = self.finish_lexed(result, span) {
                return Some(item);
            }
        }
    }

    /// Every rewrite step of [`Iterator::next`], for a token the lexer has
    /// just made (or a comment split has): the token to emit, or `None`
    /// when the step drops it (the AST path's blanks), so the caller lexes
    /// on.
    #[inline(never)]
    fn finish_lexed(
        &mut self,
        mut result: Result<Token<'src>, ()>,
        mut span: Range<usize>,
    ) -> Option<(Token<'src>, Span)> {
        let source = self.source;
        #[cfg(test)]
        let fast = !test_counters::SLOW_PATH_ONLY.with(std::cell::Cell::get);
        #[cfg(not(test))]
        let fast = true;
        if let Ok(Token::Whitespace(blanks)) = result
            && fast
            && self.plain_blanks(&span)
        {
            if !self.keep_whitespace {
                return None;
            }
            return Some(self.emit_token(Token::Whitespace(blanks), span));
        }
        if let Some((end, no_indent)) = self.stray_cr_trivia_end(&result, &span) {
            self.lexer.bump(end - span.end);
            span.end = end;
            let text = &source[span.clone()];
            result = Ok(if no_indent {
                Token::CrBlank(text)
            } else {
                Token::Whitespace(text)
            });
        }
        // Where the lexer's own error starts, when `result` is one. Past
        // `span.start` only for a lone capital merged into the error
        // after it (below).
        let mut error_start = span.start;
        // beancount lexes a lone capital letter (its `CAPITAL`) only
        // before a space, tab or `\n` (`[A-Z]/[ \t\n]`). Glued to anything
        // else, no rule takes it, so it starts an invalid token there that
        // runs to the next space: `R\x04` is `Invalid token: 'R\x04'` and
        // `Assets:a` is `Invalid token: 'Assets:a'`. Here a lone capital is
        // a `Currency` (or a `Flag`) wherever it stands, and what follows
        // lexes on its own (`Assets:a` is `A`, the key `ssets:` and an
        // error `a`). So the run from the capital to the next blank is one
        // error, as there. When the rest of the run holds an error, this
        // lookahead finds it and hands back a lexer standing at the run's
        // end; otherwise
        // the rule after it makes the capital the error, which the `Err`
        // arm runs to the blank.
        if is_lone_capital(&result)
            && span.end >= self.capital_run_clean_until
            && let Some((at, lexer)) = self.error_later_in_run(span.end)
        {
            error_start = at;
            span.end = lexer.span().end;
            self.lexer = lexer;
            result = Err(());
        }
        // A lone capital glued to a non-blank whose run otherwise lexes
        // (`U~SD`, `U?SD`, `V,`, `T#!`): the run is beancount's invalid
        // token all the same (#2982). It was a token here, and the
        // parser's glued one-letter rules reported it, one error, which
        // matched on a clean line. After an earlier invalid token on the
        // line, the line's construct checks are quieted (beancount's
        // recovery discards the rest of it), that error with them, so
        // `  Assets:A  $ U~SD` lost the `'U~SD'` beancount reports; and a
        // first glued capital reported through grammar errors (sometimes
        // two) stood before the line's first invalid token, so a later
        // one was miscounted. Lexed as beancount lexes it, the run is the
        // line's invalid token wherever it stands; the `Err` arm runs it
        // to the next blank. A capital before a blank, a `\r` (the
        // stray-`\r` rule below decides it) or the end of the source is
        // left to the rules that already handle it, and so is a
        // transaction's flag (`flag_position`) and a run a flag leads
        // (`capital_rule_applies`): `txn_header`'s glued-flag rule reports
        // it and keeps the transaction (`2024-01-02 P;c`), and an indented
        // date's flag keeps beancount's two errors there (#2966's
        // `identify_directive` arm reads only a one-letter error as one).
        //
        // Cheap tests first, and a flag-led run is decided once: every
        // capital in it stays a token, so the lexer goes on inside the run
        // and `capital_rule_applies` (which scans back to the run's start)
        // would run for each of them, quadratic on `P"x"T"x"T...`.
        if is_lone_capital(&result)
            && span.start >= self.flag_led_run_until
            && source
                .as_bytes()
                .get(span.end)
                .is_some_and(|b| !matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
            && self.flag_position(span.start).is_none()
        {
            if self.capital_rule_applies(span.start) {
                result = Err(());
            } else {
                let rest = &source.as_bytes()[span.end..];
                let run_len = rest
                    .iter()
                    .position(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
                    .unwrap_or(rest.len());
                #[cfg(test)]
                test_counters::CAPITAL_RULE_SCANNED_BYTES.with(|c| c.set(c.get() + run_len));
                self.flag_led_run_until = span.end + run_len;
            }
        }
        // A `\r` that is not part of a line ending is none of the three
        // either, so a lone capital glued to one is beancount's invalid
        // token, which ends at the `\r` (#2966): `B\r$` is
        // `Invalid token: 'B'`, then `\r` as a blank, then `'$'`, and
        // `1N\rAssets:A` is `'N'`. That `\r` is mid-line, so it is
        // trivia (`stray_cr_trivia_end`). A CRLF's `\r` is left to the
        // parser's glued one-letter rules, as before, and so is a
        // transaction's flag (`capital_rule_applies`).
        if is_lone_capital(&result)
            && self.stray_cr_follows(span.end)
            && self.capital_rule_applies(span.start)
        {
            result = Err(());
        }
        // A `%` that is not at column 0 is a FLAG in beancount (`[!&#?%]`),
        // never a comment: `  % Assets:A  1 USD` is a flagged posting and
        // `2024-01-01 % "x"` a transaction there (#2802). Only a column-0 `%`
        // line is skipped, as a whole-line comment. Lexing it as a comment to
        // the end of the line dropped the posting, or the rest of the line, in
        // silence. Rewritten here, before the arms below, so an indented one
        // still gets its `Indent` like any other token; the lexer resumes
        // right after it, and a stray `%` elsewhere is reported by the line's
        // own rule.
        //
        // A column-0 `%` with nothing after it on its line is a FLAG too:
        // beancount's rule is `^{FLAGS}/.`, which needs one more character
        // before the line ending, so a bare `%` line is its `unexpected
        // FLAG` error there (#2779). A `\r` counts as that character, so a
        // bare `%` on a CRLF line is still skipped.
        if matches!(result, Ok(Token::PercentComment(_)))
            && !(self.at_line_start
                && span.start == self.last_newline_end
                && beancount_ignores_line(&source[span.start..]))
        {
            // `split_comment_start` takes every such `%` before logos
            // lexes it, so this is a fallback; counted so the linear-cost
            // test sees it if that ever stops being so.
            #[cfg(test)]
            test_counters::SPLIT_COMMENT_LEXED_BYTES.with(|c| c.set(c.get() + span.len()));
            self.restart_lexer(span.start + 1);
            span.end = span.start + 1;
            result = Ok(Token::Flag(&source[span.clone()]));
        }
        // A `#!` or `#+` that is not at column 0 is a `#` (HASH) in
        // beancount, then a `!` (FLAG) or a `+` (PLUS), and the rest of
        // its line lexes as usual (#2928): only a column-0 `#` line is
        // skipped (`^[\*\:\#]/.`). Lexing it as one `Shebang` or
        // `EmacsDirective` token to the end of the line hid every invalid
        // token after it (`2024-01-02 * "x" #!cd` is two errors there, the
        // grammar's and `Invalid token: 'cd'`, and was one here), and an
        // indented `  #!x` line was skipped as a comment where beancount
        // reports it. Rewritten here, as `%` is above, so an indented one
        // gets its `Indent`; the lexer resumes right after the `#`.
        if matches!(result, Ok(Token::Shebang(_) | Token::EmacsDirective(_)))
            && !(self.at_line_start && span.start == self.last_newline_end)
        {
            // A fallback, as for `%` above: `split_comment_start` takes
            // these first.
            #[cfg(test)]
            test_counters::SPLIT_COMMENT_LEXED_BYTES.with(|c| c.set(c.get() + span.len()));
            self.restart_lexer(span.start + 1);
            span.end = span.start + 1;
            result = Ok(Token::Hash);
        }

        // A comment runs to the end of its line, a `\r` with more of the
        // line after it included, as in beancount (`;.*`: flex's `.` takes
        // a `\r`), and as the column-0 `#` arm below already reads it. The
        // regexes stop at any `\r`, which left the rest of the line as
        // tokens of its own: the parser read the line as one comment, but
        // the formatter, writing only the comment token, deleted the rest
        // of it or moved it to a line of its own, where it was an error.
        // A CRLF's `\r`, and a stray run before the line ending, stay out
        // (`line_end_before_newline`). A `;` glued to a lone capital
        // (`T;c`) is not a comment there but part of an invalid token,
        // which a `\r` ends like any blank, so that run is left alone: a
        // capital this iterator emitted as a token (`lone_capital_end`),
        // never a byte that only looks like one (a tag's `#O;`, #3612).
        if let Ok(
            Token::Comment(_)
            | Token::PercentComment(_)
            | Token::Shebang(_)
            | Token::EmacsDirective(_),
        ) = result
            && source.as_bytes().get(span.end) == Some(&b'\r')
            && self.lone_capital_end != Some(span.start)
        {
            let line_end = line_end_before_newline(source, span.start);
            if line_end > span.end {
                self.lexer.bump(line_end - span.end);
                span.end = line_end;
                let text = &source[span.clone()];
                result = Ok(match result {
                    Ok(Token::Comment(_)) => Token::Comment(text),
                    Ok(Token::PercentComment(_)) => Token::PercentComment(text),
                    Ok(Token::Shebang(_)) => Token::Shebang(text),
                    _ => Token::EmacsDirective(text),
                });
            }
        }

        if is_lone_capital(&result) {
            self.lone_capital_end = Some(span.end);
        }

        if !self.keep_whitespace && matches!(result, Ok(Token::Whitespace(_) | Token::CrBlank(_))) {
            // AST-path drops mid-line whitespace; the CST path keeps
            // it. Layout-relevant whitespace (start-of-line indentation,
            // BOM error spans) is handled by the dedicated arms below
            // regardless of which path we are on.
            return None;
        }

        match result {
            Ok(Token::Newline) => Some(self.emit_newline(span)),
            // A column-0 `#`, `!`, `&`, `?` or `:` with more of its line
            // after it: beancount ignores the whole line (`^[\*\:\#]/.`
            // and `^{FLAGS}/.`, with `FLAGS [!&#?%]`, enter its IGNORE
            // state), so it is one comment token here. The `!`, `&`, `?`
            // and `:` lines were errors before (#2779). A bare marker,
            // with its line ending (or the end of the source) right after
            // it, is not ignored there, as the rule needs one more
            // character: it stays its own token and the parser reports the
            // line, as beancount reports `unexpected HASH`, `FLAG` or
            // `COLON`. `%` is handled above and `*` below. A `#` followed
            // by a tag character never gets here: logos lexes it as a
            // `Tag`, as beancount's tag rule wins over `^#/.` there too.
            Ok(Token::Hash | Token::Pending | Token::Colon | Token::Flag("&" | "?"))
                if self.at_line_start
                    && span.start == self.last_newline_end
                    && beancount_ignores_line(&source[span.start..]) =>
            {
                let comment_start = span.start;
                let line_end = line_end_before_newline(source, span.end);
                let comment_text = &source[comment_start..line_end];
                // Skip the rest of the line without lexing it, as
                // beancount's lexer does (`^#` enters an IGNORE state
                // that eats `.*`). Lexing it token by token let a `"`
                // in the comment open a multi-line string that ran
                // past the line ending and swallowed the directives
                // after it, with no error (#2775). The lexer resumes
                // exactly at `line_end`, so the next call emits the
                // `Newline` (or the stray-`\r` trivia before it, or ends
                // the stream) normally. `line_end` sits on a `\r`, a
                // `\n` or the end of the source, so it is always a char
                // boundary in range.
                self.lexer.bump(line_end - span.end);
                self.at_line_start = false;
                Some((
                    Token::Comment(comment_text),
                    Span {
                        start: comment_start,
                        end: line_end,
                    },
                ))
            }
            Ok(Token::Star) if self.at_line_start && span.start == self.last_newline_end => {
                // An org-mode heading. Beancount ignores the whole line
                // (`^\*/.` enters the same IGNORE state as `^#`), so,
                // like the `#` arm, the rest of the line is not lexed.
                // Lexing it token by token let a `"` in the heading open
                // an unterminated string that ran to the end of the file
                // and swallowed every directive after it, with no error
                // (#2778). The rest of the line comes out as one
                // `Error` token after the `Star`, so the line keeps its
                // shape: a `STAR`-led `ERROR_NODE`, silenced by the
                // section-marker checks in both conversion paths, and
                // copied verbatim by the formatter. Which `STAR` lines
                // are SILENCED is decided separately, and more
                // narrowly, by `convert::is_section_marker` (#2783):
                // keep this arm at least as broad as that rule, so a
                // silenced line is always one whose rest was skipped.
                let line_end = line_end_before_newline(source, span.end);
                self.at_line_start = false;
                if line_end > span.end {
                    self.lexer.bump(line_end - span.end);
                    self.pending = Some((
                        Token::Error(&source[span.end..line_end]),
                        Span {
                            start: span.end,
                            end: line_end,
                        },
                    ));
                }
                Some((Token::Star, span.into()))
            }
            Ok(token) => Some(self.emit_token(token, span)),
            Err(()) => {
                // Lexer error - produce an Error token with the invalid source text.
                let mut span = span;
                // beancount's invalid token (its `INVALID` state): from the
                // first character no rule takes, everything up to the next
                // space, tab, `\r` or `\n` (`[^ \t\n\r]+`) is ONE token and
                // one `Invalid token` error. logos ends its error where its
                // own scan stopped, often after one character, so
                // `Ass'ets:A` came out as several error tokens and the
                // tokens between them, each reported. The run takes in
                // everything glued to the bad character, a `"` or a `;`
                // too, so that quote opens no string and that `;` no
                // comment, as there.
                //
                // Two errors keep their own extent. A `\r` with more of
                // its line after it (beancount reads it as a space; see
                // `stray_cr_trivia_end`). And a mid-file BOM that starts
                // its line, which is layout-transparent here
                // (`apply_err_layout_transparency`) so that the directive
                // of a concatenated file after it still parses, under its
                // own `BomInDirectiveBody` diagnostic: deliberately not
                // beancount's `Invalid token: '\ufeff2024-01-01'`.
                //
                // Only there (#2928). Anywhere else on a line, layout is
                // not at stake, and a BOM-led error runs to the next
                // blank like any other, as beancount's does: `<BOM>"x"`,
                // `<BOM>#!d` and `<BOM>#+x` are each one invalid token,
                // so the quote opens no string and the `#!` / `#+` starts
                // no token of its own.
                let text = &source[span.start..];
                #[cfg(test)]
                test_counters::ERROR_SCANNED_BYTES
                    .with(|c| c.set(c.get() + (span.end - span.start)));
                // `span.start == last_newline_end` is the test that
                // matters: on the AST path, which drops whitespace,
                // `at_line_start` still holds for a BOM after the
                // indentation (`  <BOM>"y"`), which is mid-line. The
                // offset test alone would do today, as `last_newline_end`
                // moves only where `at_line_start` is set; the flag keeps
                // `new_mid_line`'s promise (no line-start rule for its
                // first token) without relying on its offset being past 0.
                let bom_starts_line = text.starts_with(crate::bom::BOM_CHAR)
                    && self.at_line_start
                    && span.start == self.last_newline_end;
                // The run of BOMs that starts a line keeps its own extent
                // only while what follows it lexes as beancount lexes the
                // rest of its token (#2956). Two shapes do not:
                //
                // - The BOMs start an account in beancount
                //   (`bom_led_account`) and the account starts with a
                //   `:` (`<BOM>:A`): here `:A` at the start of the line
                //   would be a line beancount skips, hiding the rest of
                //   it. The token takes in the BOMs and that account, as
                //   a BOM-led one mid-line does.
                // - They start no account, so beancount's invalid token
                //   runs to the next blank, and the run starts with a
                //   line-start form beancount skips (`;`, `%`, `#`, `!`,
                //   `&`, `?`, `:`) or holds a `"` or a `;`: here that
                //   would open a comment or a string reaching past the
                //   run. The token runs to the blank like any other
                //   BOM-led one (`<BOM>; c x` is `'<BOM>;'`, `'c'` and
                //   `'x'` there, and `<BOM>~"x` opens no string).
                //
                // Layout is no longer at stake in either: a non-blank
                // follows the BOMs. Decided once, at the run's first BOM
                // (each later one keeps its own extent when the run
                // does), and the token consumes what it reads, so a run
                // and the word after it are read once.
                let first_of_run =
                    bom_starts_line && !source[..span.start].ends_with(crate::bom::BOM_CHAR);
                let line_start_bom_end = if first_of_run {
                    let after_run = &text[leading_bom_run(text)..];
                    if after_run.starts_with([' ', '\t', '\r', '\n']) || after_run.is_empty() {
                        None
                    } else if let Some((_, account_end)) = bom_led_account(text) {
                        after_run
                            .starts_with(':')
                            .then_some(span.start + account_end)
                    } else {
                        let word_end = text.find([' ', '\t', '\r', '\n']).unwrap_or(text.len());
                        (after_run.starts_with([';', '%', '#', '!', '&', '?', ':'])
                            || text[..word_end].contains(['"', ';']))
                        .then_some(span.start + word_end)
                    }
                } else {
                    None
                };
                let end = if let Some(end) = line_start_bom_end {
                    end
                } else if text.starts_with('\r') || bom_starts_line {
                    span.end
                } else if let Some((run, account_end)) = bom_led_account(text) {
                    // A run of BOMs beancount reads as an account's start
                    // (`bom_led_account`). When an account of its own
                    // follows the BOMs (`$x \u{feff}Assets:A`), they are
                    // one token, as the line-start ones are, and the
                    // account lexes as one; otherwise (`\u{feff}assets:A`,
                    // `\u{feff}1:A`) the token ends where beancount's
                    // account does. Either way the error recovery counts
                    // it as none of beancount's invalid tokens.
                    if account_follows_bom_run(text) {
                        span.start + run
                    } else {
                        span.start + account_end
                    }
                } else {
                    span.start + text.find([' ', '\t', '\r', '\n']).unwrap_or(text.len())
                };
                let mut restart = end < span.end;
                // A failed `String` scan. logos reports everything the
                // `"([^"\\]|\\.)*"` regex scanned as ONE error, so a
                // stray quote hid every directive after it behind a
                // single error (#2784); beancount reports the quote's
                // run and carries on. The scan fails in one of two ways:
                // it reaches the end of the input without a closing `"`,
                // or it stops at a `\` before a line break (`\\.` does
                // not match a newline). Either way the error ends at its
                // run, above, and lexing resumes there. This cannot
                // change which quotes pair up: every `"` inside the
                // scanned region was escaped from the scan's point of
                // view, so it is glued to the `\` before it, and the
                // invalid run that takes that `\` takes the quote too.
                if source[error_start..span.end].starts_with('"') {
                    let line_end = line_end_before_newline(source, error_start);
                    if line_end < span.end {
                        // Every `"` up to where this scan stopped is
                        // escaped in its alignment, so any later scan
                        // starting before that point reaches it (or the
                        // end of its own line) too. Lex one line at a
                        // time up to there, so each such scan stops at
                        // its own line: restarting over the whole rest
                        // of the file let K stray quotes cost O(K * n)
                        // (one `\"` per line), whichever way the scans
                        // stopped.
                        self.chunk_until = self.chunk_until.max(span.end);
                        self.lex_end = line_chunk_end(source, line_end);
                        restart = true;
                    }
                }
                if restart {
                    self.restart_lexer(end);
                } else if end > span.end {
                    self.lexer.bump(end - span.end);
                }
                span.end = end;
                let invalid_text = &source[span.clone()];
                apply_err_layout_transparency(
                    invalid_text,
                    span.start,
                    &mut self.at_line_start,
                    &mut self.last_newline_end,
                );
                Some((Token::Error(invalid_text), span.into()))
            }
        }
    }
}

/// Whether `result` is a lone ASCII capital letter, which lexes as a one-letter
/// `Currency` (or `Flag`) here and is beancount's `CAPITAL` only before a
/// space, tab or `\n`. See the lookahead in `TokenIter::next`.
const fn is_lone_capital(result: &Result<Token<'_>, ()>) -> bool {
    match result {
        Ok(token) => is_lone_capital_token(token),
        Err(()) => false,
    }
}

/// Whether every rewrite step of [`TokenIter::next`] leaves a lexed `token`
/// as it is, so it can go straight to `emit_token`. Each step first asks for
/// one of the kinds named here: the stray-`\r` step a `Whitespace` (or an
/// error), the three lone-capital steps `is_lone_capital_token`, the
/// mid-line comment-marker steps a `PercentComment`, `Shebang` or
/// `EmacsDirective`, the comment-to-line-end step one of those or a
/// `Comment`, the AST path's blank dropping a `Whitespace`, and the arms
/// before `Ok(token)` a `Newline`, `Hash`, `Pending`, `Colon`, `Flag` or
/// `Star`. A kind added to a step must be added here too; the
/// `rewrite_free_tokens_lex_as_before` test replays the slow path on every
/// token of its inputs to catch one that is not.
const fn rewrite_free(token: &Token<'_>) -> bool {
    match token {
        Token::Whitespace(_)
        | Token::Comment(_)
        | Token::PercentComment(_)
        | Token::Shebang(_)
        | Token::EmacsDirective(_)
        | Token::Newline
        | Token::Hash
        | Token::Pending
        | Token::Colon
        | Token::Flag(_)
        | Token::Star
        | Token::Error(_)
        | Token::Indent(_)
        | Token::DeepIndent(_) => false,
        _ => !is_lone_capital_token(token),
    }
}

/// [`is_lone_capital`], for a token.
const fn is_lone_capital_token(token: &Token<'_>) -> bool {
    matches!(token, Token::Currency(s) | Token::Flag(s) if is_lone_capital_text(s))
}

/// Whether a currency or flag token's `text` is a lone capital letter,
/// beancount's `CAPITAL`: a token only before a space, tab or `\n`
/// (`[A-Z]/[ \t\n]`). Glued to anything else it starts an invalid token
/// that runs to the next blank (`G}`, `G,`), and the lexer reads it so too
/// (`is_lone_capital`). The formatter asks this so that it never writes
/// such a currency glued to what follows it.
///
/// Defined once, as `rustledger_core::format::is_lone_capital`, so core's
/// typed-directive printer (BQL `PRINT`, `canonicalize_directives`) and this
/// lexer cannot disagree on which text is a lone capital.
pub(crate) const fn is_lone_capital_text(text: &str) -> bool {
    rustledger_core::format::is_lone_capital(text)
}

/// Whether beancount ignores the whole line starting at column 0 with `line`.
///
/// `line` is the line's text from column 0 on (the rest of the source from
/// there will do). Ignored are a `;` comment, and a `#`, `*`, `:` or flag
/// character (`[!&#?%]`) with at least one more byte on its line, except a
/// `#` that starts a tag (#2779).
///
/// Beancount's rules are `^[\*\:\#]/.` and `^{FLAGS}/.`, and flex's `.` is
/// any byte but `\n`: a bare marker, with its line ending or the end of the
/// source right after it, is a token there (reported as `unexpected HASH`,
/// `FLAG`, `ASTERISK` or `COLON`), and a `\r` counts as the byte, so a bare
/// marker on a CRLF line is ignored. A `#` with a tag character after it is
/// a `TAG`, as beancount's longer tag match wins. The one rule for the
/// lexer's column-0 `#`, `!`, `&`, `?`, `:` and `%` arms in `TokenIter` and
/// for `convert`'s `previous_line_is_a_gap` and `is_section_marker` (the
/// `*` heading), and of the LSP's parse-error surface cleanup (`clean_line`
/// in `rustledger-lsp`), which is why it is public.
#[must_use]
pub fn beancount_ignores_line(line: &str) -> bool {
    match line.as_bytes() {
        [b';', ..] => true,
        [b'#', next, ..] => {
            *next != b'\n' && !(next.is_ascii_alphanumeric() || b"-_/.".contains(next))
        }
        [b'*' | b':' | b'!' | b'&' | b'?' | b'%', next, ..] => *next != b'\n',
        _ => false,
    }
}

/// The end of the line that contains `from`, including its `\n` (or the end
/// of the source). `TokenIter` lexes one such line at a time after a failed
/// string scan was cut at its line, up to where that scan stopped (#2784).
fn line_chunk_end(source: &str, from: usize) -> usize {
    source[from..]
        .find('\n')
        .map_or(source.len(), |i| from + i + 1)
}

/// Where a whole-line token that starts before `from` ends: before the
/// `Newline` token that follows it, or at the end of the source, and before
/// the stray-`\r` run (a `[ \t\r]` run from a `\r` on) right in front of
/// either.
///
/// `Newline` is `\r?\n`, so on a CRLF line it starts at the `\r`; ending at
/// the `\n` would hand that byte to both tokens and break the lossless
/// round-trip (#2769). A run of spaces, tabs and `\r`s from a `\r` on before
/// it (`\r\r\n`, `\r \r\n`), or before the end of the source, is left out
/// too: it lexes as the `Whitespace` trivia that follows the line (#2774),
/// as after any other token, so a line reads the same with or without it
/// (#2779). Spaces and tabs before the run's first `\r` stay in the line,
/// and so does a `\r` with more of the line after it. The result sits on a
/// `\r`, a `\n` or the end of the source, so it is always a char boundary.
/// Shared by the column-0 `#` comment and `*` heading arms of `TokenIter`,
/// and by its cut of an unterminated string.
fn line_end_before_newline(source: &str, from: usize) -> usize {
    let nl = source[from..].find('\n').map_or(source.len(), |i| from + i);
    let line = &source[from..nl];
    let run_start = line.trim_end_matches([' ', '\t', '\r']).len();
    from + line[run_start..]
        .find('\r')
        .map_or(line.len(), |i| run_start + i)
}

fn tokenize_inner(source: &str, keep_whitespace: bool) -> Vec<(Token<'_>, Span)> {
    // Pre-size to avoid reallocation churn. A beancount token averages ~4 bytes
    // of source (dates, numbers, currencies, whitespace runs), so `len / 4` is a
    // close estimate of the token count. Profiling showed the unsized `Vec`
    // reallocating ~17× — the single largest lexer allocation (see the
    // `profiling` data branch). Capped so a pathological input (e.g. a huge
    // whitespace/comment run that lexes to few tokens) can't amplify into a
    // multi-GB up-front reservation — the parser must handle malformed input
    // gracefully; beyond the cap the `Vec` just grows normally.
    let mut tokens = Vec::with_capacity((source.len() / 4).min(TOKEN_CAPACITY_CAP));
    tokens.extend(TokenIter::new(source, keep_whitespace));
    tokens
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tokenize_date() {
        let tokens = tokenize("2024-01-15");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Date("2024-01-15")));
    }

    #[test]
    fn test_tokenize_date_single_digit_month() {
        // Single-digit month should be tokenized as Date
        let tokens = tokenize("2024-1-15");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Date("2024-1-15")));
    }

    #[test]
    fn test_tokenize_date_single_digit_day() {
        // Single-digit day should be tokenized as Date
        let tokens = tokenize("2024-01-5");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Date("2024-01-5")));
    }

    #[test]
    fn test_tokenize_date_single_digit_month_and_day() {
        // Single-digit month and day should be tokenized as Date
        let tokens = tokenize("2024-1-1");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Date("2024-1-1")));
    }

    #[test]
    fn test_tokenize_date_slash_separator_single_digit() {
        // Slash separator with single-digit parts
        let tokens = tokenize("2024/1/5");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Date("2024/1/5")));
    }

    #[test]
    fn test_tokenize_number() {
        let tokens = tokenize("1234.56");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Number("1234.56")));

        // Negative numbers are now Minus + Number (enables subtraction expressions)
        let tokens = tokenize("-1,234.56");
        assert_eq!(tokens.len(), 2);
        assert!(matches!(tokens[0].0, Token::Minus));
        assert!(matches!(tokens[1].0, Token::Number("1,234.56")));
    }

    #[test]
    fn test_tokenize_account() {
        let tokens = tokenize("Assets:Bank:Checking");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(
            tokens[0].0,
            Token::Account("Assets:Bank:Checking")
        ));
    }

    #[test]
    fn test_tokenize_account_unicode() {
        // Unicode uppercase letters and CJK characters are valid at the
        // START of account components. Emoji and symbols are not — there.
        //
        // INSIDE a component they now are (#1930). This assertion used to
        // require the opposite; beancount accepts `Assets:CORP✨` and a
        // committed fava-portfolio-returns fixture uses it, so the old
        // expectation was pinning a stricter-than-beancount rule that made us
        // refuse real files. Verified against beancount before flipping it.
        let tokens = tokenize("Assets:CORP✨");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:CORP✨")),
            "a non-ASCII symbol inside a component is a valid Account (beancount accepts it)"
        );
        assert!(
            !tokens.iter().any(|(t, _)| matches!(t, Token::Error(_))),
            "the whole name lexes cleanly now; no Error token should remain"
        );
        // The boundary that keeps the widening safe: ASCII punctuation still
        // terminates the account, so a price sigil cannot be swallowed into it.
        let tokens = tokenize("Assets:CORP@2.00");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:CORP")),
            "an ASCII `@` must still end the account name, not join it"
        );

        // CJK sub-component start — now valid (CJK ideographs are \p{Lo})
        let tokens = tokenize("Assets:沪深300");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:沪深300")),
            "CJK characters at the start of a sub-component should tokenize as Account"
        );

        // Full CJK sub-component — valid
        let tokens = tokenize("Assets:日本銀行");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:日本銀行")),
            "CJK sub-component should tokenize as Account"
        );

        // Cyrillic account type — valid (Cyrillic uppercase is \p{Lu})
        let tokens = tokenize("Капитал:Retained");
        assert!(
            matches!(tokens[0].0, Token::Account("Капитал:Retained")),
            "Cyrillic-starting account should tokenize as Account"
        );

        // Fully CJK account — valid
        let tokens = tokenize("资产:银行:支票");
        assert!(
            matches!(tokens[0].0, Token::Account("资产:银行:支票")),
            "Fully CJK account should tokenize as Account"
        );
    }

    /// Regression for issue #736/#739: Unicode letters AFTER an ASCII start
    /// in account sub-components are valid per the beancount v3 spec.
    #[test]
    fn test_tokenize_account_unicode_letters_after_ascii_start() {
        // French: É after ASCII start
        let tokens = tokenize("Assets:Banque-Épargne");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:Banque-Épargne")),
            "accented Latin letter after ASCII start should tokenize as Account, got: {tokens:?}"
        );

        // German: ü after ASCII start
        let tokens = tokenize("Assets:Müller");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:Müller")),
            "German umlaut after ASCII start should tokenize as Account, got: {tokens:?}"
        );

        // Mixed CJK after ASCII start — letters are allowed
        let tokens = tokenize("Assets:CorpJP日本");
        assert!(
            matches!(tokens[0].0, Token::Account("Assets:CorpJP日本")),
            "CJK letters after ASCII start should tokenize as Account, got: {tokens:?}"
        );
    }

    #[test]
    fn test_tokenize_currency() {
        let tokens = tokenize("USD");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Currency("USD")));
    }

    #[test]
    fn test_tokenize_single_char_currency() {
        // Single-char NYSE/NASDAQ tickers: T (AT&T), V (Visa), F (Ford), X (US Steel)
        let tokens = tokenize("T");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Currency("T")));

        let tokens = tokenize("V");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Currency("V")));

        let tokens = tokenize("F");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Currency("F")));
    }

    #[test]
    fn test_single_char_currency_is_txn_flag() {
        // Single-char currencies should be recognized as potential transaction flags
        let token = Token::Currency("T");
        assert!(token.is_txn_flag());

        // Multi-char currencies should NOT be transaction flags
        let token = Token::Currency("USD");
        assert!(!token.is_txn_flag());
    }

    #[test]
    fn test_tokenize_string() {
        let tokens = tokenize(r#""Hello, World!""#);
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::String(r#""Hello, World!""#)));
    }

    #[test]
    fn test_tokenize_keywords() {
        let tokens = tokenize("txn balance open close");
        assert_eq!(tokens.len(), 4);
        assert!(matches!(tokens[0].0, Token::Txn));
        assert!(matches!(tokens[1].0, Token::Balance));
        assert!(matches!(tokens[2].0, Token::Open));
        assert!(matches!(tokens[3].0, Token::Close));
    }

    #[test]
    fn test_tokenize_tag_and_link() {
        let tokens = tokenize("#my-tag ^my-link");
        assert_eq!(tokens.len(), 2);
        assert!(matches!(tokens[0].0, Token::Tag("#my-tag")));
        assert!(matches!(tokens[1].0, Token::Link("^my-link")));
    }

    #[test]
    fn test_tokenize_comment() {
        let tokens = tokenize("; This is a comment");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::Comment("; This is a comment")));
    }

    /// Cutting a failed `"` scan at its line must not make lexing quadratic
    /// (#2784 review). With one `\"` per line, every line's quote opens a
    /// scan that cannot close; restarting the lexer over the rest of the
    /// file for each one cost O(lines * size) (55 s on 900 KB). The scans
    /// fail either at the end of the input or, with a lone `\` line after
    /// them, at that `\`-before-newline stop (43 s on 900 KB before the
    /// line mode covered that case). The bytes visible to restarted lexers
    /// must stay linear in the input either way.
    #[test]
    fn test_tokenize_lossless_unterminated_quotes_lex_in_linear_time() {
        const LINES: usize = 2_000;
        for (label, tail) in [("end of input", ""), ("backslash stop", "\\\n")] {
            let src = "\\\"\n".repeat(LINES) + tail;
            test_counters::RESTART_VISIBLE_BYTES.with(|c| c.set(0));
            let tokens = tokenize_lossless(&src);
            let visible = test_counters::RESTART_VISIBLE_BYTES.with(std::cell::Cell::get);
            assert!(
                visible <= 2 * src.len(),
                "{label}: restarted lexers saw {visible} bytes of a {}-byte input",
                src.len()
            );
            // And each `\"` line still comes out as one invalid token, as in
            // beancount, then its newline.
            assert!(
                tokens[..2 * LINES]
                    .chunks(2)
                    .all(|t| matches!(t, [(Token::Error("\\\""), _), (Token::Newline, _)])),
                "{label}: {:?}",
                &tokens[..6]
            );
        }
    }

    /// The lookahead after a lone capital (`error_later_in_run`) stays linear
    /// (#2872). Each lone capital in a run of glued one-letter tokens would
    /// rescan the rest of the run for an error; a clean run is remembered, and
    /// a run with an error becomes one token, so neither is scanned again.
    #[test]
    fn test_tokenize_lossless_lone_capital_lookahead_is_linear() {
        const N: usize = 20_000;
        for (label, src, errors) in [
            // A glued run is one invalid token, as in beancount (#2982).
            ("glued run", "{1 ".to_string() + &"V,".repeat(N) + "}\n", 1),
            ("error at its end", "V,".repeat(N) + "$\n", 1),
        ] {
            test_counters::CAPITAL_RUN_SCANNED_BYTES.with(|c| c.set(0));
            let tokens = tokenize_lossless(&src);
            let scanned = test_counters::CAPITAL_RUN_SCANNED_BYTES.with(std::cell::Cell::get);
            assert!(
                scanned <= 2 * src.len(),
                "{label}: scanned {scanned} bytes of a {}-byte input",
                src.len()
            );
            let found = tokens
                .iter()
                .filter(|(t, _)| matches!(t, Token::Error(_)))
                .count();
            assert_eq!(found, errors, "{label}");
        }
    }

    /// The glued-capital rule decides a run a transaction's flag leads once
    /// (#2982): every capital in such a run stays a token, so the lexer goes
    /// on inside it, and asking `capital_rule_applies` for each capital
    /// scanned the run back to its start every time (quadratic).
    #[test]
    fn test_tokenize_lossless_flag_led_run_is_decided_once() {
        const N: usize = 20_000;
        for (label, src) in [
            (
                "strings",
                "2024-01-02 P".to_string() + &"\"x\"T".repeat(N) + "\n",
            ),
            (
                "at signs",
                "2024-01-02 P@".to_string() + &"T@".repeat(N) + "\n",
            ),
            (
                "glued to the date",
                "2024-01-02P@".to_string() + &"T@".repeat(N) + "\n",
            ),
            (
                "indented",
                "  2024-01-02 P@".to_string() + &"T@".repeat(N) + "\n",
            ),
        ] {
            test_counters::CAPITAL_RULE_SCANNED_BYTES.with(|c| c.set(0));
            let _ = tokenize_lossless(&src);
            let scanned = test_counters::CAPITAL_RULE_SCANNED_BYTES.with(std::cell::Cell::get);
            assert!(
                scanned <= 2 * src.len(),
                "{label}: scanned {scanned} bytes of a {}-byte input",
                src.len()
            );
        }
    }

    /// A `#!`, `#+` or `%` that `next` splits into its first character is
    /// never lexed to its line end first (#2989). Each one on a line used to
    /// be lexed as a comment token to the line's end and thrown away, so a
    /// line repeating `1#!` or `x %` lexed the rest of the line once per
    /// repetition. Column 0 is covered too: a `#!` there stays a comment, a
    /// `%` there a comment unless its line is a bare `%`.
    #[test]
    fn test_tokenize_lossless_split_comment_is_not_lexed_to_its_line_end() {
        const N: usize = 20_000;
        for (label, src) in [
            ("`1#!` run", "1".to_string() + &"#!1".repeat(N) + "\n"),
            ("`#!#!` run", "x ".to_string() + &"#!".repeat(N) + "\n"),
            ("`#+#+` run", "x ".to_string() + &"#+".repeat(N) + "\n"),
            ("`A#!` run", "A".to_string() + &"#!A".repeat(N) + "\n"),
            ("`A#+` run", "A".to_string() + &"#+A".repeat(N) + "\n"),
            (
                "`#!T` after a flag",
                "2024-01-02 P".to_string() + &"#!T".repeat(N) + "\n",
            ),
            ("`x %` words", "x ".to_string() + &"%x ".repeat(N) + "\n"),
            ("`%%` run", "x ".to_string() + &"%".repeat(N) + "\n"),
            ("indented `#!`", "  ".to_string() + &"#!x".repeat(N) + "\n"),
            ("column-0 lines", "#!x\n%y\n#+z\n".repeat(N)),
        ] {
            test_counters::SPLIT_COMMENT_LEXED_BYTES.with(|c| c.set(0));
            let _ = tokenize_lossless(&src);
            let lexed = test_counters::SPLIT_COMMENT_LEXED_BYTES.with(std::cell::Cell::get);
            assert!(
                lexed <= 2 * src.len(),
                "{label}: lexed {lexed} split-comment bytes of a {}-byte input",
                src.len()
            );
        }
    }

    /// Naming the mid-line `#!` and `#+` markers in a parse's errors steps
    /// over each source byte and each error a bounded number of times
    /// (#2989). Each marker used to scan back to its line's start and search
    /// the error list from the front, so a line of `#!#!...` cost its length
    /// per marker, and a file of indented `  #+x` lines the whole error list
    /// per line.
    #[test]
    fn test_parse_mid_line_markers_are_named_in_linear_steps() {
        const N: usize = 20_000;
        for (label, src) in [
            ("`#!#!` run", "x ".to_string() + &"#!".repeat(N) + "\n"),
            ("`1#!` run", "1".to_string() + &"#!1".repeat(N) + "\n"),
            (
                "`#+` run after blanks",
                " ".repeat(N) + &"#+".repeat(N) + "\n",
            ),
            ("indented `#+` lines", "  #+x\n".repeat(N)),
            ("`#!` after a posting", "  Assets:A 1 USD #!x\n".repeat(N)),
        ] {
            test_counters::MID_LINE_MARKER_STEPS.with(|c| c.set(0));
            let _ = crate::parse(&src);
            let steps = test_counters::MID_LINE_MARKER_STEPS.with(std::cell::Cell::get);
            assert!(
                steps <= 3 * src.len(),
                "{label}: {steps} steps for a {}-byte input",
                src.len()
            );
        }
    }

    /// The lookahead after a lone capital never lexes a comment or string
    /// past the capital's run (#2977). Each `A;x` on a line used to lex its
    /// comment to the line's end and throw it away, as the run ends at the
    /// blank, so the next capital lexed the rest of the line again; `%`,
    /// `#!` and a string with no closing quote in the run did the same.
    #[test]
    fn test_tokenize_lossless_lone_capital_lookahead_reads_no_token_past_its_run() {
        const N: usize = 20_000;
        for (label, src) in [
            ("`;` comments", "A;x ".repeat(N) + "\n"),
            (
                "`;` comments in an open",
                "2024-01-01 open Assets:A ".to_string() + &"T;x ".repeat(N) + "\n",
            ),
            ("`%` comments", "A%x ".repeat(N) + "\n"),
            ("`#!` lines", "A#!x ".repeat(N) + "\n"),
            ("open strings", "A\"x ".repeat(N) + "\n"),
            ("escaped blanks", "A\"x\\ ".repeat(N) + "\n"),
            ("closed strings", "A\"x\" ".repeat(N) + "\n"),
        ] {
            test_counters::CAPITAL_PEEK_LEXED_BYTES.with(|c| c.set(0));
            let tokens = tokenize_lossless(&src);
            let lexed = test_counters::CAPITAL_PEEK_LEXED_BYTES.with(std::cell::Cell::get);
            assert!(
                lexed <= 2 * src.len(),
                "{label}: lexed {lexed} bytes of a {}-byte input",
                src.len()
            );
            assert!(!tokens.is_empty(), "{label}");
        }
    }

    /// A long `[ \t\r]` run that does not reach its line ending must not
    /// make lexing quadratic (#2804 review). Each of its `\r` bytes is a
    /// lone-`\r` error token whose stray-`\r` scan ran to the end of the run
    /// and failed, so a run of N bytes cost O(N^2) (over 120 s on 1 MB). The
    /// bytes those scans step over must stay linear in the input.
    ///
    /// Each run ends at a token that lexes (`USD`), so its `\r` bytes stay
    /// errors; a run that ends at an error is trivia (#2966), and has its
    /// own linear-cost guard below.
    #[test]
    fn test_tokenize_lossless_long_cr_run_not_at_a_line_end_lexes_in_linear_time() {
        const N: usize = 20_000;
        for (label, src) in [
            (
                "\\r run",
                "2024-01-01 open Assets:A\n".to_string() + &"\r".repeat(N) + "USD\n",
            ),
            ("\\r and space run", "\r ".repeat(N) + "USD\n"),
            // An unterminated quote puts the rest of the file in
            // line-at-a-time mode, so the run is lexed after a restart.
            (
                "\\r run in line-at-a-time mode",
                "\"x\n".to_string() + &"\r".repeat(N) + "USD\n",
            ),
        ] {
            test_counters::STRAY_CR_SCANNED_BYTES.with(|c| c.set(0));
            let tokens = tokenize_lossless(&src);
            let scanned = test_counters::STRAY_CR_SCANNED_BYTES.with(std::cell::Cell::get);
            assert!(
                scanned <= 2 * src.len(),
                "{label}: stray-\\r scans stepped over {scanned} bytes of a {}-byte input",
                src.len()
            );
            // One token of no indent: the run starts its line, and more of
            // the line follows it.
            assert!(
                tokens
                    .iter()
                    .any(|(t, _)| matches!(t, Token::CrBlank(run) if run.len() >= N)),
                "{label}"
            );
        }
    }

    /// The stray-`\r` runs of #2966 stay linear: no run reads ahead (one that
    /// starts its line is a `CrBlank`, a mid-line one a blank), so a
    /// `\rB\rB...` chain costs no lookahead. Counted are
    /// the bytes the stray-`\r` scans step over and the bytes the
    /// invalid-token runs take in; and the error tokens, exactly.
    #[test]
    fn test_tokenize_lossless_cr_lookaheads_are_linear_and_shallow() {
        const N: usize = 20_000;
        let open = "2024-01-01 open Assets:A\n";
        // (label, source, error tokens, of which `\r` ones)
        for (label, src, errors, cr_errors) in [
            // Every run is trivia before the error after it: N errors.
            (
                "\\r$ chain",
                open.to_string() + &"\r$".repeat(N) + "\n",
                N,
                0,
            ),
            ("\\r and space run before $", "\r ".repeat(N) + "$\n", 1, 0),
            // Each capital is glued to a `\r` run that is trivia, as the
            // error after it ends it: N capitals and N `$`.
            (
                "B\\r chain",
                open.to_string() + &"B\r$ ".repeat(N) + "\n",
                2 * N,
                0,
            ),
            // A chain of capitals between `\r` bytes, ending at an error:
            // every run is trivia and every capital an error, as in
            // beancount (N capitals and the `$`). Walked once.
            (
                "\\rB chain to an error",
                open.to_string() + &"\rB".repeat(N) + "\r$\n",
                N + 1,
                0,
            ),
            // The same chain ending at a token that lexes: the `\r` bytes
            // after the first capital are mid-line, so they are blanks and
            // every capital glued to one an error; the line-start run is
            // trivia as the first capital is an error.
            (
                "\\rB chain to a token",
                open.to_string() + &"\rB".repeat(N) + "\rUSD\n",
                N,
                0,
            ),
            // Ending at a stray `\r` before the line ending: trivia all
            // along, the capitals errors.
            (
                "\\rB chain to the line end",
                open.to_string() + &"\rB".repeat(N) + "\r\r\n",
                N,
                0,
            ),
        ] {
            test_counters::STRAY_CR_SCANNED_BYTES.with(|c| c.set(0));
            test_counters::ERROR_SCANNED_BYTES.with(|c| c.set(0));
            let tokens = tokenize_lossless(&src);
            let scanned = test_counters::STRAY_CR_SCANNED_BYTES.with(std::cell::Cell::get);
            let error_bytes = test_counters::ERROR_SCANNED_BYTES.with(std::cell::Cell::get);
            assert!(
                scanned <= 4 * src.len(),
                "{label}: stray-\\r scans stepped over {scanned} bytes of a {}-byte input",
                src.len()
            );
            assert!(
                error_bytes <= 4 * src.len(),
                "{label}: invalid-token runs took in {error_bytes} bytes of a {}-byte input",
                src.len()
            );
            let found = tokens
                .iter()
                .filter(|(t, _)| matches!(t, Token::Error(_)))
                .count();
            assert_eq!(found, errors, "{label}");
            let found_cr = tokens
                .iter()
                .filter(|(t, _)| matches!(t, Token::Error("\r")))
                .count();
            assert_eq!(found_cr, cr_errors, "{label}");
        }
    }

    /// A column-0 `#` comment ends exactly where the following `Newline`
    /// token starts: before the one `\r` that `\r?\n` claims (#2769). Extra
    /// `\r` bytes before it, and a trailing `\r` at EOF, are `Whitespace`
    /// trivia after the comment, as after any other token (#2774); a `\r`
    /// with more of the line after it stays in the comment.
    #[test]
    fn test_tokenize_lossless_hash_comment_ends_before_crlf() {
        let span = |t: &(Token<'_>, Span)| (t.1.start, t.1.end);

        let tokens = tokenize_lossless("# note\r\n");
        assert_eq!(tokens.len(), 2);
        assert!(matches!(tokens[0].0, Token::Comment("# note")));
        assert!(matches!(tokens[1].0, Token::Newline));
        assert_eq!((span(&tokens[0]), span(&tokens[1])), ((0, 6), (6, 8)));

        let tokens = tokenize_lossless("# note\r\r\n");
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[0].0, Token::Comment("# note")));
        assert!(matches!(tokens[1].0, Token::Whitespace("\r")));
        assert!(matches!(tokens[2].0, Token::Newline));
        let spans: Vec<_> = tokens.iter().map(span).collect();
        assert_eq!(spans, [(0, 6), (6, 7), (7, 9)]);

        let tokens = tokenize_lossless("# note\n");
        assert!(matches!(tokens[0].0, Token::Comment("# note")));
        assert_eq!((span(&tokens[0]), span(&tokens[1])), ((0, 6), (6, 7)));

        // No `\n` follows, so no newline token claims the `\r`: it is the
        // trailing whitespace of the last line.
        let tokens = tokenize_lossless("# note\r");
        assert_eq!(tokens.len(), 2);
        assert!(matches!(tokens[0].0, Token::Comment("# note")));
        assert!(matches!(tokens[1].0, Token::Whitespace("\r")));
        assert_eq!(span(&tokens[1]), (6, 7));

        let tokens = tokenize_lossless("# a\rb\r\n");
        assert!(matches!(tokens[0].0, Token::Comment("# a\rb")));
        assert!(matches!(tokens[1].0, Token::Newline));
    }

    /// A `;` comment glued to a token that ends in a capital but is no lone
    /// capital (a tag, a link, a currency of more letters) runs through a
    /// mid-line `\r` like any other comment (#3612). It used to stop there,
    /// as after a lone capital, so the rest of the line lexed as tokens of
    /// its own (`#.33` a tag beancount never sees). Glued to a lone capital
    /// it still stops: the `\r` ends beancount's invalid token (`B;c`).
    #[test]
    fn test_tokenize_lossless_comment_glued_to_a_capital_ending_token_takes_its_cr() {
        let comment_after = |src: &str, first: Token<'_>| -> String {
            let tokens = tokenize_lossless(src);
            let at = tokens
                .iter()
                .position(|(t, _)| *t == first)
                .unwrap_or_else(|| panic!("{src:?}: no {first:?} in {tokens:?}"));
            match tokens.get(at + 1) {
                Some((Token::Comment(text), _)) => (*text).to_string(),
                other => panic!("{src:?}: {other:?} after {first:?}"),
            }
        };
        for (src, first, comment) in [
            ("2323-2-3##O;\r#.33\n", Token::Tag("#O"), ";\r#.33"),
            ("2024-01-02 * #O;\rx\n", Token::Tag("#O"), ";\rx"),
            ("2024-01-02 * #a-O;\rx\n", Token::Tag("#a-O"), ";\rx"),
            ("2024-01-02 * ^O;\rx\n", Token::Link("^O"), ";\rx"),
            (
                "2024-01-01 open Assets:A X9B;c\rmore\n",
                Token::Currency("X9B"),
                ";c\rmore",
            ),
        ] {
            assert_eq!(comment_after(src, first), comment, "{src:?}");
        }
        // Glued to a transaction's lone-capital flag (a one-letter
        // `Currency` here), which stays a token.
        assert_eq!(
            comment_after("2024-01-02 P;c\rmore\n", Token::Currency("P")),
            ";c"
        );
    }

    #[test]
    fn test_tokenize_indentation() {
        let tokens = tokenize("txn\n  Assets:Bank 100 USD");
        // Should have: Txn, Newline, Indent, Account, Number, Currency
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Indent(_))));
    }

    /// `Token::Error`'s Display impl strips embedded BOM bytes — if a
    /// mid-file U+FEFF gets captured into a lexer error span, the
    /// diagnostic still renders human-readably. The leading-BOM case
    /// is handled at the `crate::parse` boundary (see `crate::bom`),
    /// so this defensive measure only matters for mid-file BOMs that
    /// fall into the lexer's default error path.
    #[test]
    fn test_display_token_error_strips_embedded_bom() {
        let payload = "foo\u{FEFF}bar";
        let s = format!("{}", Token::Error(payload));
        assert_eq!(s, "foo<BOM>bar");
        assert!(!s.contains(crate::bom::BOM_CHAR));
    }

    /// A `%` that is not at column 0 is a FLAG, as in beancount (#2802), and an
    /// indented one still gets its `Indent`, like any token starting a line. At
    /// column 0 it is a whole-line comment.
    #[test]
    fn test_tokenize_percent_is_a_flag_outside_column_0() {
        let tokens = tokenize("2024-01-01 *\n  % Assets:A  1 USD\n% note\n");
        let kinds: Vec<String> = tokens.iter().map(|(t, _)| format!("{t:?}")).collect();
        let at = kinds
            .iter()
            .position(|k| k.starts_with("Flag(\"%\")"))
            .expect("a `%` flag");
        assert!(kinds[at - 1].starts_with("Indent("), "{kinds:?}");
        assert!(kinds[at + 1].starts_with("Account("), "{kinds:?}");
        assert!(
            kinds
                .iter()
                .any(|k| k.starts_with("PercentComment(\"% note\")")),
            "{kinds:?}"
        );
    }

    /// A `#!` or `#+` that is not at column 0 is a `#` and the token after
    /// it, as in beancount (#2928), so an invalid token later on its line is
    /// one of its own (`cd` here), and an indented one gets its `Indent`. At
    /// column 0 each is a whole-line comment. After a lone capital glued to
    /// it, the run's later error makes the run one error token, as the
    /// capital's rule reads it (`A#!x` is one invalid token in beancount).
    #[test]
    fn test_tokenize_hash_bang_and_hash_plus_are_a_hash_outside_column_0() {
        let kinds = |src: &str| -> Vec<String> {
            tokenize(src)
                .iter()
                .map(|(t, _)| format!("{t:?}"))
                .collect()
        };
        let mid = kinds("2024-01-01 * \"x\" #!cd\n");
        let at = mid
            .iter()
            .position(|k| k == "Hash")
            .unwrap_or_else(|| panic!("a `#`: {mid:?}"));
        assert_eq!(mid[at + 1], "Pending", "{mid:?}");
        assert!(mid[at + 2].starts_with("Error("), "{mid:?}");
        let plus = kinds("2024-01-01 * \"x\" #+cd\n");
        let at = plus.iter().position(|k| k == "Hash").expect("a `#`");
        assert_eq!(plus[at + 1], "Plus", "{plus:?}");
        let indented = kinds("2024-01-01 *\n  #+x\n");
        let at = indented.iter().position(|k| k == "Hash").expect("a `#`");
        assert!(indented[at - 1].starts_with("Indent("), "{indented:?}");
        for line in ["#!x\n", "#+y\n"] {
            let col0 = kinds(line);
            assert!(
                col0[0].starts_with("Shebang(") || col0[0].starts_with("EmacsDirective("),
                "{col0:?}"
            );
        }
        let glued = kinds("2024-01-01 * \"x\" A#!x\n");
        assert!(glued.iter().any(|k| k == "Error(\"A#!x\")"), "{glued:?}");
    }

    /// Which column-0 lines beancount ignores (#2779), checked against
    /// bean-check 3.2.3, and that the lexer makes exactly those (but `*`,
    /// which keeps its own token shape) one comment token.
    #[test]
    fn test_beancount_ignores_line_matches_the_lexer() {
        let cases = [
            ("; x", true),
            (";", true),
            ("# x", true),
            ("#!x", true),
            ("#\r", true),
            ("#", false),
            ("#\n", false),
            ("#a b", false),
            ("#.x", false),
            ("! x", true),
            ("!x", true),
            ("!\r", true),
            ("!", false),
            ("!\n", false),
            ("&x", true),
            ("&", false),
            ("?x", true),
            ("?\n", false),
            (":x", true),
            (": \"q", true),
            (":\n", false),
            ("%x", true),
            ("%\r", true),
            ("%\n", false),
            ("*x", true),
            ("*", false),
            ("P x", false),
            ("2024", false),
        ];
        for (line, ignored) in cases {
            assert_eq!(beancount_ignores_line(line), ignored, "{line:?}");
            if line.starts_with('*') {
                continue;
            }
            let first = &tokenize(line)[0].0;
            let is_comment = matches!(
                first,
                Token::Comment(_) | Token::PercentComment(_) | Token::Shebang(_)
            );
            assert_eq!(is_comment, ignored, "{line:?}: {first:?}");
        }
    }

    /// A mid-file BOM (any U+FEFF not at strict byte 0) reaches the
    /// lexer with no special handling — there is no BOM regex on the
    /// Token enum anymore. Logos's default error path emits `Token::Error`
    /// for the unrecognized byte; the parser's error classifier (which
    /// searches `error_text` for U+FEFF) surfaces the dedicated
    /// diagnostic on the parser side. This test pins the lexer side:
    /// some `Token::Error` appears in the stream containing the BOM byte.
    #[test]
    fn test_tokenize_mid_file_bom_falls_into_error_path() {
        // Note: this test calls `tokenize` directly with the BOM byte
        // present in the source — it does NOT go through `parse`, which
        // would have stripped a strict-byte-0 BOM. So we put the BOM
        // mid-source to bypass the strip.
        let source = "2024-01-01 open Assets:Bank USD\n\u{FEFF}";
        let tokens = tokenize(source);
        let has_bom_in_error = tokens.iter().any(|(t, _)| {
            if let Token::Error(s) = t {
                s.contains(crate::bom::BOM_CHAR)
            } else {
                false
            }
        });
        assert!(
            has_bom_in_error,
            "mid-file BOM should fall into `Token::Error`, got: {tokens:?}"
        );
    }

    /// Layout-transparency contract for mid-file BOM: a BOM at line
    /// start followed by indented content (the
    /// `cat windows-a.bean windows-b.bean` concatenation case) must
    /// NOT swallow the indent on the next token. The Err arm in
    /// `tokenize` recognizes `Token::Error("\u{FEFF}")` and preserves
    /// `at_line_start` + advances `last_newline_end` so the next
    /// real token still gets its `Token::Indent` emission.
    ///
    /// Without this special case, the Err arm sets `at_line_start =
    /// false` like for any other lex error, the indented posting
    /// fails to produce an Indent token, and the parser misclassifies
    /// the posting as a top-level directive — producing cascading
    /// errors instead of the targeted BOM diagnostic.
    #[test]
    fn test_mid_file_bom_at_line_start_preserves_following_indent() {
        // First a directive, then newline, then mid-file BOM, then
        // indented posting-like content. `tokenize` is called directly
        // (bypassing parse's strip-at-entry) so the BOM is mid-file.
        let source = "2024-01-01 open Assets:Bank USD\n\u{FEFF}  meta-key: \"v\"\n";
        let tokens = tokenize(source);
        // The Token::Error for the BOM must be present.
        let has_bom_error = tokens.iter().any(|(t, _)| {
            if let Token::Error(s) = t {
                *s == crate::bom::BOM
            } else {
                false
            }
        });
        assert!(
            has_bom_error,
            "expected Token::Error(\"\\u{{FEFF}}\") in stream, got: {tokens:?}"
        );
        // Critically: the indent for the 2-space metadata line must
        // survive — it should be a Token::Indent(2), not absorbed.
        let has_indent_2 = tokens.iter().any(|(t, _)| matches!(t, Token::Indent(2)));
        assert!(
            has_indent_2,
            "mid-file BOM at line start must not swallow the following Indent; got: {tokens:?}"
        );
        // And the metadata key tokenizes normally on the same line.
        assert!(
            tokens
                .iter()
                .any(|(t, _)| matches!(t, Token::MetaKey("meta-key:"))),
            "expected MetaKey after BOM-prefixed indent, got: {tokens:?}"
        );
    }

    /// Consecutive BOMs at line start (logos emits each as its own
    /// Err) ALL preserve layout-transparency. The Err arm uses
    /// `trim_start_matches(BOM_CHAR)` to find non-BOM content, so a
    /// triple-concatenated Windows file producing `\n\u{FEFF}\u{FEFF}`
    /// at line start, followed by indented content, still emits the
    /// `Indent` for the metadata line. Without the `trim_start_matches`
    /// approach (using a single-BOM length check instead), the second
    /// BOM would either not advance `last_newline_end` correctly or
    /// would clobber `at_line_start`, breaking the indent walk on the
    /// next real token.
    #[test]
    fn test_consecutive_mid_file_boms_preserve_layout() {
        let source = "2024-01-01 open Assets:Bank USD\n\u{FEFF}\u{FEFF}  meta-key: \"v\"\n";
        let tokens = tokenize(source);
        // Both BOMs should appear as Token::Error.
        let bom_error_count = tokens
            .iter()
            .filter(|(t, _)| matches!(t, Token::Error(s) if *s == crate::bom::BOM))
            .count();
        assert_eq!(
            bom_error_count, 2,
            "expected 2 Token::Error(BOM) tokens, got: {tokens:?}"
        );
        // And the indent on the line containing the BOMs must survive.
        let has_indent_2 = tokens.iter().any(|(t, _)| matches!(t, Token::Indent(2)));
        assert!(
            has_indent_2,
            "consecutive mid-file BOMs at line start must not swallow following indent; \
             got: {tokens:?}"
        );
        assert!(
            tokens
                .iter()
                .any(|(t, _)| matches!(t, Token::MetaKey("meta-key:"))),
            "expected MetaKey after consecutive-BOM-prefixed indent, got: {tokens:?}"
        );
    }

    /// A long run of BOMs, at the start of a line or in the middle of one, and
    /// glued to an invalid run or to an account, is lexed and parsed in linear time: no
    /// BOM makes logos or the account lookahead rescan the BOMs after it, and
    /// no restart sees the rest of the line again (#2928). A version that let
    /// a BOM start an account scanned each line-start BOM through every BOM
    /// after it, and a 1 MB line took over a minute.
    #[test]
    fn test_tokenize_long_bom_runs_are_linear() {
        const SHORT: usize = 20_000;
        const LONG: usize = 350_000;
        let bom = crate::bom::BOM;
        // Each shape at a short run, then at a 1 MB one: the byte counters
        // (the primary guard) must stay linear in both, and the long one runs
        // on its own thread under a time budget from the short one's time, as
        // a backstop for a rescan the counters do not see (a lookahead that
        // trims the rest of the run itself). Linear, the long run takes about
        // `LONG / SHORT` times the short one; quadratic, the square of that.
        // The short run gets four times a BOM-free reference of its size
        // plus a second (its slowest linear shape takes about 0.6 of the
        // reference, and the reference slows with the machine), so a version
        // quadratic on it fails within seconds; the long one gets ten times
        // the linear ratio plus five seconds. Both run on their own thread,
        // and fail once their budget runs out instead of hanging. A budget
        // run out is retried (`crate::linear_time`): one stall of a loaded
        // machine is not a quadratic step, which runs every budget out.
        let shapes = |count: usize| {
            let run = bom.repeat(count);
            let accounts = format!("~{bom}1:A").repeat(count / 2);
            vec![
                format!("x\n{run}a\n"),
                format!("x\n{run}Assets:A\n"),
                format!("x {run}a\n"),
                format!("x {run}Assets:A\n"),
                format!("x\n{run} a\n"),
                // A blank-free run of BOM-led accounts, after a BOM-led
                // account at the start of a line, after an invalid token, and
                // after a line-start BOM before an account of its own.
                format!("x\n{bom}assets:A{accounts}\n"),
                format!("x $x {bom}assets:A{accounts}\n"),
                format!("x\n{bom}Assets:A{accounts}\n"),
                // A `<BOM>*` heading rest of `{#` tokens, each resuming the
                // rest's lexer after its brace.
                format!("x\n{bom}* H{}\n", " {#t{#$x".repeat(count / 2)),
            ]
        };
        for (short, long) in shapes(SHORT).into_iter().zip(shapes(LONG)) {
            let shape = long.chars().take(12).collect::<String>();
            // A BOM-free input of the short run's size, timed just before it,
            // so the cap scales with the machine's load (the slowest linear
            // shape takes about 0.6 of it).
            crate::linear_time::assert_on_some_attempt(&format!("{shape:?}..."), || {
                let reference = linear_bom_run_cost(&format!("x\n{}\n", "a b ".repeat(SHORT)));
                let short_budget = reference * 4 + std::time::Duration::from_secs(1);
                let short_took = cost_within(short.clone(), short_budget, "short")?;
                let budget = short_took * u32::try_from(10 * LONG / SHORT).expect("a small ratio")
                    + std::time::Duration::from_secs(5);
                let took = cost_within(long.clone(), budget, "1 MB")?;
                if took <= budget {
                    Ok(())
                } else {
                    Err(format!("the 1 MB run took {took:?}, over {budget:?}"))
                }
            });
        }
    }

    /// `linear_bom_run_cost` of `source` on its own thread, an `Err` once
    /// `budget` runs out rather than waiting on a quadratic run; a panic of
    /// the worker (a counter assertion, say) is re-raised as the failure.
    fn cost_within(
        source: String,
        budget: std::time::Duration,
        run: &str,
    ) -> Result<std::time::Duration, String> {
        let (done, wait) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || {
            let took = linear_bom_run_cost(&source);
            // The receiver is gone only once this attempt has failed.
            let _ = done.send(took);
        });
        match wait.recv_timeout(budget) {
            Ok(took) => Ok(took),
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => match worker.join() {
                Err(panic) => std::panic::resume_unwind(panic),
                Ok(()) => panic!("the {run} run sent no time"),
            },
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                Err(format!("the {run} run took over {budget:?}"))
            }
        }
    }

    /// Lex and parse `source`, check the byte counters stayed linear in its
    /// length, and return how long it took.
    fn linear_bom_run_cost(source: &str) -> std::time::Duration {
        let started = std::time::Instant::now();
        test_counters::ERROR_SCANNED_BYTES.with(|c| c.set(0));
        test_counters::RESTART_VISIBLE_BYTES.with(|c| c.set(0));
        let tokens = tokenize_lossless(source);
        assert!(!tokens.is_empty());
        // The whole parse too: its error recovery asks about each BOM
        // token, and a lookahead over the rest of the run per BOM was
        // quadratic there while the lexer was linear.
        let result = crate::parse(source);
        assert!(!result.errors.is_empty());
        let scanned = test_counters::ERROR_SCANNED_BYTES.with(std::cell::Cell::get);
        let restarted = test_counters::RESTART_VISIBLE_BYTES.with(std::cell::Cell::get);
        assert!(
            scanned <= 8 * source.len() && restarted <= 8 * source.len(),
            "{} bytes: {scanned} scanned in errors, {restarted} seen by restarts",
            source.len()
        );
        started.elapsed()
    }

    /// The error tokens of `source`, through the lossless (CST) tokenizer.
    fn error_tokens(source: &str) -> Vec<&str> {
        tokenize_lossless(source)
            .into_iter()
            .filter_map(|(t, _)| match t {
                Token::Error(s) => Some(s),
                _ => None,
            })
            .collect()
    }

    /// In the middle of a line, a BOM-led error runs to the next space, tab
    /// or line ending, as beancount's `<INVALID>[^ \t\n\r]+` does (#2928): a
    /// `"` after the BOM opens no string, and a `#!` or `#+` starts no token
    /// of its own. Two BOMs in a row are one run too.
    #[test]
    fn test_tokenize_mid_line_bom_runs_to_next_blank() {
        let bom = crate::bom::BOM;
        for (rest, run) in [
            (format!("{bom}\"x\" USD"), format!("{bom}\"x\"")),
            (format!("{bom}#!d"), format!("{bom}#!d")),
            (format!("{bom}#+x\tUSD"), format!("{bom}#+x")),
            (format!("{bom}{bom}\"x\"\n"), format!("{bom}{bom}\"x\"")),
            (format!("x{bom}\"y\""), format!("x{bom}\"y\"")),
        ] {
            let source = format!("2024-01-02 * \"n\" {rest}");
            assert_eq!(error_tokens(&source), vec![run.as_str()], "{source:?}");
        }
    }

    /// After a lone capital, a BOM is an error like any other: the run from
    /// the capital on is one error token, so its quote opens no string.
    #[test]
    fn test_tokenize_bom_after_lone_capital_runs_to_next_blank() {
        let bom = crate::bom::BOM;
        let source = format!("2024-01-02 * \"n\" A{bom}\"x\" USD\n");
        assert_eq!(
            error_tokens(&source),
            vec![format!("A{bom}\"x\"").as_str()],
            "{source:?}"
        );
    }

    /// At the start of a line a BOM still keeps its own extent (layout
    /// transparency for concatenated files, #2928 leaves it as it was): the
    /// date after it lexes, each BOM being one token. Except where what
    /// follows would not lex as beancount lexes the rest of its token
    /// (#2956): a run holding a `"` or a `;`, or starting with a line start
    /// beancount skips, is one invalid token with the BOMs, so the quote
    /// opens no string and the `;` no comment; and an account beancount reads
    /// the BOMs into that starts with `:` is one token with them, so the `:`
    /// is no skipped line.
    #[test]
    fn test_tokenize_line_start_bom_keeps_own_extent() {
        let bom = crate::bom::BOM;
        let run = format!("{bom}{bom}\"q");
        let glued = format!("{bom};c");
        let account = format!("{bom}{bom}:A");
        for (source, errors) in [
            (format!("x\n{bom}2024-01-02 open Assets:A\n"), vec![bom]),
            (format!("x\n{bom}{bom}\"q r\"\n"), vec![run.as_str(), "r\""]),
            (format!("x\n{bom};c y\n"), vec![glued.as_str(), "y"]),
            (format!("x\n{bom}{bom}:A y\n"), vec![account.as_str(), "y"]),
        ] {
            let mut want = vec!["x"];
            want.extend(errors);
            assert_eq!(error_tokens(&source), want, "{source:?}");
        }
        let source = format!("x\n{bom}2024-01-02 open Assets:A\n");
        assert!(
            tokenize_lossless(&source)
                .iter()
                .any(|(t, _)| matches!(t, Token::Date(_))),
            "{source:?}"
        );
    }

    /// A BOM after a line's indentation is in the middle of the line, so it
    /// runs to the next blank like any other mid-line BOM. On the AST path
    /// (`tokenize`, which drops whitespace) `at_line_start` still holds when
    /// the BOM's error arrives, so only `span.start == last_newline_end`
    /// tells it from a BOM in column 0: without it, `<BOM>` keeps its own
    /// extent, is layout, and the `"y"` after it lexes as an indented string.
    /// (No `Indent` comes before an error token; that is unchanged here.)
    #[test]
    fn test_tokenize_indented_bom_runs_to_next_blank() {
        let bom = crate::bom::BOM;
        let source = format!("x\n  {bom}\"y\" z\n");
        let run = format!("{bom}\"y\"");
        let tokens: Vec<_> = tokenize(&source).into_iter().map(|(t, _)| t).collect();
        assert_eq!(
            tokens,
            vec![
                Token::Error("x"),
                Token::Newline,
                Token::Error(run.as_str()),
                Token::Error("z"),
                Token::Newline,
            ],
            "{source:?}"
        );
    }

    // ===== Direct tests of `apply_err_layout_transparency` =====
    //
    // These tests exercise the helper independently of logos's
    // emission strategy. Today logos emits one Err per unrecognized
    // char, so the multi-BOM-in-one-Err code path (the
    // `trim_start_matches` loop's motivating case) is unreachable
    // from real input. The tests below feed the helper synthetic
    // invalid_text values so the defensive code is actually
    // validated rather than documentation-only.

    /// Coalesced double-BOM at line start: must advance
    /// `last_newline_end` past BOTH bytes and keep `at_line_start`.
    /// Pins the contract `trim_start_matches` exists to provide.
    #[test]
    fn err_layout_transparency_coalesced_double_bom_at_line_start() {
        let invalid_text = "\u{FEFF}\u{FEFF}";
        let span_start = 10;
        let mut at_line_start = true;
        let mut last_newline_end = 10;
        apply_err_layout_transparency(
            invalid_text,
            span_start,
            &mut at_line_start,
            &mut last_newline_end,
        );
        assert!(
            at_line_start,
            "all-BOM error span must preserve at_line_start"
        );
        assert_eq!(
            last_newline_end,
            10 + 2 * crate::bom::BOM_LEN,
            "last_newline_end must advance past BOTH BOMs, not just the first"
        );
    }

    /// Coalesced BOM + trailing content: `at_line_start` clobbers (real
    /// content follows the BOM run); `last_newline_end` still
    /// advances past the BOM portion only.
    #[test]
    fn err_layout_transparency_coalesced_bom_with_trailing_content() {
        let invalid_text = "\u{FEFF}\u{FEFF}xyz";
        let span_start = 10;
        let mut at_line_start = true;
        let mut last_newline_end = 10;
        apply_err_layout_transparency(
            invalid_text,
            span_start,
            &mut at_line_start,
            &mut last_newline_end,
        );
        assert!(
            !at_line_start,
            "trailing non-BOM content must clobber at_line_start"
        );
        assert_eq!(
            last_newline_end,
            10 + 2 * crate::bom::BOM_LEN,
            "last_newline_end advances past leading BOMs, NOT past trailing content"
        );
    }

    /// Non-BOM error: standard clobber.
    #[test]
    fn err_layout_transparency_non_bom_clobbers() {
        let invalid_text = "garbage";
        let mut at_line_start = true;
        let mut last_newline_end = 10;
        apply_err_layout_transparency(invalid_text, 10, &mut at_line_start, &mut last_newline_end);
        assert!(!at_line_start);
        assert_eq!(last_newline_end, 10, "non-BOM error must not advance");
    }

    /// All-BOM error span but NOT at line start (e.g., BOM appears
    /// mid-line after some content): `at_line_start` was already
    /// false, the inner advance guard fails, and nothing changes.
    #[test]
    fn err_layout_transparency_all_bom_not_at_line_start_is_noop() {
        let invalid_text = "\u{FEFF}\u{FEFF}";
        let span_start = 20;
        let mut at_line_start = false; // mid-line
        let mut last_newline_end = 10;
        apply_err_layout_transparency(
            invalid_text,
            span_start,
            &mut at_line_start,
            &mut last_newline_end,
        );
        assert!(!at_line_start);
        assert_eq!(last_newline_end, 10, "guard prevents stale advance");
    }

    /// Complementary to the previous test: the inner `at_line_start &&
    /// span_start == last_newline_end` guard has two clauses. The
    /// `*_not_at_line_start_*` test above exercises the first
    /// (`at_line_start = false`); THIS test pins the second
    /// (span doesn't begin at `last_newline_end`).
    ///
    /// Without exercising both clauses independently, a refactor that
    /// flipped `&&` to `||` would not be caught — either clause alone
    /// suffices to suppress the advance.
    #[test]
    fn err_layout_transparency_all_bom_span_mismatch_is_noop() {
        let invalid_text = "\u{FEFF}\u{FEFF}";
        // at_line_start IS true (the first clause's condition holds)…
        let mut at_line_start = true;
        // …but span_start (20) != last_newline_end (10), so the
        // second clause's condition fails. Combined: the advance
        // must NOT fire.
        let span_start = 20;
        let mut last_newline_end = 10;
        apply_err_layout_transparency(
            invalid_text,
            span_start,
            &mut at_line_start,
            &mut last_newline_end,
        );
        assert!(
            at_line_start,
            "all-BOM error span must preserve at_line_start regardless of span-vs-last-newline match"
        );
        assert_eq!(
            last_newline_end, 10,
            "span_start != last_newline_end must prevent stale advance"
        );
    }

    /// Round-17/18: the contract "every BOM byte is layout-
    /// transparent" covers BOMs at ANY position in a coalesced error
    /// span, not just the leading run. Pre-round-17 the
    /// implementation only inspected the leading BOM run for the
    /// `at_line_start` decision — a coalesced span like
    /// `@@<BOM>` (non-BOM head, BOM tail) was clobbered by the
    /// leading-only logic even though the trailing BOM should have
    /// been transparent (and the leading `@@` would correctly
    /// clobber on its own). The fixed implementation walks the
    /// whole span: ANY non-BOM byte clobbers; only an all-BOM span
    /// (in any arrangement) preserves `at_line_start`.
    ///
    /// These tests cover the interleaved shapes the round-17
    /// contract claims to handle: BOM-only-tail, BOM-in-middle,
    /// and the recently-flagged "BOM-only in any arrangement"
    /// preservation guarantee.
    #[test]
    fn err_layout_transparency_bom_only_in_any_arrangement_preserves() {
        // All-BOM coalesced span — preserves at_line_start AND
        // advances last_newline_end past the leading run.
        let mut at_line_start = true;
        let mut last_newline_end = 10;
        apply_err_layout_transparency(
            "\u{FEFF}\u{FEFF}",
            10, // span_start == last_newline_end → advance fires
            &mut at_line_start,
            &mut last_newline_end,
        );
        assert!(at_line_start, "all-BOM span preserves at_line_start");
        assert_eq!(
            last_newline_end, 16,
            "leading BOM run advances last_newline_end past both BOM bytes \
             (each BOM is 3 UTF-8 bytes)"
        );
    }

    /// Non-BOM head clobbers `at_line_start`. Pre-round-17 also did
    /// this (correctly); pinning prevents a regression that re-
    /// introduces a BOM-only-trim that misses non-BOM head bytes.
    #[test]
    fn err_layout_transparency_non_bom_head_clobbers() {
        let mut at_line_start = true;
        let mut last_newline_end = 0;
        apply_err_layout_transparency("@@\u{FEFF}", 10, &mut at_line_start, &mut last_newline_end);
        assert!(
            !at_line_start,
            "non-BOM head ('@@') clobbers at_line_start regardless of trailing BOM"
        );
    }

    /// BOM head + non-BOM tail clobbers (because of the tail).
    /// Pre-round-17 the leading-only logic was correct here too;
    /// pinning ensures no regression that flips to leading-only.
    #[test]
    fn err_layout_transparency_bom_head_non_bom_tail_clobbers() {
        let mut at_line_start = true;
        let mut last_newline_end = 10;
        apply_err_layout_transparency("\u{FEFF}@@", 10, &mut at_line_start, &mut last_newline_end);
        assert!(
            !at_line_start,
            "non-BOM tail ('@@') clobbers at_line_start even though span starts with BOM"
        );
        assert_eq!(
            last_newline_end, 13,
            "leading BOM run STILL advances last_newline_end past the BOM"
        );
    }

    /// Non-BOM in the middle of a BOM-flanked span clobbers. THIS
    /// is the case the round-17 docstring specifically claimed to
    /// cover; pre-round-17 the same outcome held (leading BOMs
    /// trimmed, non-empty tail clobbered) but only by accident.
    /// The fixed `has_non_bom_byte = chars().any(|c| c != BOM)`
    /// walks the whole span and makes the case explicit.
    #[test]
    fn err_layout_transparency_bom_flanking_non_bom_clobbers() {
        let mut at_line_start = true;
        let mut last_newline_end = 10;
        apply_err_layout_transparency(
            "\u{FEFF}@@\u{FEFF}",
            10,
            &mut at_line_start,
            &mut last_newline_end,
        );
        assert!(
            !at_line_start,
            "non-BOM middle ('@@') clobbers at_line_start"
        );
        assert_eq!(
            last_newline_end, 13,
            "leading BOM run advances last_newline_end past the leading BOM only"
        );
    }

    #[test]
    fn test_tokenize_transaction_line() {
        let source = "2024-01-15 * \"Grocery Store\" #food\n  Expenses:Food 50.00 USD";
        let tokens = tokenize(source);

        // Check key tokens are present
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Date(_))));
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Star)));
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::String(_))));
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Tag(_))));
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Newline)));
        assert!(
            tokens
                .iter()
                .any(|(t, _)| matches!(t, Token::Indent(_) | Token::DeepIndent(_)))
        );
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Account(_))));
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Number(_))));
        assert!(tokens.iter().any(|(t, _)| matches!(t, Token::Currency(_))));
    }

    #[test]
    fn test_tokenize_metadata_key() {
        let tokens = tokenize("filename:");
        assert_eq!(tokens.len(), 1);
        assert!(matches!(tokens[0].0, Token::MetaKey("filename:")));
    }

    #[test]
    fn test_tokenize_punctuation() {
        let tokens = tokenize("{ } @ @@ , ~");
        let token_types: Vec<_> = tokens.iter().map(|(t, _)| t.clone()).collect();
        assert!(token_types.contains(&Token::LBrace));
        assert!(token_types.contains(&Token::RBrace));
        assert!(token_types.contains(&Token::At));
        assert!(token_types.contains(&Token::AtAt));
        assert!(token_types.contains(&Token::Comma));
        assert!(token_types.contains(&Token::Tilde));
    }

    #[test]
    fn is_valid_currency_matches_lexer_rule() {
        use super::is_valid_currency as ok;
        for good in ["USD", "EUR", "T", "VTI", "BRK.B", "ETH-2", "U.S-D'X"] {
            assert!(ok(good), "{good}");
        }
        for bad in ["", "usd", "€", " USD", "USD ", "US D", "1USD"] {
            assert!(!ok(bad), "{bad:?}");
        }
    }

    /// Drift guard for #2807: `rustledger-core`'s `Amount::from_str` cannot
    /// call [`is_valid_currency`] (core is below the parser), so it carries a
    /// documented copy of the rule (`is_valid_commodity` in
    /// `rustledger-core/src/amount.rs`). This compares the two on every
    /// string of up to five characters over an alphabet covering each
    /// character class the rule distinguishes, plus the one-letter flag
    /// letters, the shapes that broke and the keyword tokens that outrank a
    /// currency.
    #[test]
    fn amount_from_str_currency_matches_lexer() {
        use rustledger_core::Amount;
        use std::str::FromStr;

        fn agree(s: &str) {
            let core = Amount::from_str(&format!("1 {s}")).is_ok();
            assert_eq!(
                core,
                is_valid_currency(s),
                "Amount::from_str and is_valid_currency disagree on {s:?}"
            );
        }

        // `T` and `P` are flag letters (`[PSTCURM]`): a lexer change that let a
        // flag token beat `Currency` for one letter would trip here.
        const ALPHABET: [char; 12] = [
            'A', 'T', 'P', '0', '\'', '.', '_', '-', '/', 'a', ':', '\u{c9}',
        ];
        let mut frontier = vec![String::new()];
        for _ in 0..5 {
            let mut next = Vec::with_capacity(frontier.len() * ALPHABET.len());
            for prefix in &frontier {
                for c in ALPHABET {
                    let mut s = prefix.clone();
                    s.push(c);
                    agree(&s);
                    next.push(s);
                }
            }
            frontier = next;
        }

        for s in [
            "/6J",
            "/ESM24",
            "/LOX21_211204_P100.25",
            "USD_",
            "A",
            "C_",
            "HOOL'",
            "P",
            "S",
            "T",
            "C",
            "U",
            "R",
            "M",
            "TT",
            "USD-",
            "BRK.B",
            "/1.14",
            "TRUE",
            "FALSE",
            "NULL",
            "True",
            "TRUEX",
            "NULL1",
            "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789",
        ] {
            agree(s);
        }
        // The named shapes, pinned on both sides (not just agreement).
        for good in ["/6J", "/ESM24", "A"] {
            assert!(is_valid_currency(good), "{good}");
        }
        for bad in ["USD_", "C_", "HOOL'", "USD-"] {
            assert!(!is_valid_currency(bad), "{bad}");
        }
    }

    #[test]
    fn is_valid_account_name_matches_lexer_rule() {
        use super::is_valid_account_name as ok;
        // Valid: standard, unicode roots/components, digit-start SUB-component,
        // hyphens, deep nesting.
        assert!(ok("Assets:Cash"));
        assert!(ok("Assets:US:BofA:Checking"));
        assert!(ok("Assets:2024-Bonus"));
        assert!(ok("Активы:Наличные")); // Cyrillic (\p{Lu} root)
        assert!(ok("資産:現金")); // CJK (\p{Lo} root)
        assert!(ok("Assets:Ægir")); // non-ASCII uppercase start
        // Invalid: single component (roots alone are not accounts).
        assert!(!ok("Assets"));
        // Invalid: digit-start ROOT (sub-components may, roots may not).
        assert!(!ok("1Assets:Cash"));
        // Invalid: lowercase starts (ASCII and non-ASCII).
        assert!(!ok("assets:Cash"));
        assert!(!ok("Assets:cash"));
        assert!(!ok("Assets:\u{e9}cash")); // é — lowercase letter start
        // Invalid: ASCII characters outside letters/digits/hyphen. The ASCII
        // restriction is the safety boundary — every character with syntactic
        // meaning in beancount is ASCII, so these can never be absorbed into an
        // account name.
        assert!(!ok("Assets:Ca sh"));
        assert!(!ok("Assets:Cash!"));
        assert!(!ok("Assets:Ca_sh")); // underscore is currency-only
        // Valid since #1930: ANY non-ASCII inside a component. beancount
        // accepts all of these; requiring `\p{L}` here meant rejecting files
        // that exist.
        assert!(ok("Assets:N\u{2116}1")); // № numero sign (So)
        assert!(ok("Assets:Cash\u{1F600}")); // emoji (So)
        // Invalid: structural.
        assert!(!ok(""));
        assert!(!ok("Assets:"));
        assert!(!ok(":Cash"));
        assert!(!ok("Assets::Cash"));
        assert!(!ok(" Assets:Cash"));
        assert!(!ok("Assets:Cash "));
        assert!(!ok("Assets:Cash\nAssets:Two"));
    }

    /// #2906: an account is lexed as beancount 3.2.3 lexes it (any non-ASCII
    /// character starts a component), and its name is then judged as
    /// beancount's grammar judges it. Each verdict below was checked with
    /// bean-check 3.2.3 (`2024-01-01 open <name>`), except the two marked as
    /// rledger's deliberate `\p{Lo}`/`\p{Lt}` extension (#816).
    #[test]
    fn is_valid_account_name_matches_beancount() {
        use super::is_valid_account_name as ok;
        let lexes_whole = |name: &str| {
            let tokens = tokenize(name);
            tokens.len() == 1 && tokens[0].0 == Token::Account(name)
        };
        // Valid in beancount: a `\p{Nd}` or `\p{Lu}` first sub-component
        // start, and anything the lexer takes after it.
        for name in [
            "Assets:\u{663}",            // ٣, Arabic-Indic digit three (Nd)
            "Assets:\u{663}Foo",         // ٣Foo
            "Assets:A\u{663}",           // A٣
            "Assets:\u{dc}n\u{ef}",      // Ünï
            "Assets:\u{c4}",             // Ä
            "Assets:3",                  // ASCII digit
            "Assets:A\u{1F600}",         // A😀
            "Assets:A:\u{65e5}\u{672c}", // later component: 日本
            "Assets:A:\u{e9}clair",      // later component: lowercase start
            "Assets:A:\u{1F600}",        // later component: emoji start
            "Assets:\u{663}:\u{e9}",     // ٣:é
        ] {
            assert!(lexes_whole(name), "{name} lexes as one account");
            assert!(ok(name), "{name} is valid in beancount");
        }
        // Lexed as one account by both, but `Invalid account name` in
        // beancount: the first sub-component start is not `\p{Lu}`/`\p{Nd}`.
        for name in [
            "Assets:\u{e9}clair", // éclair: lowercase (Ll)
            "Assets:\u{1F600}",   // emoji (So)
            "Assets:\u{1F600}A",
            "Assets:\u{308}A", // combining diaeresis (Mn)
            "Assets:\u{b2}",   // superscript two (No)
            "Assets:\u{2160}", // Roman numeral one (Nl)
            "\u{e9}clair:A",   // lowercase root start
            "\u{663}ssets:A",  // digit root start
        ] {
            assert!(lexes_whole(name), "{name} lexes as one account");
            assert!(!ok(name), "{name} is an invalid account name");
        }
        // rledger's deliberate extension (#816): caseless and titlecase
        // starts, which beancount rejects.
        assert!(ok("Assets:\u{65e5}\u{672c}")); // 日本 (Lo)
        assert!(ok("Assets:\u{1c5}")); // ǅ (Lt)
        // A BOM never starts an account (it stays its own error token).
        assert!(!lexes_whole("\u{feff}Assets:A"));
        assert!(lexes_whole("Assets:A\u{feff}"));
    }

    /// #2906: the strict check is beancount's `account.is_valid` (a full
    /// match of `ACCOUNT_RE`), plus the `\p{Lo}`/`\p{Lt}` start (#816).
    /// Verdicts checked against beancount 3.2.3 through the plugin and
    /// option sites that use it.
    #[test]
    fn is_valid_account_name_strict_matches_beancount_is_valid() {
        use super::{is_valid_account_name as ledger_ok, is_valid_account_name_strict as ok};
        for name in [
            "Assets:Cash",
            "Equity:\u{663}",       // ٣
            "Equity:CA:\u{663}x",   // ٣x
            "Assets:\u{dc}n\u{ef}", // Ünï
            "\u{c9}quit\u{e9}:A",   // Équité root
            "Assets:A-b:C",
            "\u{8cc7}\u{7522}:\u{73fe}\u{91d1}", // 資産:現金 (#816)
            "Equity:CA:\u{65e5}\u{672c}",        // 日本 (#816)
        ] {
            assert!(ok(name), "{name}");
            assert!(ledger_ok(name), "{name}: strict implies the ledger rule");
        }
        // Valid ledger accounts that beancount's `account.is_valid` rejects.
        for name in [
            "Equity:CA:\u{e9}",    // é starts a later component
            "Equity:CA:\u{1F600}", // emoji starts a later component
            "Equity:C\u{1F600}",   // emoji inside
            "Assets:Conv:\u{1F600}",
            "Assets:Rounding:\u{e9}clair",
            "A\u{1F600}:X", // a root outside [\p{L}\p{Nd}-]
        ] {
            assert!(ledger_ok(name), "{name} is a valid ledger account");
            assert!(!ok(name), "{name} fails account.is_valid");
        }
        for name in ["Assets:\u{e9}clair", "Assets:A_b", "Assets", "1A:B"] {
            assert!(!ok(name), "{name}");
        }
    }

    /// `new_mid_line` lexes from the middle of a line: no line-start rule
    /// applies to its first token, so the blanks and the word before it are
    /// not read as an indentation (`Indent`) ahead of the `#t`.
    #[test]
    fn test_token_iter_new_mid_line_applies_no_line_start_rule() {
        let tokens: Vec<_> = TokenIter::new_mid_line(" x #t", true, 3).collect();
        assert!(
            matches!(tokens.as_slice(), [(Token::Tag("#t"), _)]),
            "{tokens:?}"
        );
    }

    /// Every fast path of `TokenIter` (`next`'s for `rewrite_free` tokens
    /// and for blanks with no blank or `\r` after them, `next_kind`'s, and
    /// `RawLexer`'s first-byte `lex_fast`) gives the tokens the full rewrite
    /// chain over logos alone gives, on the AST and the CST path, and the
    /// CST's kinds and spans too: every tracked ledger and fuzz regression,
    /// and every string of up to three characters over the bytes the
    /// rewrites key on, alone and after a line prefix.
    #[test]
    fn rewrite_free_tokens_lex_as_before() {
        type Kinds = Vec<(crate::cst::SyntaxKind, Range<usize>)>;
        fn all(source: &str) -> ([Vec<(Token<'_>, Span)>; 2], Kinds) {
            (
                [tokenize(source), tokenize_lossless(source)],
                crate::cst::lossless_kind_tokens(source),
            )
        }
        fn check(source: &str) {
            let fast = all(source);
            for flag in [&test_counters::SLOW_PATH_ONLY, &test_counters::LOGOS_ONLY] {
                flag.with(|c| c.set(true));
            }
            let slow = all(source);
            for flag in [&test_counters::SLOW_PATH_ONLY, &test_counters::LOGOS_ONLY] {
                flag.with(|c| c.set(false));
            }
            assert_eq!(fast, slow, "fast path diverges on {source:?}");
        }
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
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
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut files = Vec::new();
        for dir in [
            "tests",
            "examples",
            "crates/rustledger-parser/fuzz/regressions",
        ] {
            walk(&root.join(dir), &mut files);
        }
        let mut checked = 0;
        for path in files {
            let is_input = path
                .extension()
                .is_some_and(|e| e == "beancount" || e == "bean")
                || path.components().any(|c| c.as_os_str() == "regressions");
            if let (true, Ok(text)) = (is_input, std::fs::read_to_string(&path))
                && text.len() <= 1 << 20
            {
                check(&text);
                checked += 1;
            }
        }
        assert!(checked > 100, "only {checked} files found under {root:?}");
        let alphabet = [
            " ",
            "\t",
            "\r",
            "\n",
            "\r\n",
            "A",
            "a",
            "1",
            "#",
            "%",
            "!",
            "+",
            ":",
            ";",
            "*",
            "&",
            "\"",
            "{",
            "-",
            "\u{feff}",
            "USD",
            "Assets:A",
            "2024-01-01",
            "    ",
            "\"x\"",
            "open",
            "key:",
            "?",
        ];
        let prefixes = ["", "  ", "2024-01-01 * \"x\" ", "  Assets:A  1 ", "x"];
        for a in alphabet {
            for b in alphabet {
                for c in alphabet {
                    for p in prefixes {
                        check(&format!("{p}{a}{b}{c}"));
                        check(&format!("{p}{a}{b}{c}\n{p}{c}{a}"));
                    }
                }
            }
        }
    }
}
