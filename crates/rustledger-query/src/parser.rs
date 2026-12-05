//! BQL Parser implementation.
//!
//! Uses chumsky for parser combinators.

use chumsky::error::RichReason;
use chumsky::prelude::*;
use rust_decimal::Decimal;
use std::str::FromStr;

use crate::ast::{
    BalancesQuery, BinaryOperator, ColumnDef, CreateTableStmt, Expr, FromClause, FunctionCall,
    InsertSource, InsertStmt, JournalQuery, Literal, OrderSpec, PrintQuery, Query, QuoteStyle,
    QuotedString, SelectQuery, SortDirection, Target, UnaryOperator, WindowFunction, WindowSpec,
};
use crate::error::{ParseError, ParseErrorKind};
use rustledger_core::NaiveDate;

type ParserInput<'a> = &'a str;
type ParserExtra<'a> = extra::Err<Rich<'a, char>>;

/// Helper enum for parsing comparison suffix (BETWEEN, IN, or binary comparison).
enum ComparisonSuffix {
    Between(Expr, Expr),
    Binary(BinaryOperator, Expr),
    /// IN with right-hand side (set literal or expression).
    In(Expr),
    /// NOT IN with right-hand side (set literal or expression).
    NotIn(Expr),
}

/// Maximum nesting depth of parenthesized expressions / subqueries the
/// parser accepts. The recursive (chumsky) grammar descends one stack
/// frame per open paren, so without a bound a deeply-nested input (e.g.
/// `(((((…`) overflows the stack and parses in super-linear time — a
/// denial-of-service surfaced by the query fuzzer's slow-unit corpus
/// (a ~2 KB input of
/// 1023 nested parens took >10 s and overflowed an 8 MB stack). Real
/// queries nest only a handful deep; 60 is far above any legitimate
/// query yet shallow enough to stay fast and stack-safe.
///
/// 60 is sized by the tightest stack a query runs on: the wasm32-wasip2
/// component under wasmtime's default 512 KiB `max_wasm_stack`, where the
/// grammar's recursion takes about 4 KiB per bracket and an optimized
/// build ran out of stack at 127 brackets. 60 keeps half of it free. Each
/// bracket also costs [`BRACKET_WEIGHT`] in [`MAX_EXPR_DEPTH`], so brackets
/// and operator chains cannot add up past either limit.
///
/// STACK SAFETY: the cap alone is not what keeps recursion safe — frame
/// sizes drift with toolchains (Rust 1.97's debug frames grew enough
/// that even 50 levels overflowed a 2 MiB cargo-test thread where 1.96
/// handled 100+). On native targets [`parse`] therefore runs the
/// recursive grammar on a dedicated [`PARSE_STACK_SIZE`] thread, making
/// the depth budget explicit instead of inherited from whichever thread
/// happens to call it (main = 8 MiB, cargo-test/rayon workers = 2 MiB).
/// On wasm32 there are no threads; the pre-scan cap and the engine's own
/// stack limits apply as before.
const MAX_NESTING_DEPTH: usize = 60;

/// Stack size for the dedicated parse thread on native targets. Sized
/// for `MAX_NESTING_DEPTH` recursion levels at worst-case (debug-build)
/// frame sizes with generous headroom.
#[cfg(not(target_arch = "wasm32"))]
const PARSE_STACK_SIZE: usize = 16 * 1024 * 1024;

/// Byte offset at which parenthesis nesting first exceeds
/// [`MAX_NESTING_DEPTH`], or `None` if the input stays within the bound.
///
/// Parens inside string literals (`"..."` / `'...'`) are skipped so they
/// don't count — matching the grammar, which treats them as opaque string
/// bytes rather than expression delimiters. String lexing here MUST agree
/// with [`string_literal`] (upstream semantics, #1797): backslash is an
/// ordinary byte (never an escape), and `''` continues a single-quoted
/// string. Pinned by the MAX_NESTING_DEPTH-straddling guards in
/// `string_literal_escapes_test.rs`. (A third, DELIBERATELY divergent
/// string scanner exists: `completions::tokenize_bql`, a heuristic
/// completion-context tokenizer that only understands double quotes —
/// see its doc comment for the divergence rationale.)
///
/// A run of unary `-` counts toward the same depth, as each sign nests the
/// expression after it one level: the grammar caps a run on its own, but
/// 128 signs before each of 20 brackets would nest 2,580 levels and overflow
/// the parse thread's stack (#2830 review). The scan cannot tell a binary
/// `-` from a unary one, so every `-` counts: a bracket written right after
/// a `-` costs two levels, its own and the sign's. A chain that nests a
/// bracket after each binary minus, `a - (b - (c - (...)))`, therefore
/// reaches the limit at half the brackets an unsigned one would
/// (`a + (b + (...`). A run of signs followed by anything but a bracket
/// stops counting at that token, so `a - b` and `-x` cost no lasting level.
fn nesting_exceeds_limit(source: &str) -> Option<usize> {
    scan_delimiters(source).too_deep
}

/// Byte offset at which the expression tree's depth bound first exceeds
/// [`MAX_EXPR_DEPTH`], or `None` if the input stays within it. The bound is
/// counted by [`scan_delimiters`], with the same string lexing as
/// [`nesting_exceeds_limit`].
fn expression_depth_exceeds_limit(source: &str) -> Option<usize> {
    scan_delimiters(source).tree_too_deep
}

/// The error for `source` nesting too deep, by brackets ([`MAX_NESTING_DEPTH`])
/// or by operators ([`MAX_EXPR_DEPTH`]), at whichever limit it passes first.
fn nesting_error(source: &str) -> Option<ParseError> {
    let brackets = nesting_exceeds_limit(source).map(|at| (at, MAX_NESTING_DEPTH));
    let operators = expression_depth_exceeds_limit(source).map(|at| (at, MAX_EXPR_DEPTH));
    let (offset, limit) = match (brackets, operators) {
        (Some(b), Some(o)) => b.min(o),
        (b, o) => b.or(o)?,
    };
    Some(ParseError::new(
        ParseErrorKind::SyntaxError(format!(
            "expression nesting too deep (exceeds maximum of {limit})"
        )),
        offset,
    ))
}

/// Maximum depth of the expression tree a query may build, as bounded by
/// [`scan_delimiters`]: every operator on the way from the root to the
/// deepest operand counts one level, and every bracket [`BRACKET_WEIGHT`].
///
/// [`MAX_NESTING_DEPTH`] bounds the brackets, which is what the recursive
/// grammar descends into. An operator chain does not recurse in the grammar
/// (`foldl` builds it in a loop), but it builds a left-deep tree:
/// `a AND b AND c` is `(a AND b) AND c`, so a chain of N operators is N levels
/// deep, and so are N stacked `NOT`s. Everything that walks the tree after the
/// parse (planning, evaluation, header naming, `Display`, `Drop`) recurses one
/// frame per level, so a chain of some thousands of terms overflowed the
/// stack.
///
/// The bound is counted, not measured on the tree: [`scan_delimiters`] reads
/// the operator tokens and refuses the query before any tree is built, so a
/// refused tree never exists to be walked or dropped. The count is an upper
/// bound of the real depth, not the depth itself (a comparison and the `OR`
/// joining it to the next each count, though they are siblings, not nested),
/// so a query reaches the limit with fewer terms than the limit:
/// `x ~ 'a' OR x ~ 'b' OR ...` counts two per term and fits about 360 terms.
/// Real queries, generated ones included, chain far fewer.
///
/// Why 720: optimized builds were run with both limits lifted, and each
/// shape's length was bisected to the first that ran out of stack. The
/// costliest operator shapes are a chain in an aggregate query
/// (`SELECT account, sum(number) + 1 + ... GROUP BY account`, and the same
/// chain in `ORDER BY` or joining `sum(...) > 0` with `AND`) and an
/// attribute chain (`entry.meta.meta...`):
///
/// | runtime (stack)                        | aggregate chain | attribute chain | brackets | subqueries |
/// |----------------------------------------|-----------------|-----------------|----------|------------|
/// | wasm32-wasip2 component (512 KiB)      | 1,555           | 1,480           | 127      | 412        |
/// | wasm32 in Node, main thread (1 MiB)    | 1,555           | 3,437           | 424      | 741        |
/// | wasm32 in Node, worker thread          | 1,555           | 3,437           | 1,687    | 741        |
/// | native x86-64, 2 MiB thread            | 1,650           | 3,727           | 3,727    | 625        |
///
/// So 720 levels leave at least half of every stack free (1,480 / 720 is
/// 2.06), and [`MAX_NESTING_DEPTH`] does the same for brackets (127 / 60).
/// A bracket costs about 12 aggregate-chain levels in the component (4 KiB
/// against 340 bytes), which is [`BRACKET_WEIGHT`], so 60 brackets alone
/// fill the budget exactly. Mixed shapes cost less than the sum: a chain
/// inside 60 brackets runs out at the same length as the chain alone, as
/// the brackets' stack is taken while parsing and the chain's while
/// evaluating.
///
/// Unoptimized builds take many times the stack per level (over 11 KiB for
/// an aggregate chain), so tests that run a query at the limit give it a
/// 64 MiB thread.
///
/// Against bean-query 0.2.0: it raises Python's `RecursionError` on a chain
/// of 1,000 `+`, `*` or `NOT`, and on 200 nested parentheses, where these
/// limits give a parse error with a position. But it reads `AND` and `OR`
/// chains as one node with many operands, and runs 4,000 terms of either,
/// where rledger builds them two operands at a time and refuses one that
/// passes 720 (about 360 comparisons). That is a deliberate deviation, kept
/// until the tree holds such chains flat: a query with that many
/// alternatives can say them as one `IN (...)` list, whose elements cost no
/// depth, or one regular expression with `|` alternatives.
const MAX_EXPR_DEPTH: usize = 720;

/// What one bracket costs in [`MAX_EXPR_DEPTH`]: the stack the grammar's
/// recursion takes per bracket, in units of the costliest operator level,
/// as measured in the wasm32-wasip2 component (see [`MAX_EXPR_DEPTH`]).
const BRACKET_WEIGHT: usize = 12;

/// What [`scan_delimiters`] finds: where nesting first passes the limit, and
/// the brackets and quotes still open at the end, by offset.
struct DelimiterScan {
    /// Where bracket (and sign) nesting first passes [`MAX_NESTING_DEPTH`].
    too_deep: Option<usize>,
    /// Where the expression tree's depth bound first passes
    /// [`MAX_EXPR_DEPTH`].
    tree_too_deep: Option<usize>,
    unclosed: Vec<(usize, char)>,
}

/// One bracket level of the expression-depth bound in [`scan_delimiters`].
///
/// The level's current comma-separated item (an argument, a set element, a
/// target) has `ops` operators so far and holds closed brackets reaching at
/// most `child` deep, so its tree is at most `ops + child` deep: an operand
/// reached through the operators is either an atom or one of those brackets.
/// Items are siblings, so the level is as deep as its deepest item, kept in
/// `deepest` once the item is closed by a `,`.
#[derive(Default)]
struct DepthLevel {
    ops: usize,
    child: usize,
    deepest: usize,
}

impl DepthLevel {
    const fn item(&self) -> usize {
        self.ops + self.child
    }
}

/// The words that build an operator node: `AND`, `OR`, `NOT`, `IN`, `IS`
/// (`IS NULL`) and `BETWEEN`.
fn is_operator_word(word: &str) -> bool {
    ["AND", "OR", "NOT", "IN", "IS", "BETWEEN"]
        .iter()
        .any(|w| word.eq_ignore_ascii_case(w))
}

/// One pass over `source`'s brackets, quotes, sign runs and operators; see
/// [`nesting_exceeds_limit`] for the lexing rules it shares with the grammar,
/// and [`MAX_EXPR_DEPTH`] for the expression-depth bound.
///
/// The depth bound is kept along the open path: each enclosing level's
/// operators so far, [`BRACKET_WEIGHT`] per open bracket, and the current
/// item's operators and deepest closed bracket. Every operator token counts,
/// whatever it binds:
/// `+ - * / % = != < <= > >= ~ !~ . [` and the words in [`is_operator_word`].
/// Counting too many is safe (`NOT IN` builds one node from two words, a `*`
/// may be `count(*)`, a date's `-` is no operator); counting too few is not,
/// so the one token passed over is a decimal number's `.`, which the grammar
/// reads inside the literal. A `,` starts a new sibling item, so a long
/// `IN (...)` list, argument list or target list costs no depth.
fn scan_delimiters(source: &str) -> DelimiterScan {
    // Each open bracket's offset and the depth it added: itself plus the
    // signs pending before it.
    let mut open: Vec<(usize, usize)> = Vec::new();
    let mut depth: usize = 0;
    let mut signs: usize = 0;
    let mut too_deep = None;
    let mut unclosed_quote = None;
    // The expression-depth bound: the root level and one per open bracket,
    // and `path`, the bound along the open path.
    let mut levels = vec![DepthLevel::default()];
    let mut path: usize = 0;
    let mut tree_too_deep = None;
    // The word (identifier, keyword or number) being read, by its start, and
    // whether it is a number that may still take a decimal point.
    let mut word: Option<usize> = None;
    let mut number_before_dot = false;
    // Set by a decimal point, so the digits after it stay in the number.
    let mut after_decimal_point = false;
    let mut prev = ' ';
    let mut chars = source.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if c.is_alphanumeric() || c == '_' {
            if word.is_none() {
                word = Some(i);
                number_before_dot = c.is_ascii_digit() && !after_decimal_point;
            }
            after_decimal_point = false;
            signs = 0;
            prev = c;
            continue;
        }
        let ended_number = word.is_some() && number_before_dot;
        if let Some(start) = word.take()
            && is_operator_word(&source[start..i])
        {
            levels.last_mut().expect("root level").ops += 1;
            path += 1;
            if path > MAX_EXPR_DEPTH {
                tree_too_deep.get_or_insert(start);
            }
        }
        number_before_dot = false;
        after_decimal_point = false;
        let mut operator = false;
        match c {
            '"' | '\'' => {
                signs = 0;
                // Consume the string body so its parens don't count.
                let mut closed = false;
                while let Some((_, sc)) = chars.next() {
                    if sc == c {
                        // `''` continues a single-quoted string.
                        if c == '\'' && chars.peek().is_some_and(|&(_, n)| n == '\'') {
                            chars.next();
                            continue;
                        }
                        closed = true;
                        break;
                    }
                }
                if !closed {
                    unclosed_quote = Some((i, c));
                }
            }
            '(' => {
                let added = 1 + signs;
                signs = 0;
                depth += added;
                open.push((i, added));
                if depth > MAX_NESTING_DEPTH {
                    too_deep.get_or_insert(i);
                }
                // The new bracket is entered instead of the item's closed
                // ones, so they leave the path while it is open.
                path = path - levels.last().expect("root level").child + BRACKET_WEIGHT;
                levels.push(DepthLevel::default());
            }
            ')' => {
                signs = 0;
                if let Some((_, added)) = open.pop() {
                    depth -= added;
                }
                if levels.len() > 1 {
                    let inner = levels.pop().expect("an open bracket");
                    let reached = inner.deepest.max(inner.item());
                    let outer = levels.last_mut().expect("root level");
                    path = path - inner.item() - BRACKET_WEIGHT + outer.child;
                    let child = outer.child.max(BRACKET_WEIGHT + reached);
                    path += child - outer.child;
                    outer.child = child;
                }
            }
            ',' => {
                signs = 0;
                let level = levels.last_mut().expect("root level");
                level.deepest = level.deepest.max(level.item());
                path -= level.item();
                level.ops = 0;
                level.child = 0;
            }
            '-' => {
                signs += 1;
                if depth + signs > MAX_NESTING_DEPTH {
                    too_deep.get_or_insert(i);
                }
                operator = true;
            }
            // `<=`, `>=`, `!=` and `!~` are one operator each.
            '=' | '~' => {
                signs = 0;
                operator = !matches!(prev, '<' | '>' | '!');
            }
            // A number's decimal point (`1.5`, `5.`) is part of the literal.
            '.' if ended_number => {
                signs = 0;
                after_decimal_point = true;
            }
            '+' | '*' | '/' | '%' | '<' | '>' | '!' | '.' | '[' => {
                signs = 0;
                operator = true;
            }
            c if c.is_whitespace() => {}
            _ => signs = 0,
        }
        if operator {
            levels.last_mut().expect("root level").ops += 1;
            path += 1;
        }
        if path > MAX_EXPR_DEPTH {
            tree_too_deep.get_or_insert(i);
        }
        prev = c;
    }
    let mut unclosed: Vec<(usize, char)> = open.into_iter().map(|(i, _)| (i, '(')).collect();
    unclosed.extend(unclosed_quote);
    DelimiterScan {
        too_deep,
        tree_too_deep,
        unclosed,
    }
}

/// `source` with every `/* ... */` comment outside a string literal replaced
/// by spaces, newlines kept, so every byte offset (and so every error
/// position) is unchanged. Borrowed when there is no comment.
///
/// These are beanquery's comments (`@@comments` in its `bql.ebnf`): a
/// comment ends at the first `*/` and does not nest, may span lines, and
/// separates tokens as whitespace does. Inside a string it is part of the
/// string. String lexing here MUST agree with `string_literal`, as
/// `nesting_exceeds_limit`'s does: backslash is an ordinary byte, and `''`
/// continues a single-quoted string.
///
/// beanquery 0.2 has no `--` comment: it reads `3--2` as `3 - -2`, which is
/// 5, so treating `--` as a comment would change what such a query means.
/// Its other comment rule, `@@eol_comments :: /\;[^\n]*?$/`, is anchored
/// to the end of the input (no multiline flag), so it only lets anything
/// follow a final `;` on the last line: `SELECT 1;2` runs `SELECT 1` and
/// drops the `2` without a word. rledger rejects text after the `;` instead
/// of silently dropping it (#2403).
///
/// # Errors
///
/// A `/*` with no closing `*/`, at the `/*`'s offset, as beanquery rejects
/// it.
pub fn strip_comments(source: &str) -> Result<std::borrow::Cow<'_, str>, ParseError> {
    let bytes = source.as_bytes();
    let mut out: Option<Vec<u8>> = None;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            quote @ (b'"' | b'\'') => {
                // Skip the string body; an unterminated string is the
                // grammar's to reject.
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == quote {
                        if quote == b'\'' && bytes.get(i + 1) == Some(&b'\'') {
                            i += 2;
                            continue;
                        }
                        break;
                    }
                    i += 1;
                }
                i += 1;
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let start = i;
                let Some(len) = source[start + 2..].find("*/") else {
                    return Err(ParseError::new(
                        ParseErrorKind::SyntaxError("unterminated comment: no closing */".into()),
                        start,
                    ));
                };
                let end = start + 2 + len + 2;
                let buf = out.get_or_insert_with(|| bytes.to_vec());
                for b in &mut buf[start..end] {
                    if *b != b'\n' {
                        *b = b' ';
                    }
                }
                i = end;
            }
            _ => i += 1,
        }
    }
    Ok(match out {
        // Only whole comments were replaced, each byte by an ASCII space, so
        // the rest is the input's own UTF-8 and every char boundary stays put.
        Some(buf) => std::borrow::Cow::Owned(
            String::from_utf8(buf).expect("blanking whole comments keeps UTF-8 valid"),
        ),
        None => std::borrow::Cow::Borrowed(source),
    })
}

/// Parse a BQL query string.
///
/// `/* ... */` comments are skipped as whitespace (see [`strip_comments`]).
///
/// # Errors
///
/// Returns a `ParseError` if the query string is malformed, if a comment is
/// not closed, or if parenthesis nesting or an operator chain exceeds the
/// internal nesting limits (rejected up front to bound parse time and stack
/// depth).
pub fn parse(source: &str) -> Result<Query, ParseError> {
    let stripped = strip_comments(source)?;
    let source = stripped.as_ref();
    if let Some(error) = nesting_error(source) {
        return Err(error);
    }

    // Run the recursive descent on a thread with an explicit, generous
    // stack: the caller's stack budget is unknown (2 MiB on cargo-test
    // and rayon/tokio workers) and grammar frame sizes drift across
    // toolchains — see the note on `MAX_NESTING_DEPTH`. Scoped so
    // `source` can be borrowed; the join panics only if the parse thread
    // panicked, which propagates the panic as before.
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name("bql-parse".to_string())
                .stack_size(PARSE_STACK_SIZE)
                .spawn_scoped(scope, || parse_on_current_stack(source))
                .expect("spawn bql-parse thread")
                .join()
                .expect("bql-parse thread panicked")
        })
    }
    #[cfg(target_arch = "wasm32")]
    {
        parse_on_current_stack(source)
    }
}

/// The recursive grammar proper — must only be called with a known-adequate
/// stack (the dedicated thread in [`parse`], or wasm's engine stack).
fn parse_on_current_stack(source: &str) -> Result<Query, ParseError> {
    let (result, errs) = query_parser()
        .then_ignore(ws())
        .then_ignore(end())
        .parse(source)
        .into_output_errors();

    // An output is not success on its own: an error emitted by `validate`
    // leaves the output in place. Were errors ignored whenever an output
    // exists, a query the grammar refused (a FROM modifier given twice,
    // #2407) would run as if nothing were wrong.
    let parsed = result.is_some();
    if let Some(query) = result
        && errs.is_empty()
    {
        Ok(query)
    } else {
        // When every statement fails, the error reported is the last
        // alternative's `kw` refusal at the statement keyword (`expected
        // keyword 'PRINT'` over `SELECT`), not the one the named statement
        // failed with further in, so ``SELECT `payee` `` read as an error in
        // `SELECT` at position 0 (#2830). Ask the statement the keyword names
        // for its own error instead.
        let narrowed;
        let errs = if !parsed
            && errs
                .first()
                .is_some_and(|e| e.span().start == source.len() - source.trim_start().len())
        {
            narrowed = statement_errors(source);
            if narrowed.is_empty() { errs } else { narrowed }
        } else {
            errs
        };
        // A bracket or quote never closed is what the parser trips over at
        // its opener (`SELECT (1` read as "found '('"), so name the missing
        // closer at the end, where it belongs.
        if !parsed
            && let Some(first) = errs.first()
            && let Some(&(opened, opener)) = scan_delimiters(source)
                .unclosed
                .iter()
                .find(|(at, _)| *at == first.span().start)
        {
            let closer = if opener == '(' { ')' } else { opener };
            return Err(ParseError::new(
                ParseErrorKind::SyntaxError(format!(
                    "expected '{closer}' to close the '{opener}' at position {opened}"
                )),
                source.len(),
            ));
        }
        let err = errs.first().map(|e| {
            let start = e.span().start;
            let kind = if parsed {
                // The query parsed and a rule then refused it (`validate`), so
                // this is that rule's own message ("a FROM modifier ... is
                // given twice"), not a stray token: report it as written. The
                // token-naming below is for parses that FAILED, whose custom
                // errors are `kw`'s "expected keyword" and must not win.
                ParseErrorKind::SyntaxError(e.to_string())
            } else if is_operand_refusal(e) {
                // Emitted by an operand that then parsed on, so it is no
                // stray token either, though the query failed further in.
                ParseErrorKind::SyntaxError(e.to_string())
            } else if e.found().is_some() {
                // chumsky found a concrete unexpected token: keep its rich
                // message ("expected keyword …", "invalid number", …).
                ParseErrorKind::SyntaxError(e.to_string())
            } else if start >= source.len() {
                // `found() == None` at/past the end is a genuine premature EOF.
                ParseErrorKind::UnexpectedEof
            } else if let Some(rest) = source.get(start..) {
                // `found() == None` mid-input is the `end()` combinator
                // rejecting leftover tokens after a valid prefix. The span
                // points at the real token; name it instead of mislabeling it
                // "unexpected end of input".
                let token = rest.split_whitespace().next().unwrap_or(rest);
                ParseErrorKind::SyntaxError(format!("unexpected token '{token}'"))
            } else {
                ParseErrorKind::SyntaxError(e.to_string())
            };
            ParseError::new(kind, start)
        });
        Err(err.unwrap_or_else(|| ParseError::new(ParseErrorKind::UnexpectedEof, 0)))
    }
}

/// The errors of the one statement parser `source`'s first keyword names,
/// run as [`query_parser`] runs it, or none when the first word names no
/// statement. See the narrowing in [`parse_on_current_stack`].
fn statement_errors(source: &str) -> Vec<Rich<'_, char>> {
    fn run<'a, P>(statement: P, source: &'a str) -> Vec<Rich<'a, char>>
    where
        P: Parser<'a, ParserInput<'a>, (), ParserExtra<'a>>,
    {
        ws().ignore_then(statement)
            .then_ignore(ws())
            .then_ignore(just(';').or_not())
            .then_ignore(ws())
            .then_ignore(end())
            .parse(source)
            .into_errors()
    }
    let keyword = source
        .trim_start()
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .unwrap_or("")
        .to_ascii_uppercase();
    match keyword.as_str() {
        "SELECT" => run(select_query().ignored(), source),
        "CREATE" => run(create_table_stmt().ignored(), source),
        "INSERT" => run(insert_stmt().ignored(), source),
        "JOURNAL" => run(journal_query().ignored(), source),
        "BALANCES" => run(balances_query().ignored(), source),
        "PRINT" => run(print_query().ignored(), source),
        _ => Vec::new(),
    }
}

/// Parse whitespace (spaces, tabs, newlines).
fn ws<'a>() -> impl Parser<'a, ParserInput<'a>, (), ParserExtra<'a>> + Clone {
    one_of(" \t\r\n").repeated().ignored()
}

/// Parse required whitespace.
fn ws1<'a>() -> impl Parser<'a, ParserInput<'a>, (), ParserExtra<'a>> + Clone {
    one_of(" \t\r\n").repeated().at_least(1).ignored()
}

/// Case-insensitive keyword parser.
fn kw<'a>(keyword: &'static str) -> impl Parser<'a, ParserInput<'a>, (), ParserExtra<'a>> + Clone {
    text::ident().try_map(move |s: &str, span| {
        if s.eq_ignore_ascii_case(keyword) {
            Ok(())
        } else {
            Err(Rich::custom(span, format!("expected keyword '{keyword}'")))
        }
    })
}

/// Parse digits.
fn digits<'a>() -> impl Parser<'a, ParserInput<'a>, &'a str, ParserExtra<'a>> + Clone {
    one_of("0123456789").repeated().at_least(1).to_slice()
}

/// Parse the main query.
fn query_parser<'a>() -> impl Parser<'a, ParserInput<'a>, Query, ParserExtra<'a>> {
    ws().ignore_then(choice((
        create_table_stmt().map(Query::CreateTable),
        insert_stmt().map(Query::Insert),
        select_query().map(|sq| Query::Select(Box::new(sq))),
        journal_query().map(Query::Journal),
        balances_query().map(Query::Balances),
        print_query().map(Query::Print),
    )))
    .then_ignore(ws())
    .then_ignore(just(';').or_not())
}

/// Parse a SELECT query with optional subquery support.
fn select_query<'a>() -> impl Parser<'a, ParserInput<'a>, SelectQuery, ParserExtra<'a>> {
    recursive(|select_parser| {
        // Subquery in FROM clause: FROM (SELECT ...)
        let subquery_from = ws1()
            .ignore_then(kw("FROM"))
            .ignore_then(ws1())
            .ignore_then(just('('))
            .ignore_then(ws())
            .ignore_then(select_parser)
            .then_ignore(ws())
            .then_ignore(just(')'))
            .map(|sq| Some(FromClause::from_subquery(sq)));

        // Table name FROM clause: FROM tablename (where tablename is not a keyword)
        // A table name is an identifier followed by WHERE/GROUP/ORDER/HAVING/LIMIT/PIVOT or end
        // Supports system tables like #prices, #entries
        let table_from = ws1()
            .ignore_then(kw("FROM"))
            .ignore_then(ws1())
            .ignore_then(table_identifier().try_map(|name, span| {
                // Check if this looks like a table name (uppercase convention or doesn't look like account)
                // Table names should not contain ':' which accounts have
                // System tables starting with '#' are always valid
                if !name.starts_with('#') && name.contains(':') {
                    Err(Rich::custom(
                        span,
                        "table names cannot contain ':' - this looks like an account filter expression",
                    ))
                } else if ["OPEN", "CLOSE", "CLEAR"]
                    .iter()
                    .any(|kw| name.eq_ignore_ascii_case(kw))
                {
                    // The FROM modifiers are keywords, as in beanquery's
                    // grammar. Read as a table, `FROM CLEAR` / `FROM CLOSE`
                    // failed with "table 'CLEAR' does not exist" (#2406).
                    Err(Rich::custom(span, "a FROM modifier, not a table name"))
                } else {
                    Ok(name)
                }
            }))
            .then_ignore(
                // Must be followed by WHERE, GROUP, ORDER, HAVING, LIMIT, PIVOT,
                // or the end of the query: the input's end, the `)` closing a
                // subquery, or a `;`. Without the last two, a table that ends a
                // subquery or a statement, `FROM (SELECT ... FROM #postings)`,
                // failed the lookahead and the parse backtracked to a syntax
                // error at the outer `(` (#2435).
                ws().then(choice((
                    kw("WHERE").ignored(),
                    kw("GROUP").ignored(),
                    kw("ORDER").ignored(),
                    kw("HAVING").ignored(),
                    kw("LIMIT").ignored(),
                    kw("PIVOT").ignored(),
                    just(')').ignored(),
                    just(';').ignored(),
                    end().ignored(),
                )))
                .rewind(),
            )
            .map(|name| Some(FromClause::from_table(name)));

        // Regular FROM clause
        let regular_from = from_clause().map(Some);

        kw("SELECT")
            .ignore_then(ws1())
            .ignore_then(
                kw("DISTINCT")
                    .then_ignore(ws())
                    .or_not()
                    .map(|d| d.is_some()),
            )
            .then(targets())
            .then(
                subquery_from
                    .or(table_from)
                    .or(regular_from)
                    .or_not()
                    .map(std::option::Option::flatten),
            )
            .then(where_clause().or_not())
            .then(group_by_clause().or_not())
            .then(having_clause().or_not())
            // Clause order matches bean-query (#1034): ORDER BY before
            // PIVOT BY. Pre-#1034 rledger had PIVOT BY before ORDER BY,
            // which is bean-query-incompatible — flipping the order here
            // gives upstream parity for queries that use both.
            .then(order_by_clause().or_not())
            .then(pivot_by_clause().or_not())
            .then(limit_clause().or_not())
            .map(
                |(
                    (
                        (
                            (((((distinct, targets), from), where_clause), group_by), having),
                            order_by,
                        ),
                        pivot_by,
                    ),
                    limit,
                )| {
                    SelectQuery {
                        distinct,
                        targets,
                        from,
                        where_clause,
                        group_by,
                        having,
                        pivot_by,
                        order_by,
                        limit,
                    }
                },
            )
    })
}

/// Parse FROM clause.
fn from_clause<'a>() -> impl Parser<'a, ParserInput<'a>, FromClause, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("FROM"))
        .ignore_then(ws1())
        .ignore_then(from_modifiers())
}

/// Parse target expressions.
fn targets<'a>() -> impl Parser<'a, ParserInput<'a>, Vec<Target>, ParserExtra<'a>> + Clone {
    target()
        .separated_by(ws().then(just(',')).then(ws()))
        .at_least(1)
        .collect()
}

/// Parse a single target.
///
/// A `*` target is bean-query's whole target list (`SELECT *`); rledger
/// also takes it beside other targets (`SELECT *, account`), an extension.
/// It is read here, before an expression, because `*` is no operand (see
/// `primary_expr`): a `*` that an operator, a sign, `.` or `[` follows
/// (`* * 2`, `*.x`) is not a target but a `*` used as a value, and falls
/// through to `expr` to be refused there by name (#2871).
fn target<'a>() -> impl Parser<'a, ParserInput<'a>, Target, ParserExtra<'a>> + Clone {
    // A hand-written copy of what may follow an operand in `expr`: the
    // symbols in `OPERATOR_STARTS` and these keywords. A new operator in
    // `expr` belongs here too, with its row in
    // `test_star_before_every_operator_is_named`, which pins that every
    // `BinaryOperator` gets the named error.
    let operator_follows = choice((
        ws().then(one_of(OPERATOR_STARTS)).ignored(),
        ws1()
            .then(choice((
                kw("AND"),
                kw("OR"),
                kw("IN"),
                kw("IS"),
                kw("NOT"),
                kw("BETWEEN"),
            )))
            .ignored(),
    ));
    let wildcard = just('*')
        .to(Expr::Wildcard)
        .then_ignore(operator_follows.not());
    choice((wildcard, expr()))
        .then(
            ws1()
                .ignore_then(kw("AS"))
                .ignore_then(alias_identifier())
                .or_not(),
        )
        .map(|(expr, alias)| Target { expr, alias })
}

/// Parse FROM modifiers (OPEN ON, CLOSE ON, CLEAR, filter).
fn from_modifiers<'a>() -> impl Parser<'a, ParserInput<'a>, FromClause, ParserExtra<'a>> + Clone {
    // Each modifier consumes its LEADING separator whitespace and never its
    // trailing whitespace, so the boundary space before a following clause
    // (`ORDER BY`/`GROUP BY`/`WHERE`/…) is left intact for that clause's
    // required `ws1()`. (Previously each modifier ate its trailing whitespace,
    // which starved the following clause and turned
    // `FROM CLOSE ON <date> ORDER BY …` into a syntax error.) `open_on` is
    // always first, so its leading whitespace is already consumed by `FROM ` in
    // `from_clause`.
    let open_on = kw("OPEN")
        .ignore_then(ws1())
        .ignore_then(kw("ON"))
        .ignore_then(ws1())
        .ignore_then(date_literal());

    // `CLOSE [ON] <date>`, or a bare `CLOSE`: close at the end of the ledger,
    // which truncates nothing but still books the conversions entry, as in
    // beanquery (#2406). `Some(None)` is the bare form.
    //
    // The dated form is one all-or-nothing unit: the separator, an optional
    // `ON`, then the date. Were the separator outside it, a failed `ON` would
    // leave the date unparsed, and `CLOSE 2024-03-01` read as a bare CLOSE
    // with the date as a FILTER expression: the whole ledger, silently.
    // beanquery requires `ON`; the bare-date form is accepted as the old
    // parser intended (and never managed).
    let close_on = ws().ignore_then(kw("CLOSE")).ignore_then(
        ws1()
            .ignore_then(kw("ON").then(ws1()).or_not())
            .ignore_then(date_literal())
            .map(Some)
            .or(empty().to(None)),
    );
    let clear = ws().ignore_then(kw("CLEAR"));

    // beanquery's grammar (`bql.ebnf`, `from`) puts the filter expression
    // FIRST: `FROM <expr> [OPEN ON d] [CLOSE [ON d]] [CLEAR]`, or the
    // modifiers alone. rledger parsed only the modifiers followed by the
    // filter, so `FROM year = 2024 OPEN ON 2024-02-01` was a syntax error
    // (#2407). Both orders parse now: modifiers, then the filter, then
    // modifiers again. The old order keeps working for queries written
    // against it; a modifier given on both sides of the filter is refused.
    //
    // A single sequence, not a choice between the two orders: a
    // modifiers-first alternative succeeds on `year = 2024` and leaves
    // ` OPEN ON ...` unparsed with no way back, and a filter-first one reads
    // `OPEN` as a column name.
    let modifiers = |leading_ws: bool| {
        let open = if leading_ws {
            ws1().ignore_then(open_on.clone()).boxed()
        } else {
            open_on.clone().boxed()
        };
        open.or_not()
            .then(close_on.clone().or_not())
            .then(clear.clone().or_not().map(|c| c.is_some()))
    };
    modifiers(false)
        .then(from_filter().or_not())
        .then(modifiers(true))
        // `validate`, not `try_map`: a failed `try_map` backtracks out of the
        // whole FROM clause and chumsky reports "unexpected token 'FROM'";
        // emitting here keeps the parse and reports what is actually wrong.
        .validate(
            |((((open1, close1), clear1), filter), ((open2, close2), clear2)), e, emitter| {
                if (open1.is_some() && open2.is_some())
                    || (close1.is_some() && close2.is_some())
                    || (clear1 && clear2)
                {
                    emitter.emit(Rich::custom(
                        e.span(),
                        "a FROM modifier (OPEN ON, CLOSE, CLEAR) is given twice",
                    ));
                }
                let close = close1.or(close2);
                FromClause {
                    open_on: open1.or(open2),
                    close_on: close.flatten(),
                    close: close.is_some(),
                    clear: clear1 || clear2,
                    filter,
                    subquery: None,
                    table_name: None,
                }
            },
        )
}

/// Parse FROM filter expression (predicates).
///
/// A FROM filter is a bare expression preceded by separator whitespace, but it
/// must not start with a following-clause keyword (`WHERE`/`GROUP`/`ORDER`/
/// `HAVING`/`LIMIT`/`PIVOT`) — otherwise the optional filter greedily parses
/// e.g. the `ORDER` in `FROM CLOSE ON <date> ORDER BY …` as a column reference,
/// consuming the keyword and producing a syntax error. Peek past the leading
/// whitespace; if a clause keyword follows, decline (leaving the boundary for
/// that clause).
fn from_filter<'a>() -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    let clause_keyword = choice((
        kw("WHERE").ignored(),
        kw("GROUP").ignored(),
        kw("ORDER").ignored(),
        kw("HAVING").ignored(),
        kw("LIMIT").ignored(),
        kw("PIVOT").ignored(),
    ));
    ws().ignore_then(clause_keyword.not().rewind())
        .ignore_then(expr())
}

/// Parse WHERE clause.
fn where_clause<'a>() -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("WHERE"))
        .ignore_then(ws1())
        .ignore_then(expr())
}

/// Parse GROUP BY clause.
fn group_by_clause<'a>() -> impl Parser<'a, ParserInput<'a>, Vec<Expr>, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("GROUP"))
        .ignore_then(ws1())
        .ignore_then(kw("BY"))
        .ignore_then(ws1())
        .ignore_then(
            expr()
                .separated_by(ws().then(just(',')).then(ws()))
                .at_least(1)
                .collect(),
        )
}

/// Parse HAVING clause (filter on aggregated results).
fn having_clause<'a>() -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("HAVING"))
        .ignore_then(ws1())
        .ignore_then(expr())
}

/// Parse PIVOT BY clause (pivot table transformation).
fn pivot_by_clause<'a>() -> impl Parser<'a, ParserInput<'a>, Vec<Expr>, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("PIVOT"))
        .ignore_then(ws1())
        .ignore_then(kw("BY"))
        .ignore_then(ws1())
        .ignore_then(
            expr()
                .separated_by(ws().then(just(',')).then(ws()))
                .at_least(1)
                .collect(),
        )
}

/// Parse ORDER BY clause.
fn order_by_clause<'a>() -> impl Parser<'a, ParserInput<'a>, Vec<OrderSpec>, ParserExtra<'a>> + Clone
{
    ws1()
        .ignore_then(kw("ORDER"))
        .ignore_then(ws1())
        .ignore_then(kw("BY"))
        .ignore_then(ws1())
        .ignore_then(
            order_spec()
                .separated_by(ws().then(just(',')).then(ws()))
                .at_least(1)
                .collect(),
        )
}

/// Parse a single ORDER BY spec.
fn order_spec<'a>() -> impl Parser<'a, ParserInput<'a>, OrderSpec, ParserExtra<'a>> + Clone {
    expr()
        .then(
            ws1()
                .ignore_then(choice((
                    kw("ASC").to(SortDirection::Asc),
                    kw("DESC").to(SortDirection::Desc),
                )))
                .or_not(),
        )
        .map(|(expr, dir)| OrderSpec {
            expr,
            direction: dir.unwrap_or_default(),
        })
}

/// Parse LIMIT clause.
fn limit_clause<'a>() -> impl Parser<'a, ParserInput<'a>, u64, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("LIMIT"))
        .ignore_then(ws1())
        .ignore_then(integer())
        .map(|n| n as u64)
}

/// Parse JOURNAL query.
fn journal_query<'a>() -> impl Parser<'a, ParserInput<'a>, JournalQuery, ParserExtra<'a>> + Clone {
    kw("JOURNAL")
        .ignore_then(
            // Account pattern is optional - can be JOURNAL or JOURNAL "pattern"
            ws1().ignore_then(string_literal()).or_not(),
        )
        .then(at_function().or_not())
        .then(
            ws1()
                .ignore_then(kw("FROM"))
                .ignore_then(ws1())
                .ignore_then(from_modifiers())
                .or_not(),
        )
        .map(|((account_pattern, at_function), from)| JournalQuery {
            account_pattern: account_pattern.unwrap_or_default(),
            at_function,
            from,
        })
}

/// Parse BALANCES query.
fn balances_query<'a>() -> impl Parser<'a, ParserInput<'a>, BalancesQuery, ParserExtra<'a>> + Clone
{
    // Use rewind-based lookahead so optional clauses don't consume whitespace
    // that subsequent clauses need. Without this, `BALANCES WHERE ...` fails
    // because at_function() consumes whitespace before failing on "WHERE" != "AT".
    let at_fn = ws1().then(kw("AT")).rewind().ignore_then(at_function());

    let from = ws1().then(kw("FROM")).rewind().ignore_then(
        ws1()
            .ignore_then(kw("FROM"))
            .ignore_then(ws1())
            .ignore_then(from_modifiers()),
    );

    kw("BALANCES")
        .ignore_then(at_fn.or_not())
        .then(from.or_not())
        .then(where_clause().or_not())
        .map(|((at_function, from), where_clause)| BalancesQuery {
            at_function,
            from,
            where_clause,
        })
}

/// Parse PRINT query.
fn print_query<'a>() -> impl Parser<'a, ParserInput<'a>, PrintQuery, ParserExtra<'a>> + Clone {
    kw("PRINT")
        .ignore_then(
            ws1()
                .ignore_then(kw("FROM"))
                .ignore_then(ws1())
                .ignore_then(from_modifiers())
                .or_not(),
        )
        .map(|from| PrintQuery { from })
}

/// Parse CREATE TABLE statement.
fn create_table_stmt<'a>() -> impl Parser<'a, ParserInput<'a>, CreateTableStmt, ParserExtra<'a>> {
    // CREATE TABLE name (col1, col2, ...) or CREATE TABLE name AS SELECT ...
    let column_def = identifier()
        .then(ws().ignore_then(identifier()).or_not())
        .map(|(name, type_hint)| ColumnDef { name, type_hint });

    let column_list = just('(')
        .ignore_then(ws())
        .ignore_then(
            column_def
                .separated_by(ws().ignore_then(just(',')).then_ignore(ws()))
                .collect::<Vec<_>>(),
        )
        .then_ignore(ws())
        .then_ignore(just(')'));

    let as_select = ws1()
        .ignore_then(kw("AS"))
        .ignore_then(ws1())
        .ignore_then(select_query())
        .map(Box::new);

    kw("CREATE")
        .ignore_then(ws1())
        .ignore_then(kw("TABLE"))
        .ignore_then(ws1())
        .ignore_then(identifier())
        .then(ws().ignore_then(column_list).or_not())
        .then(as_select.or_not())
        .map(|((table_name, columns), as_select)| CreateTableStmt {
            table_name,
            columns: columns.unwrap_or_default(),
            as_select,
        })
}

/// Parse INSERT statement.
fn insert_stmt<'a>() -> impl Parser<'a, ParserInput<'a>, InsertStmt, ParserExtra<'a>> {
    // Column list: (col1, col2, ...)
    let column_list = just('(')
        .ignore_then(ws())
        .ignore_then(
            identifier()
                .separated_by(ws().ignore_then(just(',')).then_ignore(ws()))
                .collect::<Vec<_>>(),
        )
        .then_ignore(ws())
        .then_ignore(just(')'));

    // VALUES clause: VALUES (v1, v2), (v3, v4), ...
    let value_row = just('(')
        .ignore_then(ws())
        .ignore_then(
            expr()
                .separated_by(ws().ignore_then(just(',')).then_ignore(ws()))
                .collect::<Vec<_>>(),
        )
        .then_ignore(ws())
        .then_ignore(just(')'));

    let values_source = kw("VALUES")
        .ignore_then(ws())
        .ignore_then(
            value_row
                .separated_by(ws().ignore_then(just(',')).then_ignore(ws()))
                .collect::<Vec<_>>(),
        )
        .map(InsertSource::Values);

    // SELECT as source
    let select_source = select_query().map(|sq| InsertSource::Select(Box::new(sq)));

    let source = choice((values_source, select_source));

    kw("INSERT")
        .ignore_then(ws1())
        .ignore_then(kw("INTO"))
        .ignore_then(ws1())
        .ignore_then(identifier())
        .then(ws().ignore_then(column_list).or_not())
        .then_ignore(ws())
        .then(source)
        .map(|((table_name, columns), source)| InsertStmt {
            table_name,
            columns,
            source,
        })
}

/// Parse AT function (e.g., AT cost, AT units).
fn at_function<'a>() -> impl Parser<'a, ParserInput<'a>, String, ParserExtra<'a>> + Clone {
    ws1()
        .ignore_then(kw("AT"))
        .ignore_then(ws1())
        // As written: the mode is matched case-insensitively (`AtMode`).
        .ignore_then(text::ident().map(ToString::to_string))
}

/// Parse an expression (with precedence climbing).
#[allow(clippy::large_stack_frames)]
fn expr<'a>() -> Boxed<'a, 'a, ParserInput<'a>, Expr, ParserExtra<'a>> {
    recursive(|expr| {
        // Postfix attribute/subscript access binds tighter than any
        // operator (upstream bql.ebnf: `primary = attribute | subscript |
        // atom`, both left-recursive on primary — here a postfix fold so
        // `entry.meta['key']` and `a.b.c` chain, #1796). Number literals
        // are consumed whole by `literal()` first, so `1.5` never reaches
        // the attribute dot.
        enum Postfix {
            Attr(String),
            Sub(String),
        }
        let postfix = choice((
            // Whitespace is allowed on BOTH sides of the dot — upstream's
            // tatsu grammar skips whitespace between tokens, so
            // `entry . meta` parses there (#1800 review).
            ws().ignore_then(just('.'))
                .ignore_then(ws())
                .ignore_then(identifier())
                .map(Postfix::Attr),
            ws().ignore_then(just('['))
                .ignore_then(ws())
                .ignore_then(string_literal())
                .then_ignore(ws())
                .then_ignore(just(']'))
                .map(Postfix::Sub),
        ));
        let atom = primary_expr(expr.clone()).boxed();
        let primary = atom
            .clone()
            .foldl(postfix.repeated(), |operand, p| match p {
                Postfix::Attr(name) => Expr::Attribute {
                    operand: Box::new(operand),
                    name,
                },
                Postfix::Sub(key) => Expr::Subscript {
                    operand: Box::new(operand),
                    key,
                },
            })
            .boxed();

        // Unary signs as beanquery's grammar has them (#2830): `-` stacks
        // (`---6` is -6, `-- 6` is 6) and may be followed by a `+`, but a `+`
        // (`uplus: '+' atom`) takes a bare atom only, so `-+6` is -6 while
        // `++6`, `+-6`, `+(1)` and `+x.y` are syntax errors there and here,
        // as is any sign before `*` (the `*` atom in `primary_expr` refuses
        // it).
        // A run of `-` is bounded by the nesting limit, and
        // `nesting_exceeds_limit` counts it toward the same depth as the
        // brackets around it, so signs and brackets cannot multiply into a
        // stack overflow.
        let plus_atom = just('+')
            .ignore_then(ws())
            // Not a bracket and not a sign: `-6` reads as a literal here, but
            // bean-query's atom has no sign, so `+-6` is refused there.
            // bean-query's atom does include a list constant, so it takes
            // `+(1, 2)` and `'a' IN +('a', 'b')`; rledger has no list
            // constant outside `IN` (`SELECT (1, 2)` is refused too), so every
            // `+(` is refused here, a known gap.
            //
            // The check comes first, not as `atom.and_is(..)`: `and_is`
            // rewinds past the atom, and with it the error the `*` atom
            // emits, so `SELECT +*` parsed.
            .ignore_then(choice((
                one_of("(-+").not().ignore_then(atom.clone()),
                // A sign after the `+` (`++6`, `+-6`, `+-*`) is refused at
                // that sign by name, and the signs and operand after it are
                // read on so that the refusal is the error kept. Read as a
                // run, not by recursion, so it adds no nesting.
                one_of("-+")
                    .then(ws())
                    .repeated()
                    .at_least(1)
                    .at_most(MAX_NESTING_DEPTH)
                    .validate(|(), e, emitter| {
                        emitter.emit(Rich::custom(
                            e.span(),
                            SIGN_AFTER_PLUS,
                        ));
                    })
                    .ignore_then(primary.clone()),
            )));
        let operand = choice((plus_atom, primary.clone()));
        let unary = just('-')
            .then_ignore(ws())
            .repeated()
            .at_most(MAX_NESTING_DEPTH)
            .count()
            .then(operand)
            .map(|(negations, e)| {
                (0..negations).fold(e, |acc, _| Expr::unary(UnaryOperator::Neg, acc))
            })
            .boxed();

        // Multiplicative: * / %
        //
        // Every operator here and below (and the postfix `.` and `[`
        // above) is copied by hand into `OPERATOR_STARTS` and `target`'s
        // `operator_follows`, so a `*` before it gets the named error (#2880).
        // A new operator goes there too.
        let multiplicative = unary
            .clone()
            .foldl(
                ws().ignore_then(choice((
                    just('*').to(BinaryOperator::Mul),
                    just('/').to(BinaryOperator::Div),
                    just('%').to(BinaryOperator::Mod),
                )))
                .then_ignore(ws())
                .then(unary)
                .repeated(),
                |left, (op, right)| Expr::binary(left, op, right),
            )
            .boxed();

        // Additive: + -
        let additive = multiplicative
            .clone()
            .foldl(
                ws().ignore_then(choice((
                    just('+').to(BinaryOperator::Add),
                    just('-').to(BinaryOperator::Sub),
                )))
                .then_ignore(ws())
                .then(multiplicative)
                .repeated(),
                |left, (op, right)| Expr::binary(left, op, right),
            )
            .boxed();

        // Comparison: = != < <= > >= ~ !~ IN NOT IN BETWEEN IS NULL
        let comparison = additive
            .clone()
            .then(
                choice((
                    // BETWEEN ... AND
                    ws1()
                        .ignore_then(kw("BETWEEN"))
                        .ignore_then(ws1())
                        .ignore_then(additive.clone())
                        .then_ignore(ws1())
                        .then_ignore(kw("AND"))
                        .then_ignore(ws1())
                        .then(additive.clone())
                        .map(|(low, high)| ComparisonSuffix::Between(low, high)),
                    // NOT IN - try set literal first, then fall back to expression
                    ws1()
                        .ignore_then(kw("NOT"))
                        .ignore_then(ws1())
                        .ignore_then(kw("IN"))
                        .ignore_then(ws())
                        .ignore_then(choice((
                            set_literal(expr.clone()),
                            not_a_set().ignore_then(additive.clone()),
                        )))
                        .map(ComparisonSuffix::NotIn),
                    // IN - try set literal first, then fall back to expression
                    ws1()
                        .ignore_then(kw("IN"))
                        .ignore_then(ws())
                        .ignore_then(choice((
                            set_literal(expr.clone()),
                            not_a_set().ignore_then(additive.clone()),
                        )))
                        .map(ComparisonSuffix::In),
                    // Regular comparison operators
                    ws()
                        .ignore_then(comparison_op())
                        .then_ignore(ws())
                        .then(additive)
                        .map(|(op, right)| ComparisonSuffix::Binary(op, right)),
                ))
                .or_not(),
            )
            .map(|(left, suffix)| match suffix {
                Some(ComparisonSuffix::Between(low, high)) => Expr::between(left, low, high),
                Some(ComparisonSuffix::Binary(op, right)) => Expr::binary(left, op, right),
                Some(ComparisonSuffix::In(right)) => Expr::binary(left, BinaryOperator::In, right),
                Some(ComparisonSuffix::NotIn(right)) => {
                    Expr::binary(left, BinaryOperator::NotIn, right)
                }
                None => left,
            })
            // IS NULL / IS NOT NULL (postfix)
            .then(
                ws1()
                    .ignore_then(kw("IS"))
                    .ignore_then(ws1())
                    .ignore_then(choice((
                        kw("NOT")
                            .ignore_then(ws1())
                            .ignore_then(kw("NULL"))
                            .to(UnaryOperator::IsNotNull),
                        kw("NULL").to(UnaryOperator::IsNull),
                    )))
                    .or_not(),
            )
            .map(|(expr, is_null)| {
                if let Some(op) = is_null {
                    Expr::unary(op, expr)
                } else {
                    expr
                }
            })
            .boxed();

        // NOT
        let not_expr = kw("NOT")
            .ignore_then(ws1())
            .repeated()
            .collect::<Vec<_>>()
            .then(comparison)
            .map(|(nots, e)| {
                nots.into_iter()
                    .fold(e, |acc, ()| Expr::unary(UnaryOperator::Not, acc))
            })
            .boxed();

        // AND
        let and_expr = not_expr
            .clone()
            .foldl(
                ws1()
                    .ignore_then(kw("AND"))
                    .ignore_then(ws1())
                    .ignore_then(not_expr)
                    .repeated(),
                |left, right| Expr::binary(left, BinaryOperator::And, right),
            )
            .boxed();

        // OR (lowest precedence)
        and_expr.clone().foldl(
            ws1()
                .ignore_then(kw("OR"))
                .ignore_then(ws1())
                .ignore_then(and_expr)
                .repeated(),
            |left, right| Expr::binary(left, BinaryOperator::Or, right),
        )
    })
    .boxed()
}

/// Parse comparison operators (excluding IN/NOT IN which are handled specially).
fn comparison_op<'a>() -> impl Parser<'a, ParserInput<'a>, BinaryOperator, ParserExtra<'a>> + Clone
{
    choice((
        // Multi-char operators first
        just("!=").to(BinaryOperator::Ne),
        just("!~").to(BinaryOperator::NotRegex),
        just("<=").to(BinaryOperator::Le),
        just(">=").to(BinaryOperator::Ge),
        // Single-char operators
        just('=').to(BinaryOperator::Eq),
        just('<').to(BinaryOperator::Lt),
        just('>').to(BinaryOperator::Gt),
        just('~').to(BinaryOperator::Regex),
    ))
}

/// The guard on the expression an `IN` falls back to when [`set_literal`]
/// fails: it refuses a bracket that [`bracket_holds_a_comma`], so that
/// bracket is parsed once, as a set, and not again as `( expr )`.
///
/// That second parse could never succeed: a parenthesized expression needs
/// its `)` right after the expression, and this bracket has a `,` at its own
/// level first. But when the set failed (a syntax error in its first
/// element), the retry parsed the bracket all over again, so a nest of
/// such sets, `1 IN (1 IN (1 +, 2), 2)`, took time doubling with its depth.
/// What a query means, and the error a refused one gets, are unchanged.
fn not_a_set<'a>() -> impl Parser<'a, ParserInput<'a>, (), ParserExtra<'a>> + Clone {
    custom(|inp| {
        let before = inp.cursor();
        let rest: &str = inp.slice_from(&before..);
        if bracket_holds_a_comma(rest) {
            Err(Rich::custom(
                inp.span_since(&before),
                "a bracket with a ',' after its first element is a set",
            ))
        } else {
            Ok(())
        }
    })
}

/// Whether `source` opens with a `(` whose bracket holds a `,` at its own
/// level, before the `)` that closes it: the `,` a set literal needs after
/// its first element (see [`set_literal`]).
///
/// A first element is an expression, whose brackets (`(`, and `[` of a
/// subscript) are balanced and whose commas are all inside them, so the
/// first `,` at the bracket's own level is the one after it. Strings are
/// skipped so a `,` or bracket in one does not count: lexed as
/// [`string_literal`] reads them, as [`nesting_exceeds_limit`] describes
/// (backslash is an ordinary byte, `''` continues a single-quoted string).
/// Reads only up to the closing `)`, so a query's `IN` brackets are each
/// read twice (by [`set_literal`] and [`not_a_set`]) per nesting level
/// around them, of which there are at most [`MAX_NESTING_DEPTH`].
fn bracket_holds_a_comma(source: &str) -> bool {
    let bytes = source.as_bytes();
    if bytes.first() != Some(&b'(') {
        return false;
    }
    let mut depth = 0usize;
    let mut i = 1;
    while let Some(&b) = bytes.get(i) {
        match b {
            quote @ (b'"' | b'\'') => {
                i += 1;
                loop {
                    match bytes.get(i) {
                        None => return false,
                        Some(&c) if c == quote => {
                            if quote == b'\'' && bytes.get(i + 1) == Some(&b'\'') {
                                i += 2;
                                continue;
                            }
                            break;
                        }
                        Some(_) => i += 1,
                    }
                }
            }
            b'(' | b'[' => depth += 1,
            b')' | b']' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
            }
            b',' if depth == 0 => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

/// Parse a set literal for IN operator, e.g., `('EUR', 'USD')`.
///
/// To distinguish from parenthesized expressions like `IN (tags)`, set literals
/// require either:
/// - Two or more comma-separated elements: `('EUR', 'USD')`
/// - A single element with trailing comma: `('EUR',)`
///
/// This ensures `IN (tags)` is parsed as `IN <parenthesized-column>` rather than
/// `IN <single-element-set>`.
///
/// The set is tried only when [`bracket_holds_a_comma`] finds a `,` at the
/// bracket's own level, which a set needs after its first element. Without
/// that check, a bracket with one element was parsed twice: in full here,
/// failing at the missing `,`, then again as the parenthesized expression
/// the `IN` falls back to. Nested, that doubled at every level, so
/// `1 IN (1 IN (1 IN (...)))` took time exponential in its depth. With it,
/// a bracket with no such `,` is parsed once, and the queries accepted, and
/// what they mean, are unchanged: a set still needs that `,`, and the check
/// finds every `,` that can follow a first element.
fn set_literal<'a>(
    expr: impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone + 'a,
) -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    custom(|inp| {
        let before = inp.cursor();
        let rest: &str = inp.slice_from(&before..);
        if bracket_holds_a_comma(rest) {
            Ok(())
        } else {
            Err(Rich::custom(
                inp.span_since(&before),
                "a set needs a ',' after its first element",
            ))
        }
    })
    .ignore_then(just('('))
    .ignore_then(ws())
    .ignore_then(
        // Parse first element
        expr.clone()
            .then(
                // Then require either:
                // - comma + more elements (with optional trailing comma)
                // - trailing comma (for single-element sets)
                ws().ignore_then(just(',')).ignore_then(ws()).ignore_then(
                    expr.separated_by(ws().then(just(',')).then(ws()))
                        .allow_trailing()
                        .collect::<Vec<_>>(),
                ),
            )
            .map(|(first, rest)| {
                let mut elements = Vec::with_capacity(1 + rest.len());
                elements.push(first);
                elements.extend(rest);
                elements
            }),
    )
    .then_ignore(ws())
    .then_ignore(just(')'))
    .map(Expr::Set)
}

/// Parse primary expressions.
fn primary_expr<'a>(
    expr: impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone + 'a,
) -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    choice((
        // Parenthesized expression
        just('(')
            .ignore_then(ws())
            .ignore_then(expr.clone())
            .then_ignore(ws())
            .then_ignore(just(')'))
            .map(|e| Expr::Paren(Box::new(e))),
        // Literals MUST come before the column/function branch: a bare
        // identifier otherwise greedily parses `TRUE`/`FALSE`/`NULL` as a column
        // name, so those literals were unreachable in expression position. The
        // literal parser only matches the reserved keywords plus number/string/
        // date literals, so ordinary column and function names still fall
        // through to `function_call_or_column`.
        literal().map(|literal| {
            note_literal_parsed();
            Expr::Literal(literal)
        }),
        // Function call or column reference (must come before wildcard check)
        // Pass expr to allow nested function calls like units(sum(position))
        function_call_or_column(expr),
        // `*` is no operand: bean-query 0.2.0's grammar takes it only as the
        // whole target list and as a call's only argument (`count(*)`), and
        // refuses `1 + *`, `(*)`, `*.x` and `-*` as syntax errors (#2871).
        // `WHERE 1 + *` used to parse and give no rows, with no error. The
        // places that take a `*` read it before reaching an expression
        // (`target`, `function_args`); one that gets here is parsed only so
        // that the error, kept by `validate`, names it.
        just('*').validate(|_, e, emitter| {
            emitter.emit(Rich::custom(e.span(), STAR_IS_NOT_A_VALUE));
            Expr::Wildcard
        }),
    ))
}

#[cfg(test)]
thread_local! {
    /// In tests, how many more literal operands the parser on this thread may
    /// read before it panics, if set: how the tests bound parser work
    /// without timing it.
    static LITERAL_BUDGET: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// Count a literal operand read by the grammar, against `LITERAL_BUDGET`.
/// A literal is read again each time the grammar parses the text around it
/// again, so the count measures how much re-parsing a query costs.
#[cfg(test)]
fn note_literal_parsed() {
    LITERAL_BUDGET.with(|budget| {
        if let Some(left) = budget.get() {
            assert!(left > 0, "the parser read more literals than its budget");
            budget.set(Some(left - 1));
        }
    });
}

/// Outside tests, reading a literal counts nothing (see the test build's
/// version, which counts parser work for the tests).
#[cfg(not(test))]
#[inline]
const fn note_literal_parsed() {}

/// The error for a `*` where an operand belongs (#2871).
const STAR_IS_NOT_A_VALUE: &str = "'*' is not a value: it stands only for the whole target list, or alone in a call such as count(*)";

/// The error for a sign after a unary `+` (`++6`, `+-*`).
const SIGN_AFTER_PLUS: &str = "a '+' sign takes a bare value, not another sign after it";

/// The error for a value after a call's `*` (`count(* 1)`, #2880). The
/// generic error listed `,` among what may follow the `*`, which it may not.
const STAR_STANDS_ALONE: &str =
    "expected ')' after the '*': it stands alone in a call such as count(*)";

/// Whether `error` is one an operand emits to refuse what it parsed
/// ([`STAR_IS_NOT_A_VALUE`], [`SIGN_AFTER_PLUS`]), or a call's lone `*`
/// raises at the value after it ([`STAR_STANDS_ALONE`]). Such an error names
/// what is wrong where it is, so it is reported as written even when a later
/// part of the query also fails to parse (``SELECT -*, `x` ``).
fn is_operand_refusal(error: &Rich<'_, char>) -> bool {
    matches!(
        error.reason(),
        RichReason::Custom(message)
            if message == STAR_IS_NOT_A_VALUE
                || message == SIGN_AFTER_PLUS
                || message == STAR_STANDS_ALONE
    )
}

/// Parse function call, window function, or column reference.
fn function_call_or_column<'a>(
    expr: impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone + 'a,
) -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    // The name as written: a function keeps it (its lookup is
    // case-insensitive and its header echoes the source), a column is
    // folded to lower case like every other unquoted identifier (#2577).
    text::ident()
        .map(ToString::to_string)
        .then(
            ws().ignore_then(just('('))
                .ignore_then(ws())
                .ignore_then(function_args(expr))
                .then_ignore(ws())
                .then_ignore(just(')'))
                .or_not(),
        )
        .then(
            // Optional OVER clause for window functions
            ws1()
                .ignore_then(kw("OVER"))
                .ignore_then(ws())
                .ignore_then(just('('))
                .ignore_then(ws())
                .ignore_then(window_spec())
                .then_ignore(ws())
                .then_ignore(just(')'))
                .or_not(),
        )
        .map(|((name, args), over)| {
            if let Some(args) = args {
                if let Some(window_spec) = over {
                    // Window function
                    Expr::Window(WindowFunction {
                        name,
                        args,
                        over: window_spec,
                    })
                } else {
                    // Regular function
                    Expr::Function(FunctionCall { name, args })
                }
            } else {
                Expr::Column(name.to_lowercase())
            }
        })
}

/// Parse window specification (PARTITION BY and ORDER BY).
fn window_spec<'a>() -> impl Parser<'a, ParserInput<'a>, WindowSpec, ParserExtra<'a>> + Clone {
    let partition_by = kw("PARTITION")
        .ignore_then(ws1())
        .ignore_then(kw("BY"))
        .ignore_then(ws1())
        .ignore_then(
            simple_arg()
                .separated_by(ws().then(just(',')).then(ws()))
                .at_least(1)
                .collect::<Vec<_>>(),
        )
        .then_ignore(ws());

    let window_order_by = kw("ORDER")
        .ignore_then(ws1())
        .ignore_then(kw("BY"))
        .ignore_then(ws1())
        .ignore_then(
            window_order_spec()
                .separated_by(ws().then(just(',')).then(ws()))
                .at_least(1)
                .collect::<Vec<_>>(),
        );

    partition_by
        .or_not()
        .then(window_order_by.or_not())
        .map(|(partition_by, order_by)| WindowSpec {
            partition_by,
            order_by,
        })
}

/// Parse ORDER BY spec within window (simple version).
fn window_order_spec<'a>() -> impl Parser<'a, ParserInput<'a>, OrderSpec, ParserExtra<'a>> + Clone {
    simple_arg()
        .then(
            ws1()
                .ignore_then(choice((
                    kw("ASC").to(SortDirection::Asc),
                    kw("DESC").to(SortDirection::Desc),
                )))
                .or_not(),
        )
        .map(|(expr, dir)| OrderSpec {
            expr,
            direction: dir.unwrap_or_default(),
        })
}

/// Parse function arguments.
fn function_args<'a>(
    expr: impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone + 'a,
) -> impl Parser<'a, ParserInput<'a>, Vec<Expr>, ParserExtra<'a>> + Clone {
    // A `*` alone (`count(*)`), as bean-query's grammar has it
    // (`function: fname '(' asterisk ')'`); any other `*` is an operand and
    // refused by `primary_expr` (`count(1 + *)`, `count(*, 1)`, #2871).
    let wildcard = just('*')
        .then_ignore(ws().then(just(')')).rewind())
        .to(vec![Expr::Wildcard]);
    // A `*` and then a value, not an operator, `,` or `)` (`count(* 1)`):
    // name the `)` the lone `*` needs, at the value, where the generic error
    // listed `,` too (#2880). The value is parsed, and the error kept by
    // `validate`, so that the call parses on and the error survives; a
    // failing branch's error loses to the other branches'. Anything else
    // after the `*` is left to the expression branch, which refuses the `*`
    // by name.
    let star_then_value = just('*')
        .ignore_then(ws())
        .ignore_then(
            any()
                .filter(|c: &char| *c != ')' && *c != ',' && !OPERATOR_STARTS.contains(*c))
                .rewind(),
        )
        .ignore_then(expr.clone().map_with(|_, e| e.span()))
        .validate(|span, _, emitter| {
            emitter.emit(Rich::custom(span, STAR_STANDS_ALONE));
            vec![Expr::Wildcard]
        });
    // Otherwise empty args or comma-separated full expressions
    // This enables nested function calls like units(sum(position))
    choice((
        wildcard,
        star_then_value,
        expr.separated_by(ws().then(just(',')).then(ws())).collect(),
    ))
}

/// The characters an operator (or the postfix `.` and `[`) after an operand
/// in `expr` starts with. Kept beside the operators' definitions by hand
/// (the `multiplicative`, `additive` and `comparison` folds, and the
/// postfix loop); `test_star_before_every_operator_is_named` pins it.
const OPERATOR_STARTS: &str = ".[*/%+-=<>!~";

/// Parse a simple argument of a window's `PARTITION BY` or `ORDER BY`
/// (column or literal).
///
/// A `*` is no value there either (#2880): it is parsed only so that the
/// error, kept by `validate`, names it, as `primary_expr` does.
fn simple_arg<'a>() -> impl Parser<'a, ParserInput<'a>, Expr, ParserExtra<'a>> + Clone {
    choice((
        just('*').validate(|_, e, emitter| {
            emitter.emit(Rich::custom(e.span(), STAR_IS_NOT_A_VALUE));
            Expr::Wildcard
        }),
        identifier().map(Expr::Column),
        literal().map(Expr::Literal),
    ))
}

/// Parse a literal.
fn literal<'a>() -> impl Parser<'a, ParserInput<'a>, Literal, ParserExtra<'a>> + Clone {
    choice((
        // Keywords first
        kw("TRUE").to(Literal::Boolean(true)),
        kw("FALSE").to(Literal::Boolean(false)),
        kw("NULL").to(Literal::Null),
        // Date literal (must be before number to avoid parsing year as number)
        date_literal().map(Literal::Date),
        // Number — Integer if no decimal point, Number otherwise
        number_literal(),
        // String
        quoted_string_literal().map(Literal::String),
    ))
}

/// Parse an unquoted identifier (column, attribute, table or alias name),
/// folded to lower case.
///
/// bean-query folds every unquoted identifier to lower case
/// (`def unquoted_identifier(self, value): return value.lower()` in its
/// parser semantics), so `SELECT ACCOUNT` reads the `account` column and
/// `AS Total` names the result `total`. Read case-sensitively, `ACCOUNT`
/// was an unknown column (#2577). Keywords were already case-insensitive
/// (`kw`).
///
/// A FUNCTION name keeps its spelling, see [`function_call_or_column`]:
/// lookup is case-insensitive there, and the header echoes the source
/// text, as bean-query's does (`SUM(position)` heads `SUM(position)`).
fn identifier<'a>() -> impl Parser<'a, ParserInput<'a>, String, ParserExtra<'a>> + Clone {
    text::ident().map(str::to_lowercase)
}

/// Parse a double-quoted identifier, case kept: `"2023"`, `"Net Worth"`.
///
/// bean-query's grammar: `quoted_identifier = /\"((?:[^\"]|\"\")+)\"/`,
/// with `""` standing for one `"` (`value.replace('""', '"')`). It is not
/// folded to lower case and may hold any character, a leading digit or a
/// space included, which is what an unquoted name cannot (#2577).
fn quoted_identifier<'a>() -> impl Parser<'a, ParserInput<'a>, String, ParserExtra<'a>> + Clone {
    just('"')
        .ignore_then(
            choice((just("\"\"").to('"'), none_of('"')))
                .repeated()
                .at_least(1)
                .collect::<String>(),
        )
        .then_ignore(just('"'))
}

/// The name after `AS`: an unquoted identifier (folded to lower case) after
/// whitespace, or a quoted one, case kept (#2577). Whitespace is optional
/// before the quote, as in bean-query, whose tokens need no separator there.
fn alias_identifier<'a>() -> impl Parser<'a, ParserInput<'a>, String, ParserExtra<'a>> + Clone {
    choice((
        ws().ignore_then(quoted_identifier()),
        ws1().ignore_then(identifier()),
    ))
}

/// Parse a table identifier, which can be a regular identifier or a system table
/// starting with `#` (e.g., `#prices`, `#entries`).
fn table_identifier<'a>() -> impl Parser<'a, ParserInput<'a>, String, ParserExtra<'a>> + Clone {
    choice((
        // System table: #identifier (e.g., #prices)
        just('#')
            .ignore_then(text::ident())
            .map(|s: &str| format!("#{s}")),
        // Regular table identifier, folded to lower case like every unquoted
        // identifier (#2577), so `FROM Postings` and a table made by
        // `CREATE TABLE Foo` (whose name `identifier` folds) are found. A
        // `#` system table name is matched as written, as in bean-query.
        identifier(),
    ))
}

/// Parse a string literal.
///
/// Upstream beanquery's grammar is quote-stripping ONLY (#1797):
///
/// ```text
/// string = /\"[^\"]*\"|\'(?:[^\']|\'\')*\'/    (bql.ebnf)
/// def string(value): return value[1:-1]        (parser semantics)
/// ```
///
/// A backslash is an ordinary byte — `'\)'` must reach `subst()` as the
/// two characters `\)`, not be collapsed to `)` (which turns a valid
/// regex into "unopened group"). A doubled `''` lets a single-quoted
/// string continue past a quote but is kept VERBATIM — upstream's own
/// `parser_test.py` pins `'rainy''day'` -> `rainy''day`. Double-quoted
/// strings have no escapes at all and end at the first `"`.
/// [`string_literal`] keeping the quote character the source used.
///
/// Only the literal-expression site needs the style -- headers echo it
/// (#2176) -- so the other callers stay on the plain-`String` wrapper below.
fn quoted_string_literal<'a>()
-> impl Parser<'a, ParserInput<'a>, QuotedString, ParserExtra<'a>> + Clone {
    let double_quoted = just('"')
        .ignore_then(
            none_of("\"")
                .ignored()
                .repeated()
                .to_slice()
                .map(ToString::to_string),
        )
        .then_ignore(just('"'))
        .map(|v| QuotedString::parsed(v, QuoteStyle::Double));

    let single_quoted = just('\'')
        .ignore_then(
            just("''")
                .ignored()
                .or(none_of("'").ignored())
                .repeated()
                .to_slice()
                .map(ToString::to_string),
        )
        .then_ignore(just('\''))
        .map(|v| QuotedString::parsed(v, QuoteStyle::Single));

    choice((double_quoted, single_quoted))
}

fn string_literal<'a>() -> impl Parser<'a, ParserInput<'a>, String, ParserExtra<'a>> + Clone {
    // Delegates so there is ONE grammar for a string literal. The two arms
    // were duplicated here and in `quoted_string_literal`; a fix applied to
    // one and not the other would make a literal parse differently depending
    // on which caller reached it.
    //
    // Double-quoted: body is everything up to the first `"`. Single-quoted
    // (SQL-style): `''` continues the string and stays as-is in the value;
    // anything else ends at the first `'`.
    quoted_string_literal().map(|q| q.value().to_string())
}

/// Parse a date literal (YYYY-MM-DD).
fn date_literal<'a>() -> impl Parser<'a, ParserInput<'a>, NaiveDate, ParserExtra<'a>> + Clone {
    digits()
        .then_ignore(just('-'))
        .then(digits())
        .then_ignore(just('-'))
        .then(digits())
        .try_map(|((year, month), day): ((&str, &str), &str), span| {
            let year: i32 = year
                .parse()
                .map_err(|_| Rich::custom(span, "invalid year"))?;
            let month: u32 = month
                .parse()
                .map_err(|_| Rich::custom(span, "invalid month"))?;
            let day: u32 = day.parse().map_err(|_| Rich::custom(span, "invalid day"))?;
            rustledger_core::naive_date(year, month, day)
                .ok_or_else(|| Rich::custom(span, "invalid date"))
        })
}

/// Parse a numeric literal as either `Literal::Integer` (no fractional part) or
/// `Literal::Number` (has a fractional part, or whole-number value exceeds i64).
///
/// Distinguishing integer from decimal at the parser level matches BQL/SQL
/// semantics and lets functions that strictly require integer arguments
/// (e.g. `ROOT(account, n)`, `SUBSTR(s, start, len)`) work with literal
/// arguments. See issue #938.
///
/// A dot may start or end a decimal, as in beanquery (#2830): `.5` is 0.5 and
/// `5.` is the decimal 5. A lone `.` is not a number.
fn number_literal<'a>() -> impl Parser<'a, ParserInput<'a>, Literal, ParserExtra<'a>> + Clone {
    // `5`, `5.5` or `5.` (the digits after the dot may be absent) ...
    let int_first = digits()
        .then(just('.').ignore_then(digits().or_not()).or_not())
        .map(|(int_part, frac): (&str, Option<Option<&str>>)| (Some(int_part), frac));
    // ... or `.5` (no digits before the dot, at least one after).
    let dot_first = just('.')
        .ignore_then(digits())
        .map(|frac: &str| (None, Some(Some(frac))));
    just('-')
        .or_not()
        .then(choice((int_first, dot_first)))
        .try_map(
            |(neg, (int_part, frac_part)): (Option<char>, (Option<&str>, Option<Option<&str>>)),
             span| {
                let mut s = String::new();
                if neg.is_some() {
                    s.push('-');
                }
                s.push_str(int_part.unwrap_or("0"));
                match frac_part {
                    None => match s.parse::<i64>() {
                        Ok(i) => Ok(Literal::Integer(i)),
                        // Whole-number value out of i64 range — fall back to Decimal.
                        Err(_) => Decimal::from_str(&s)
                            .map(Literal::Number)
                            .map_err(|_| Rich::custom(span, "invalid number")),
                    },
                    Some(frac) => {
                        // `5.` is the decimal 5, as `Decimal('5.')` is.
                        if let Some(frac) = frac {
                            s.push('.');
                            s.push_str(frac);
                        }
                        Decimal::from_str(&s)
                            .map(Literal::Number)
                            .map_err(|_| Rich::custom(span, "invalid number"))
                    }
                }
            },
        )
}

/// Parse an integer.
fn integer<'a>() -> impl Parser<'a, ParserInput<'a>, i64, ParserExtra<'a>> + Clone {
    digits().try_map(|s: &str, span| {
        s.parse::<i64>()
            .map_err(|_| Rich::custom(span, "invalid integer"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal_macros::dec;

    #[test]
    fn test_trailing_tokens_are_named_not_mislabeled_eof() {
        // Regression for OUTSTANDING #16: leftover tokens after a valid prefix
        // were reported as "unexpected end of input" (because `end()` rejects
        // them with `found() == None`), even though the span points at the real
        // token. They must now be named.
        for (q, token, pos) in [
            ("SELECT account FOOBAR", "FOOBAR", 15usize),
            (
                "SELECT account, sum(position) GROUP BY account WHERE number > 0",
                "WHERE",
                47,
            ),
        ] {
            let err = parse(q).expect_err("should be a parse error");
            assert_eq!(err.position, pos, "span should point at the token in {q:?}");
            let ParseErrorKind::SyntaxError(ref m) = err.kind else {
                panic!(
                    "expected SyntaxError naming {token:?}, got {:?} for {q:?}",
                    err.kind
                );
            };
            assert!(
                m.contains(token),
                "error should name {token:?}, got {m:?} for {q:?}"
            );
        }
    }

    #[test]
    fn test_simple_select() {
        let query = parse("SELECT * FROM year = 2024").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(!sel.distinct);
                assert_eq!(sel.targets.len(), 1);
                assert!(matches!(sel.targets[0].expr, Expr::Wildcard));
                assert!(sel.from.is_some());
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_select_columns() {
        let query = parse("SELECT date, account, position").unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.targets.len(), 3);
                assert!(matches!(&sel.targets[0].expr, Expr::Column(c) if c == "date"));
                assert!(matches!(&sel.targets[1].expr, Expr::Column(c) if c == "account"));
                assert!(matches!(&sel.targets[2].expr, Expr::Column(c) if c == "position"));
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_select_with_alias() {
        let query = parse("SELECT SUM(position) AS total").unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.targets.len(), 1);
                assert_eq!(sel.targets[0].alias, Some("total".to_string()));
                match &sel.targets[0].expr {
                    Expr::Function(f) => {
                        assert_eq!(f.name, "SUM");
                        assert_eq!(f.args.len(), 1);
                    }
                    _ => panic!("Expected function"),
                }
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_select_distinct() {
        let query = parse("SELECT DISTINCT account").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.distinct);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_select_distinct_no_space() {
        // Issue #640: DISTINCT(expr) without space should not be parsed as a function call
        let query = parse("SELECT DISTINCT(account) FROM postings").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.distinct);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_select_distinct_coalesce_no_space() {
        // Issue #640: DISTINCT(COALESCE(payee, narration)) should work
        let query = parse("SELECT DISTINCT(COALESCE(payee, narration)) as payee FROM transactions")
            .unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.distinct);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_where_clause() {
        let query = parse("SELECT * WHERE account ~ \"Expenses:\"").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.where_clause.is_some());
                match sel.where_clause.unwrap() {
                    Expr::BinaryOp(op) => {
                        assert_eq!(op.op, BinaryOperator::Regex);
                    }
                    _ => panic!("Expected binary op"),
                }
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_group_by() {
        let query = parse("SELECT account, SUM(position) GROUP BY account").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.group_by.is_some());
                assert_eq!(sel.group_by.unwrap().len(), 1);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_order_by() {
        let query = parse("SELECT * ORDER BY date DESC, account ASC").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.order_by.is_some());
                let order = sel.order_by.unwrap();
                assert_eq!(order.len(), 2);
                assert_eq!(order[0].direction, SortDirection::Desc);
                assert_eq!(order[1].direction, SortDirection::Asc);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_limit() {
        let query = parse("SELECT * LIMIT 100").unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.limit, Some(100));
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    /// #2406: the FROM modifiers stand alone, and `CLOSE` takes an optional
    /// date. `FROM CLEAR` and `FROM CLOSE` used to parse as table names.
    #[test]
    fn test_from_modifiers_alone_and_bare_close() {
        let from = |q: &str| match parse(q).unwrap_or_else(|e| panic!("{q}: {e}")) {
            Query::Select(sel) => sel.from.unwrap_or_else(|| panic!("{q}: no FROM")),
            _ => panic!("{q}: expected SELECT"),
        };
        let clear = from("SELECT * FROM CLEAR");
        assert!(clear.clear && !clear.close && clear.table_name.is_none());
        let close = from("SELECT * FROM CLOSE");
        assert!(close.close && close.close_on.is_none() && close.table_name.is_none());
        let both = from("SELECT * FROM CLOSE CLEAR WHERE account ~ 'Income'");
        assert!(both.close && both.clear && both.close_on.is_none());
        let dated = from("SELECT * FROM CLOSE 2024-03-01");
        assert!(dated.close);
        assert_eq!(dated.close_on, rustledger_core::naive_date(2024, 3, 1));
        let on = from("SELECT * FROM CLOSE ON 2024-03-01");
        assert!(on.close && on.close_on.is_some());
        // A table name is still a table name.
        assert_eq!(
            from("SELECT * FROM #postings").table_name.as_deref(),
            Some("#postings")
        );
        assert_eq!(
            from("SELECT * FROM mytable").table_name.as_deref(),
            Some("mytable")
        );
    }

    /// #2407: the filter expression goes before the modifiers, as in
    /// beanquery, or after them, as rledger used to require; one modifier
    /// may not be given on both sides.
    #[test]
    fn test_from_filter_before_or_after_the_modifiers() {
        let from = |q: &str| match parse(q).unwrap_or_else(|e| panic!("{q}: {e}")) {
            Query::Select(sel) => sel.from.unwrap_or_else(|| panic!("{q}: no FROM")),
            _ => panic!("{q}: expected SELECT"),
        };
        let before = from(
            "SELECT * FROM year = 2024 OPEN ON 2024-02-01 CLOSE ON 2024-03-01 CLEAR WHERE account ~ 'A'",
        );
        assert!(before.filter.is_some() && before.open_on.is_some() && before.close_on.is_some());
        assert!(before.close && before.clear);
        let after = from("SELECT * FROM OPEN ON 2024-02-01 CLOSE ON 2024-03-01 CLEAR year = 2024");
        assert_eq!(before.filter, after.filter);
        assert_eq!(
            (before.open_on, before.close_on, before.clear),
            (after.open_on, after.close_on, after.clear)
        );
        let split = from("SELECT * FROM OPEN ON 2024-02-01 year = 2024 CLOSE CLEAR");
        assert!(split.open_on.is_some() && split.filter.is_some() && split.close && split.clear);
        for q in [
            "SELECT * FROM OPEN ON 2024-02-01 year = 2024 OPEN ON 2024-01-01",
            "SELECT * FROM CLOSE year = 2024 CLOSE ON 2024-03-01",
            "SELECT * FROM CLEAR year = 2024 CLEAR",
        ] {
            let err = parse(q).expect_err(q);
            assert!(
                err.to_string().contains("given twice"),
                "{q}: the rule's own message, got {err}"
            );
        }
    }

    #[test]
    fn test_from_open_close_clear() {
        let query = parse("SELECT * FROM OPEN ON 2024-01-01 CLOSE ON 2024-12-31 CLEAR").unwrap();
        match query {
            Query::Select(sel) => {
                let from = sel.from.unwrap();
                assert_eq!(
                    from.open_on,
                    Some(rustledger_core::naive_date(2024, 1, 1).unwrap())
                );
                assert_eq!(
                    from.close_on,
                    Some(rustledger_core::naive_date(2024, 12, 31).unwrap())
                );
                assert!(from.clear);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_from_modifier_followed_by_clause_parses() {
        // Regression: a FROM modifier (OPEN ON / CLOSE ON / CLEAR) followed by
        // another clause used to be a syntax error because the modifier consumed
        // the boundary whitespace the clause's `ws1()` needs.
        match parse("SELECT account FROM CLOSE ON 2021-01-01 ORDER BY account")
            .expect("FROM CLOSE ON <date> ORDER BY should parse")
        {
            Query::Select(sel) => {
                assert_eq!(
                    sel.from.unwrap().close_on,
                    Some(rustledger_core::naive_date(2021, 1, 1).unwrap())
                );
                assert!(
                    sel.order_by.is_some(),
                    "ORDER BY should be a clause, not consumed by the FROM filter"
                );
            }
            _ => panic!("Expected SELECT query"),
        }
        // WHERE / GROUP BY after a FROM modifier also parse.
        assert!(matches!(
            parse("SELECT account FROM OPEN ON 2020-06-01 WHERE account ~ \"Exp\""),
            Ok(Query::Select(_))
        ));
        assert!(matches!(
            parse("SELECT account FROM CLOSE ON 2021-01-01 GROUP BY account"),
            Ok(Query::Select(_))
        ));
        // A genuine FROM filter (no clause keyword) still parses as the filter.
        match parse("SELECT account FROM account ~ \"Exp\"").expect("FROM filter parses") {
            Query::Select(sel) => assert!(
                sel.from.unwrap().filter.is_some(),
                "a bare FROM expression should be the filter"
            ),
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_from_year_filter() {
        let query = parse("SELECT date, account FROM year = 2024").unwrap();
        match query {
            Query::Select(sel) => {
                let from = sel.from.unwrap();
                assert!(from.filter.is_some(), "FROM filter should be present");
                match from.filter.unwrap() {
                    Expr::BinaryOp(op) => {
                        assert_eq!(op.op, BinaryOperator::Eq);
                        assert!(matches!(op.left, Expr::Column(ref c) if c == "year"));
                        // Right side can be Integer or Number (parser produces Number)
                        match op.right {
                            Expr::Literal(Literal::Integer(n)) => assert_eq!(n, 2024),
                            Expr::Literal(Literal::Number(n)) => assert_eq!(n, dec!(2024)),
                            other => panic!("Expected numeric literal, got {other:?}"),
                        }
                    }
                    other => panic!("Expected BinaryOp, got {other:?}"),
                }
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_journal_query() {
        let query = parse("JOURNAL \"Assets:Bank\" AT cost").unwrap();
        match query {
            Query::Journal(j) => {
                assert_eq!(j.account_pattern, "Assets:Bank");
                assert_eq!(j.at_function, Some("cost".to_string()));
            }
            _ => panic!("Expected JOURNAL query"),
        }
    }

    #[test]
    fn test_balances_query() {
        let query = parse("BALANCES AT units FROM year = 2024").unwrap();
        match query {
            Query::Balances(b) => {
                assert_eq!(b.at_function, Some("units".to_string()));
                assert!(b.from.is_some());
            }
            _ => panic!("Expected BALANCES query"),
        }
    }

    #[test]
    fn test_print_query() {
        let query = parse("PRINT").unwrap();
        assert!(matches!(query, Query::Print(_)));
    }

    #[test]
    fn test_complex_expression() {
        let query = parse("SELECT * WHERE date >= 2024-01-01 AND account ~ \"Expenses:\"").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::And);
                }
                _ => panic!("Expected AND"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_integer_literal_parsing() {
        let query = parse("SELECT * WHERE year = 2024").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => match op.right {
                    Expr::Literal(Literal::Integer(n)) => {
                        assert_eq!(n, 2024);
                    }
                    _ => panic!("Expected integer literal"),
                },
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_integer_vs_decimal_literal() {
        // Whole-number literal → Integer
        let q = parse("SELECT * WHERE x = 42").unwrap();
        let Query::Select(sel) = q else {
            panic!("expected SELECT");
        };
        let Expr::BinaryOp(op) = sel.where_clause.unwrap() else {
            panic!("expected binary op");
        };
        assert!(matches!(op.right, Expr::Literal(Literal::Integer(42))));

        // Literal with decimal point → Number, even when whole-valued
        let q = parse("SELECT * WHERE x = 42.0").unwrap();
        let Query::Select(sel) = q else {
            panic!("expected SELECT");
        };
        let Expr::BinaryOp(op) = sel.where_clause.unwrap() else {
            panic!("expected binary op");
        };
        match op.right {
            Expr::Literal(Literal::Number(n)) => assert_eq!(n, dec!(42.0)),
            other => panic!("expected Number literal, got {other:?}"),
        }
    }

    #[test]
    fn test_integer_overflow_falls_back_to_number() {
        // i64::MAX is 9_223_372_036_854_775_807 — this exceeds it
        let q = parse("SELECT * WHERE x = 99999999999999999999").unwrap();
        let Query::Select(sel) = q else {
            panic!("expected SELECT");
        };
        let Expr::BinaryOp(op) = sel.where_clause.unwrap() else {
            panic!("expected binary op");
        };
        assert!(matches!(op.right, Expr::Literal(Literal::Number(_))));
    }

    #[test]
    fn test_negative_integer_literal() {
        // Negative integer literals: the expression-level unary-minus rule
        // strips the `-` before the literal parser runs, so `-42` becomes
        // `Unary(Neg, Integer(42))` rather than `Integer(-42)`. Both forms
        // evaluate to `Value::Integer(-42)`.
        let q = parse("SELECT * WHERE x = -42").unwrap();
        let Query::Select(sel) = q else {
            panic!("expected SELECT");
        };
        let Expr::BinaryOp(op) = sel.where_clause.unwrap() else {
            panic!("expected binary op");
        };
        match op.right {
            Expr::UnaryOp(unary) => {
                assert_eq!(unary.op, UnaryOperator::Neg);
                assert!(matches!(unary.operand, Expr::Literal(Literal::Integer(42))));
            }
            other => panic!("expected Unary(Neg, Integer(42)), got {other:?}"),
        }
    }

    #[test]
    fn test_semicolon_optional() {
        assert!(parse("SELECT *").is_ok());
        assert!(parse("SELECT *;").is_ok());
    }

    /// `/* ... */` comments, as beanquery 0.2 reads them (#2403). Each
    /// accepted query parses to what it does with the comment removed; each
    /// rejected one is rejected by bean-query's parser too (checked against
    /// beanquery 0.2.0's `beanquery.parser.parse`).
    #[test]
    fn block_comments_are_whitespace() {
        let same = |commented: &str, plain: &str| {
            assert_eq!(
                parse(commented).unwrap_or_else(|e| panic!("{commented:?}: {e}")),
                parse(plain).unwrap(),
                "{commented:?}",
            );
        };
        same("/* leading */ SELECT account", "SELECT account");
        same(
            "/* line one\n   line two */\nSELECT account",
            "SELECT account",
        );
        same("SELECT /* a\nb */ account", "SELECT account");
        // A trailing comment with no newline after it.
        same("SELECT account /* trailing */", "SELECT account");
        same("SELECT account\n/* trailing */", "SELECT account");
        same(
            "SELECT account; /* after the terminator */",
            "SELECT account",
        );
        same("SELECT account /**/", "SELECT account");
        same("SELECT account /* a ** b */", "SELECT account");
        // No nesting: the inner `/*` is comment text.
        same("SELECT account /* a /* b */", "SELECT account");
        // A quote inside a comment opens no string.
        same("/* it's \"quoted */ SELECT account", "SELECT account");
        same("/* café ☕ */ SELECT account", "SELECT account");
        // A comment separates tokens as whitespace does.
        same("SELECT 3/**/-2", "SELECT 3 - 2");
        same(
            "SELECT account/* c */WHERE/* c */account ~ 'Bank'",
            "SELECT account WHERE account ~ 'Bank'",
        );
        // Parens in a comment do not count toward the nesting limit.
        same(
            &format!(
                "SELECT account /* {} */",
                "(".repeat(MAX_NESTING_DEPTH + 10)
            ),
            "SELECT account",
        );
    }

    #[test]
    fn block_comment_text_inside_a_string_is_the_string() {
        for (query, value) in [
            (
                "SELECT account WHERE narration = 'a /* b */ c'",
                "a /* b */ c",
            ),
            ("SELECT account WHERE narration = \"x /* y\"", "x /* y"),
            (
                "SELECT account WHERE narration = 'it''s /* not */'",
                "it''s /* not */",
            ),
        ] {
            let Query::Select(sel) = parse(query).unwrap() else {
                panic!("a SELECT");
            };
            let Some(Expr::BinaryOp(op)) = &sel.where_clause else {
                panic!("{query}: {:?}", sel.where_clause);
            };
            let Expr::Literal(Literal::String(s)) = &op.right else {
                panic!("{query}: {:?}", op.right);
            };
            assert_eq!(s.value(), value, "{query}");
        }
    }

    #[test]
    fn block_comments_rejected_where_beanquery_rejects_them() {
        // Unterminated: an error at the `/*`.
        let err = parse("SELECT account /* no end").unwrap_err();
        assert_eq!(err.position, 15, "{err}");
        assert!(err.to_string().contains("unterminated comment"), "{err}");
        // Not nested: the first `*/` closes it, and `c */` is left over.
        assert!(parse("SELECT account /* a /* b */ c */").is_err());
        // Not inside a token.
        assert!(parse("SELE/**/CT account").is_err());
        assert!(parse("SELECT acc/**/ount").is_err());
        // An error after a comment keeps its offset in the original text.
        let plain = parse("SELECT account WHERE").unwrap_err();
        let commented = parse("SELECT account /* c */ WHERE").unwrap_err();
        assert_eq!(commented.position, plain.position + "/* c */ ".len());
    }

    proptest::proptest! {
        #![proptest_config(rustledger_proptest::config!(256))]

        /// Over inputs made of comment, string and multi-byte characters,
        /// `strip_comments` keeps every byte offset, keeps newlines and
        /// everything outside a comment, and leaves no comment behind (a
        /// second pass finds none), and `parse` does not panic.
        #[test]
        fn strip_comments_keeps_offsets(src in "[/*'\" a\né(]{0,40}") {
            let Ok(stripped) = strip_comments(&src) else {
                // Only an unclosed comment is refused.
                proptest::prop_assert!(src.contains("/*"));
                return Ok(());
            };
            proptest::prop_assert_eq!(stripped.len(), src.len());
            for (i, (a, b)) in src.bytes().zip(stripped.bytes()).enumerate() {
                proptest::prop_assert!(
                    a == b || (b == b' ' && a != b'\n'),
                    "byte {} changed from {:?} to {:?}", i, a as char, b as char
                );
            }
            proptest::prop_assert!(matches!(
                strip_comments(&stripped),
                Ok(std::borrow::Cow::Borrowed(_))
            ));
            let _ = parse(&src);
        }
    }

    /// beanquery 0.2 has no `--` comment: `3--2` is `3 - -2`. Reading `--`
    /// as a comment would quietly turn that into `SELECT 3` (#2403).
    #[test]
    fn double_dash_is_not_a_comment() {
        let Query::Select(sel) = parse("SELECT 3--2").unwrap() else {
            panic!("a SELECT");
        };
        assert!(
            matches!(sel.targets[0].expr, Expr::BinaryOp(_)),
            "{:?}",
            sel.targets[0].expr
        );
        assert!(parse("-- a comment\nSELECT account").is_err());
    }

    /// beanquery's `;` comment rule is anchored to the end of the input, so
    /// it drops anything after a final `;` without a word: `SELECT 1;2` runs
    /// `SELECT 1`. rledger refuses the leftover instead (#2403).
    #[test]
    fn text_after_the_terminator_is_an_error() {
        assert!(parse("SELECT 1;2").is_err());
        assert!(parse("SELECT account; trailing").is_err());
    }

    #[test]
    fn test_subquery_basic() {
        let query = parse("SELECT * FROM (SELECT account, position)").unwrap();
        match query {
            Query::Select(sel) => {
                assert!(sel.from.is_some());
                let from = sel.from.unwrap();
                assert!(from.subquery.is_some());
                let subquery = from.subquery.unwrap();
                assert_eq!(subquery.targets.len(), 2);
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_subquery_with_groupby() {
        let query = parse(
            "SELECT account, total FROM (SELECT account, SUM(position) AS total GROUP BY account)",
        )
        .unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.targets.len(), 2);
                let from = sel.from.unwrap();
                assert!(from.subquery.is_some());
                let subquery = from.subquery.unwrap();
                assert!(subquery.group_by.is_some());
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_subquery_with_outer_where() {
        let query =
            parse("SELECT * FROM (SELECT * WHERE year = 2024) WHERE account ~ \"Expenses:\"")
                .unwrap();
        match query {
            Query::Select(sel) => {
                // Outer WHERE
                assert!(sel.where_clause.is_some());
                // Subquery with its own WHERE
                let from = sel.from.unwrap();
                let subquery = from.subquery.unwrap();
                assert!(subquery.where_clause.is_some());
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_nested_subquery() {
        // Two levels of nesting
        let query = parse("SELECT * FROM (SELECT * FROM (SELECT account))").unwrap();
        match query {
            Query::Select(sel) => {
                let from = sel.from.unwrap();
                let subquery1 = from.subquery.unwrap();
                let from2 = subquery1.from.unwrap();
                assert!(from2.subquery.is_some());
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_nested_function_calls() {
        // Test units(sum(position)) pattern
        let query = parse("SELECT units(sum(position))").unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.targets.len(), 1);
                match &sel.targets[0].expr {
                    Expr::Function(outer) => {
                        assert_eq!(outer.name, "units");
                        assert_eq!(outer.args.len(), 1);
                        match &outer.args[0] {
                            Expr::Function(inner) => {
                                assert_eq!(inner.name, "sum");
                                assert_eq!(inner.args.len(), 1);
                                assert!(
                                    matches!(&inner.args[0], Expr::Column(c) if c == "position")
                                );
                            }
                            _ => panic!("Expected inner function call"),
                        }
                    }
                    _ => panic!("Expected outer function call"),
                }
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_deeply_nested_function_calls() {
        // Test three levels of nesting
        let query = parse("SELECT foo(bar(baz(x)))").unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.targets.len(), 1);
                match &sel.targets[0].expr {
                    Expr::Function(f1) => {
                        assert_eq!(f1.name, "foo");
                        match &f1.args[0] {
                            Expr::Function(f2) => {
                                assert_eq!(f2.name, "bar");
                                match &f2.args[0] {
                                    Expr::Function(f3) => {
                                        assert_eq!(f3.name, "baz");
                                        assert!(matches!(&f3.args[0], Expr::Column(c) if c == "x"));
                                    }
                                    _ => panic!("Expected f3"),
                                }
                            }
                            _ => panic!("Expected f2"),
                        }
                    }
                    _ => panic!("Expected f1"),
                }
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_function_with_arithmetic() {
        // Test function with arithmetic expression as argument
        let query = parse("SELECT sum(amount * 2)").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name, "sum");
                    assert!(matches!(&f.args[0], Expr::BinaryOp(_)));
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_is_null() {
        let query = parse("SELECT * WHERE payee IS NULL").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::UnaryOp(op) => {
                    assert_eq!(op.op, UnaryOperator::IsNull);
                    assert!(matches!(&op.operand, Expr::Column(c) if c == "payee"));
                }
                _ => panic!("Expected unary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_is_not_null() {
        let query = parse("SELECT * WHERE payee IS NOT NULL").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::UnaryOp(op) => {
                    assert_eq!(op.op, UnaryOperator::IsNotNull);
                    assert!(matches!(&op.operand, Expr::Column(c) if c == "payee"));
                }
                _ => panic!("Expected unary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_not_regex() {
        let query = parse("SELECT * WHERE account !~ \"Assets:\"").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::NotRegex);
                }
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_modulo() {
        let query = parse("SELECT year % 4").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::Mod);
                }
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_between() {
        let query = parse("SELECT * WHERE year BETWEEN 2020 AND 2024").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::Between { value, low, high } => {
                    assert!(matches!(*value, Expr::Column(c) if c == "year"));
                    assert!(matches!(*low, Expr::Literal(Literal::Integer(_))));
                    assert!(matches!(*high, Expr::Literal(Literal::Integer(_))));
                }
                _ => panic!("Expected BETWEEN"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_not_in() {
        let query = parse("SELECT * WHERE account NOT IN tags").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::NotIn);
                }
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_in_set_literal() {
        // Multi-element set literal
        let query = parse("SELECT * WHERE currency IN ('EUR', 'USD')").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::In);
                    match op.right {
                        Expr::Set(elements) => {
                            assert_eq!(elements.len(), 2);
                        }
                        _ => panic!("Expected Set"),
                    }
                }
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }

        // Single-element set with trailing comma
        let query = parse("SELECT * WHERE currency IN ('EUR',)").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::In);
                    match op.right {
                        Expr::Set(elements) => {
                            assert_eq!(elements.len(), 1);
                        }
                        _ => panic!("Expected Set"),
                    }
                }
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }

        // Parenthesized column (not a set literal)
        let query = parse("SELECT * WHERE 'x' IN (tags)").unwrap();
        match query {
            Query::Select(sel) => match sel.where_clause.unwrap() {
                Expr::BinaryOp(op) => {
                    assert_eq!(op.op, BinaryOperator::In);
                    // Should be Paren(Column), not Set([Column])
                    match op.right {
                        Expr::Paren(inner) => match *inner {
                            Expr::Column(name) => assert_eq!(name, "tags"),
                            _ => panic!("Expected Column inside Paren"),
                        },
                        other => panic!("Expected Paren, got {other:?}"),
                    }
                }
                _ => panic!("Expected binary op"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_string_arg_function() {
        // First test a function with a column reference - should work
        let query = parse("SELECT foo(x)").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name, "foo");
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }

        // Now test a function with a string literal argument
        let query = parse("SELECT foo('bar')").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name, "foo");
                    assert!(
                        matches!(&f.args[0], Expr::Literal(Literal::String(s)) if s.value() == "bar")
                    );
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_meta_function() {
        let query = parse("SELECT meta('category')").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "META");
                    assert_eq!(f.args.len(), 1);
                    assert!(
                        matches!(&f.args[0], Expr::Literal(Literal::String(s)) if s.value() == "category")
                    );
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_entry_meta_function() {
        let query = parse("SELECT entry_meta('source')").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "ENTRY_META");
                    assert_eq!(f.args.len(), 1);
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_convert_function() {
        let query = parse("SELECT convert(position, 'USD')").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "CONVERT");
                    assert_eq!(f.args.len(), 2);
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_type_cast_functions() {
        // Test INT
        let query = parse("SELECT int(number)").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "INT");
                    assert_eq!(f.args.len(), 1);
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }

        // Test DECIMAL
        let query = parse("SELECT decimal('123.45')").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "DECIMAL");
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }

        // Test STR
        let query = parse("SELECT str(123)").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "STR");
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }

        // Test BOOL
        let query = parse("SELECT bool(1)").unwrap();
        match query {
            Query::Select(sel) => match &sel.targets[0].expr {
                Expr::Function(f) => {
                    assert_eq!(f.name.to_uppercase(), "BOOL");
                }
                _ => panic!("Expected function"),
            },
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_system_table_prices() {
        // Test parsing SELECT FROM #prices (system table)
        let query = parse("SELECT date, currency, amount FROM #prices").unwrap();
        match query {
            Query::Select(sel) => {
                assert_eq!(sel.targets.len(), 3);
                assert!(matches!(&sel.targets[0].expr, Expr::Column(c) if c == "date"));
                assert!(matches!(&sel.targets[1].expr, Expr::Column(c) if c == "currency"));
                assert!(matches!(&sel.targets[2].expr, Expr::Column(c) if c == "amount"));
                let from = sel.from.unwrap();
                assert_eq!(from.table_name, Some("#prices".to_string()));
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_system_table_with_where() {
        // Test parsing system table with WHERE clause
        let query = parse("SELECT * FROM #prices WHERE currency = 'EUR'").unwrap();
        match query {
            Query::Select(sel) => {
                let from = sel.from.unwrap();
                assert_eq!(from.table_name, Some("#prices".to_string()));
                assert!(sel.where_clause.is_some());
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    #[test]
    fn test_regular_table_identifier() {
        // Test parsing a regular (non-system) table
        let query = parse("SELECT * FROM MyTable WHERE x = 1").unwrap();
        match query {
            Query::Select(sel) => {
                let from = sel.from.unwrap();
                // Folded to lower case, as bean-query folds an unquoted
                // identifier (#2577).
                assert_eq!(from.table_name, Some("mytable".to_string()));
            }
            _ => panic!("Expected SELECT query"),
        }
    }

    /// A table name can end a subquery or a statement: the `)` or `;` right
    /// after it ends the FROM clause, as a `WHERE` would (#2435). It failed
    /// to parse, with an error pointing at the outer `(`.
    #[test]
    fn a_table_name_ends_a_subquery_or_statement() {
        let inner_table = |src: &str| match parse(src) {
            Ok(Query::Select(outer)) => {
                let from = outer.from.expect("outer FROM");
                let inner = from.subquery.expect("a subquery");
                inner.from.expect("inner FROM").table_name
            }
            other => panic!("{src}: expected a SELECT, got {other:?}"),
        };
        for (src, table) in [
            (
                "SELECT account FROM (SELECT account FROM #postings)",
                "#postings",
            ),
            (
                "SELECT account FROM (SELECT account FROM #postings )",
                "#postings",
            ),
            (
                "SELECT account FROM (SELECT account FROM #postings\n)",
                "#postings",
            ),
            (
                "SELECT count(*) FROM (SELECT * FROM #accounts)",
                "#accounts",
            ),
            ("SELECT x FROM (SELECT x FROM MyTable)", "mytable"),
            (
                "SELECT account FROM (SELECT account FROM (SELECT account FROM #postings))",
                "",
            ),
        ] {
            if table.is_empty() {
                // Nested: the innermost query reads the table.
                let Ok(Query::Select(outer)) = parse(src) else {
                    panic!("{src}: does not parse");
                };
                let middle = outer.from.and_then(|f| f.subquery).expect("middle");
                let inner = middle.from.and_then(|f| f.subquery).expect("inner");
                assert_eq!(
                    inner.from.and_then(|f| f.table_name).as_deref(),
                    Some("#postings"),
                    "{src}"
                );
            } else {
                assert_eq!(inner_table(src).as_deref(), Some(table), "{src}");
            }
        }
        for src in [
            "SELECT account FROM #postings;",
            "SELECT account FROM #postings ;",
        ] {
            match parse(src) {
                Ok(Query::Select(sel)) => assert_eq!(
                    sel.from.and_then(|f| f.table_name).as_deref(),
                    Some("#postings"),
                    "{src}"
                ),
                other => panic!("{src}: expected a SELECT, got {other:?}"),
            }
        }
        // A `)` with nothing to close is still an error.
        assert!(parse("SELECT account FROM #postings)").is_err());
    }

    /// Pathologically deep paren nesting must fail fast with a clean
    /// error rather than overflowing the stack or parsing in
    /// super-linear time (query-fuzzer slow-unit denial-of-service).
    #[test]
    fn deeply_nested_parens_rejected_without_stack_overflow() {
        let src = format!("SELECT {}", "(".repeat(2000));
        let err = parse(&src).expect_err("deeply nested parens should be rejected");
        assert!(
            matches!(err.kind, ParseErrorKind::SyntaxError(ref m) if m.contains("nesting too deep")),
            "expected a nesting-depth error, got: {:?}",
            err.kind
        );
    }

    /// The guard must not reject legitimately nested queries: nesting up
    /// to the limit still parses.
    #[test]
    fn moderate_nesting_still_parses() {
        // 55 levels of real function nesting (under the 60 cap).
        // Runs on `parse`'s dedicated big-stack thread, so this passes
        // regardless of the 2 MiB cargo-test thread stack or toolchain
        // frame-size drift (Rust 1.97 SIGABRT'd this test at the old
        // caller-stack recursion).
        let depth = 55usize;
        let inner = "x".to_string();
        let body = format!("{}{}{}", "abs(".repeat(depth), inner, ")".repeat(depth));
        let src = format!("SELECT {body}");
        assert!(
            parse(&src).is_ok(),
            "a {depth}-deep nested query within the limit should parse"
        );
    }

    /// Parens inside string literals are opaque and must not count
    /// toward the nesting limit.
    #[test]
    fn parens_inside_string_literal_dont_count() {
        let src = format!("SELECT account WHERE narration = \"{}\"", "(".repeat(2000));
        // Assert directly on the guard: 2000 parens inside a string
        // literal must not register as nesting depth at all.
        assert!(
            nesting_exceeds_limit(&src).is_none(),
            "parens inside a string literal must not count toward the nesting limit"
        );
        // And the query as a whole still parses (the string is opaque).
        assert!(parse(&src).is_ok(), "string-literal query should parse");
    }

    /// Parse `source` as [`parse`] does, on a thread with [`PARSE_STACK_SIZE`]
    /// of stack, letting the grammar read at most `budget` literals. `None`
    /// if it needed more: the parse thread panics at the budget, so a parse
    /// that re-reads its input exponentially fails here at once rather than
    /// running for years.
    fn parse_within_literal_budget(source: &str, budget: usize) -> Option<bool> {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(PARSE_STACK_SIZE)
                .spawn_scoped(scope, || {
                    LITERAL_BUDGET.with(|b| b.set(Some(budget)));
                    if nesting_error(source).is_some() {
                        return false;
                    }
                    parse_on_current_stack(source).is_ok()
                })
                .expect("spawn parse thread")
                .join()
                .ok()
        })
    }

    /// `1 IN (1 IN (... 1 ...))` at the deepest nesting the limits accept
    /// (55 levels; 51 for `NOT IN`, whose `NOT` counts too) parses reading
    /// each literal a bounded number of times. A bracket with one element
    /// was parsed twice, as a set and then as a parenthesized expression, so
    /// the work doubled at every level: 2^55 literal reads at this depth, and
    /// seconds already at 20.
    #[test]
    fn test_parse_nested_single_element_in_reads_each_literal_once() {
        let nest = |head: &str, pre: &str, center: &str, n: usize| {
            format!("{head}{}{center}{}", pre.repeat(n), ")".repeat(n))
        };
        for (shape, n, ok) in [
            (nest("SELECT ", "1 IN (", "1", 55), 55, true),
            (nest("SELECT ", "1 NOT IN (", "1", 51), 51, true),
            (
                nest("SELECT account WHERE ", "TRUE IN (", "TRUE", 55),
                55,
                true,
            ),
            // A syntax error at the center fails just as fast.
            (nest("SELECT ", "1 IN (", "1 +", 55), 55, false),
        ] {
            assert_eq!(
                parse_within_literal_budget(&shape, 4 * (n + 1)),
                Some(ok),
                "{}...",
                &shape[..40]
            );
        }
        // One level past the limit is refused by the nesting check.
        assert!(parse(&nest("SELECT ", "1 IN (", "1", 56)).is_err());
        assert!(parse(&nest("SELECT ", "1 NOT IN (", "1", 52)).is_err());
    }

    /// Nested sets at the deepest nesting the limits accept parse reading
    /// each literal a bounded number of times, including with a syntax error
    /// in the innermost first element. There, the failed set was parsed
    /// again as `( expr )`, which a `,` at the bracket's level rules out,
    /// so the work doubled at every level until [`not_a_set`] refused the
    /// retry.
    #[test]
    fn test_parse_nested_sets_read_each_literal_a_bounded_number_of_times() {
        let nest = |pre: &str, center: &str, post: &str, n: usize| {
            format!("SELECT {}{center}{}", pre.repeat(n), post.repeat(n))
        };
        for (shape, n, ok) in [
            (nest("1 IN (", "1", ", 2)", 55), 55, true),
            (nest("1 IN (", "1 +", ", 2)", 55), 55, false),
            (nest("1 IN (", "1 +", ", 2 2)", 55), 55, false),
            (nest("1 IN (", "1 +", ",)", 55), 55, false),
            (nest("1 NOT IN (", "1 +", ", 2)", 51), 51, false),
            // Two brackets a level, so 28 levels reach the limit.
            (nest("1 IN ((", "1", "), 2)", 28), 28, true),
            (nest("1 IN ((", "1 +", "), 2)", 28), 28, false),
            (nest("1 + (1 IN (", "1 +", ", 2))", 25), 25, false),
        ] {
            assert_eq!(
                parse_within_literal_budget(&shape, 4 * (n + 1)),
                Some(ok),
                "{}...",
                &shape[..40]
            );
        }
    }

    /// The set is tried only when a `,` follows its first element, found
    /// with brackets and strings read as the grammar reads them; the meaning
    /// of every `IN` is as before.
    #[test]
    fn test_in_reads_a_set_only_with_a_comma_at_its_own_level() {
        let right = |q: &str| match parse(q).unwrap_or_else(|e| panic!("{q}: {e}")) {
            Query::Select(sel) => match sel.targets.into_iter().next().map(|t| t.expr) {
                Some(Expr::BinaryOp(op)) => op.right,
                other => panic!("{q}: {other:?}"),
            },
            other => panic!("{q}: {other:?}"),
        };
        let set_len = |e: Expr| match e {
            Expr::Set(elements) => Some(elements.len()),
            _ => None,
        };
        // A comma in a string, a call's arguments or a subscript is not the
        // set's: one element, a parenthesized expression.
        assert_eq!(set_len(right("SELECT 'x' IN ('a,b')")), None);
        assert_eq!(set_len(right("SELECT 'x' IN ('it''s, ok')")), None);
        assert_eq!(set_len(right("SELECT 1 IN (max(1, 2))")), None);
        assert_eq!(set_len(right("SELECT 1 IN (1 IN (1, 2))")), None);
        // Brackets and quotes in a set's elements do not hide its comma.
        assert_eq!(set_len(right("SELECT 'x' IN ('a)', 'b')")), Some(2));
        assert_eq!(set_len(right("SELECT 'x' IN (\"(\", 'b')")), Some(2));
        assert_eq!(set_len(right("SELECT 1 IN (max(1, 2), 3)")), Some(2));
        assert_eq!(set_len(right("SELECT 1 IN ((1), 2,)")), Some(2));
        assert_eq!(set_len(right("SELECT 1 IN (1,)")), Some(1));
        // A bracketed pair is no element, before as now.
        assert!(parse("SELECT 1 IN ((1, 2))").is_err());

        assert!(bracket_holds_a_comma("(a, b)"));
        assert!(bracket_holds_a_comma("(f(a, b), c)"));
        assert!(!bracket_holds_a_comma("(f(a, b)) , c"));
        assert!(!bracket_holds_a_comma("(x['a,b'])"));
        assert!(!bracket_holds_a_comma("('a,"));
        assert!(!bracket_holds_a_comma("a, b"));
    }
}
