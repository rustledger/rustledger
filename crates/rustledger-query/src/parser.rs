//! BQL parser.
//!
//! A hand-written recursive descent (`grammar.rs`) over a cursor that keeps
//! the best syntax error among the alternatives it tried (`input.rs`).
//! Before the grammar runs, [`parse`] blanks comments ([`strip_comments`])
//! and refuses input that nests too deep (`scan_delimiters`), so the
//! grammar's recursion, and the depth of the tree it builds, stay bounded.

mod grammar;
mod input;

use crate::ast::Query;
use crate::error::{ParseError, ParseErrorKind};
use grammar::Statement;
use input::{Input, SyntaxError};

/// Maximum nesting depth of parenthesized expressions / subqueries the
/// parser accepts. The grammar descends one level per open bracket, so
/// without a bound a deeply-nested input (e.g. `(((((…`) would overflow the
/// stack. Real queries nest only a handful deep; 60 is far above any
/// legitimate query. (The combinator grammar this parser replaced also
/// parsed such input in super-linear time: a ~2 KB input of 1023 nested
/// parens took >10 s in the query fuzzer's slow-unit corpus.)
///
/// 60 was sized by the tightest stack a query runs on: the wasm32-wasip2
/// component under wasmtime's default 512 KiB `max_wasm_stack`, where the
/// combinator grammar took about 4 KiB per bracket and ran out of stack at
/// 127 brackets. The hand-written grammar takes far less per bracket
/// (`test_parse_deepest_nesting_fits_a_small_stack` parses the deepest
/// query allowed on a small thread in an unoptimized build), and the limit
/// is kept so that the queries accepted are unchanged. Each bracket also
/// costs [`BRACKET_WEIGHT`] in [`MAX_EXPR_DEPTH`], so brackets and operator
/// chains cannot add up past either limit.
///
/// The grammar bounds its own recursion as well (`grammar::MAX_RECURSION`),
/// whatever this pre-scan lets through, so [`parse`] runs on the caller's
/// stack.
const MAX_NESTING_DEPTH: usize = 60;

/// Byte offset at which parenthesis nesting first exceeds
/// [`MAX_NESTING_DEPTH`], or `None` if the input stays within the bound.
///
/// Parens inside string literals (`"..."` / `'...'`) are skipped so they
/// don't count — matching the grammar, which treats them as opaque string
/// bytes rather than expression delimiters. String lexing here MUST agree
/// with the grammar's string literal (`Input::quoted_string`; upstream
/// semantics, #1797): backslash is an ordinary byte (never an escape), and
/// `''` continues a single-quoted string. Pinned by the MAX_NESTING_DEPTH-straddling guards in
/// `string_literal_escapes_test.rs`. (A third, DELIBERATELY divergent
/// string scanner exists: `completions::tokenize_bql`, a heuristic
/// completion-context tokenizer that only understands double quotes —
/// see its doc comment for the divergence rationale.)
///
/// A run of unary `-` counts toward the same depth, as each sign nests the
/// expression after it one level: the grammar caps a run on its own, but
/// 128 signs before each of 20 brackets would nest 2,580 levels and overflow
/// the stack (#2830 review). The scan cannot tell a binary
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
    Some(nesting_too_deep(offset, limit))
}

/// Maximum depth of the expression tree a query may build, as bounded by
/// [`scan_delimiters`]: every operator on the way from the root to the
/// deepest operand counts one level, and every bracket [`BRACKET_WEIGHT`].
///
/// [`MAX_NESTING_DEPTH`] bounds the brackets, which is what the recursive
/// grammar descends into. An operator chain does not recurse in the grammar
/// (it is read in a loop), but it builds a left-deep tree:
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
    let original = source;
    let stripped = strip_comments(source)?;
    let source = stripped.as_ref();
    if let Some(error) = nesting_error(source) {
        return Err(error);
    }
    parse_checked(source, original)
}

/// The grammar proper, on input [`nesting_error`] has passed: `source` with
/// its comments blanked, and `original`, the query as written, which the
/// target headers are cut from (the two have the same offsets).
fn parse_checked(source: &str, original: &str) -> Result<Query, ParseError> {
    let mut input = Input::with_original(source, original);
    let result: Result<Query, ()> = (|| {
        let query = input.query()?;
        input.ws();
        input.end()?;
        Ok(query)
    })();
    if let Some(at) = input.too_deep {
        return Err(nesting_too_deep(at, MAX_NESTING_DEPTH));
    }
    let parsed = result.is_ok();
    let errs = input.into_errors(!parsed);

    // An output is not success on its own: an error emitted on the way
    // (a FROM modifier given twice, #2407) leaves the output in place. Were
    // errors ignored whenever an output exists, a query the grammar refused
    // would run as if nothing were wrong.
    if let Ok(query) = result
        && errs.is_empty()
    {
        return Ok(query);
    }

    // When every statement fails, the error kept is the last alternative's
    // keyword refusal at the statement keyword (`expected keyword 'PRINT'`
    // over `SELECT`), not the one the named statement failed with further
    // in, so ``SELECT `payee` `` read as an error in `SELECT` at position 0
    // (#2830). Ask the statement the keyword names for its own error instead.
    let errs = if !parsed
        && errs
            .first()
            .is_some_and(|e| e.span.start == source.len() - source.trim_start().len())
    {
        let narrowed = statement_errors(source);
        if narrowed.is_empty() { errs } else { narrowed }
    } else {
        errs
    };
    // A bracket or quote never closed is what the parser trips over at its
    // opener (`SELECT (1` read as "found '('"), so name the missing closer
    // at the end, where it belongs.
    if !parsed
        && let Some(first) = errs.first()
        && let Some(&(opened, opener)) = scan_delimiters(source)
            .unclosed
            .iter()
            .find(|(at, _)| *at == first.span.start)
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
        let start = e.span.start;
        let kind = if parsed || is_operand_refusal(e) || e.found().is_some() {
            // The query parsed and an emitted error refused it (its own
            // message, "a FROM modifier ... is given twice"); or an operand
            // refused what it read and parsed on, though the query failed
            // further in; or a concrete character was found where something
            // else was expected ("found '`' expected ..."): as written.
            ParseErrorKind::SyntaxError(e.to_string())
        } else if start >= source.len() {
            // Nothing found, at the end: a genuine premature end.
            ParseErrorKind::UnexpectedEof
        } else if let Some(rest) = source.get(start..) {
            // Nothing found mid-input: a rule refused a whole token (a word
            // that is not the keyword wanted, typically the leftover after a
            // valid prefix). Name the token.
            let token = rest.split_whitespace().next().unwrap_or(rest);
            ParseErrorKind::SyntaxError(format!("unexpected token '{token}'"))
        } else {
            ParseErrorKind::SyntaxError(e.to_string())
        };
        ParseError::new(kind, start)
    });
    Err(err.unwrap_or_else(|| ParseError::new(ParseErrorKind::UnexpectedEof, 0)))
}

/// The nesting error at `offset`, for passing `limit`.
fn nesting_too_deep(offset: usize, limit: usize) -> ParseError {
    ParseError::new(
        ParseErrorKind::SyntaxError(format!(
            "expression nesting too deep (exceeds maximum of {limit})"
        )),
        offset,
    )
}

/// The errors of the one statement `source`'s first keyword names, read as
/// [`parse`] reads it, or none when the first word names no statement. See
/// the narrowing in [`parse_checked`].
fn statement_errors(source: &str) -> Vec<SyntaxError> {
    let keyword = source
        .trim_start()
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .unwrap_or("")
        .to_ascii_uppercase();
    let statement = match keyword.as_str() {
        "SELECT" => Statement::Select,
        "CREATE" => Statement::CreateTable,
        "INSERT" => Statement::Insert,
        "JOURNAL" => Statement::Journal,
        "BALANCES" => Statement::Balances,
        "PRINT" => Statement::Print,
        _ => return Vec::new(),
    };
    let mut input = Input::new(source);
    let failed = input.statement_to_end(statement).is_err();
    input.into_errors(failed)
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

/// The error for a value after a call's `*` (`count(* 1)`, #2880). A generic
/// error listed `,` among what may follow the `*`, which it may not.
const STAR_STANDS_ALONE: &str =
    "expected ')' after the '*': it stands alone in a call such as count(*)";

/// Whether `error` is one an operand emits to refuse what it parsed
/// ([`STAR_IS_NOT_A_VALUE`], [`SIGN_AFTER_PLUS`]), or a call's lone `*`
/// raises at the value after it ([`STAR_STANDS_ALONE`]). Such an error names
/// what is wrong where it is, so it is reported as written even when a later
/// part of the query also fails to parse (``SELECT -*, `x` ``).
fn is_operand_refusal(error: &SyntaxError) -> bool {
    error.custom_message().is_some_and(|message| {
        message == STAR_IS_NOT_A_VALUE || message == SIGN_AFTER_PLUS || message == STAR_STANDS_ALONE
    })
}
#[cfg(test)]
mod tests {
    use super::grammar::bracket_holds_a_comma;
    use super::*;
    use crate::ast::{BinaryOperator, Expr, Literal, SortDirection, UnaryOperator};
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

    /// Parse `source` as [`parse`] does, on a thread with 16 MiB
    /// of stack, letting the grammar read at most `budget` literals. `None`
    /// if it needed more: the parse thread panics at the budget, so a parse
    /// that re-reads its input exponentially fails here at once rather than
    /// running for years.
    fn parse_within_literal_budget(source: &str, budget: usize) -> Option<bool> {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    LITERAL_BUDGET.with(|b| b.set(Some(budget)));
                    if nesting_error(source).is_some() {
                        return false;
                    }
                    parse_checked(source, source).is_ok()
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
        // A string right after another, or holding a doubled quote, ends
        // where the grammar ends it (v0.25 mutation run).
        assert!(bracket_holds_a_comma("('', b)"));
        assert!(bracket_holds_a_comma("('it''s', b)"));
        assert!(!bracket_holds_a_comma("('it''s, b')"));
        assert_eq!(set_len(right("SELECT 'x' IN ('it''s', 'b')")), Some(2));
    }

    /// `expr` as a fully bracketed prefix form, so a test can pin how the
    /// parser grouped it.
    fn sexp(expr: &Expr) -> String {
        match expr {
            Expr::Wildcard => "*".into(),
            Expr::Column(name) => name.clone(),
            Expr::Literal(Literal::Integer(n)) => n.to_string(),
            Expr::Literal(Literal::String(s)) => format!("'{}'", s.value()),
            Expr::Literal(other) => format!("{other:?}"),
            Expr::Function(f) => format!(
                "{}({})",
                f.name,
                f.args.iter().map(sexp).collect::<Vec<_>>().join(" ")
            ),
            Expr::Window(w) => format!("{}(..) over", w.name),
            Expr::BinaryOp(op) => format!("({:?} {} {})", op.op, sexp(&op.left), sexp(&op.right)),
            Expr::UnaryOp(op) => format!("({:?} {})", op.op, sexp(&op.operand)),
            Expr::Paren(inner) => format!("[{}]", sexp(inner)),
            Expr::Between { value, low, high } => {
                format!("(Between {} {} {})", sexp(value), sexp(low), sexp(high))
            }
            Expr::Set(items) => format!(
                "{{{}}}",
                items.iter().map(sexp).collect::<Vec<_>>().join(" ")
            ),
            Expr::Attribute { operand, name } => format!("(. {} {name})", sexp(operand)),
            Expr::Subscript { operand, key } => format!("([] {} '{key}')", sexp(operand)),
        }
    }

    /// The grouping of `SELECT <expr>`.
    fn grouping(expr: &str) -> String {
        let query = format!("SELECT {expr}");
        match parse(&query).unwrap_or_else(|e| panic!("{query}: {e}")) {
            Query::Select(sel) => sexp(&sel.targets[0].expr),
            other => panic!("{query}: {other:?}"),
        }
    }

    /// Operator precedence, loosest first: `OR`, `AND`, `NOT`, the
    /// comparisons (`= != < <= > >= ~ !~ IN NOT IN BETWEEN`, then a postfix
    /// `IS [NOT] NULL`), `+ -`, `* / %`, unary `-`/`+`, and the postfix `.`
    /// and `[...]`. Binary operators associate to the left; a comparison
    /// takes one comparison operator, so `a = b = c` is no expression.
    #[test]
    fn test_parse_operator_precedence_and_associativity() {
        for (expr, expected) in [
            ("a OR b AND c", "(Or a (And b c))"),
            ("a AND b OR c", "(Or (And a b) c)"),
            ("a OR b OR c", "(Or (Or a b) c)"),
            ("a AND b AND c", "(And (And a b) c)"),
            ("NOT a AND b", "(And (Not a) b)"),
            ("NOT a OR b", "(Or (Not a) b)"),
            ("NOT NOT a", "(Not (Not a))"),
            ("NOT a = b", "(Not (Eq a b))"),
            ("a = b AND c != d", "(And (Eq a b) (Ne c d))"),
            ("a + b = c * d", "(Eq (Add a b) (Mul c d))"),
            ("a < b + 1", "(Lt a (Add b 1))"),
            ("a + b * c", "(Add a (Mul b c))"),
            ("a * b + c", "(Add (Mul a b) c)"),
            ("a - b - c", "(Sub (Sub a b) c)"),
            ("a - b + c", "(Add (Sub a b) c)"),
            ("a / b * c", "(Mul (Div a b) c)"),
            ("a % b + c", "(Add (Mod a b) c)"),
            ("a * (b + c)", "(Mul a [(Add b c)])"),
            ("-a * b", "(Mul (Neg a) b)"),
            ("--a", "(Neg (Neg a))"),
            ("-a.b", "(Neg (. a b))"),
            ("3--2", "(Sub 3 (Neg 2))"),
            ("a.b['k'].c", "(. ([] (. a b) 'k') c)"),
            ("a = b IS NULL", "(IsNull (Eq a b))"),
            ("a + 1 IS NOT NULL", "(IsNotNull (Add a 1))"),
            ("NOT a IS NULL", "(Not (IsNull a))"),
            (
                "a BETWEEN b + 1 AND c AND d",
                "(And (Between a (Add b 1) c) d)",
            ),
            ("a IN (1, 2) AND b", "(And (In a {1 2}) b)"),
            ("a NOT IN (1,) OR b", "(Or (NotIn a {1}) b)"),
            ("a IN b + c", "(In a (Add b c))"),
            ("a ~ 'x' OR b !~ 'y'", "(Or (Regex a 'x') (NotRegex b 'y'))"),
            ("a <= b", "(Le a b)"),
            ("a >= b", "(Ge a b)"),
            ("f(a + b, c) * 2", "(Mul f((Add a b) c) 2)"),
        ] {
            assert_eq!(grouping(expr), expected, "{expr}");
        }
        for expr in ["a = b = c", "a < b > c", "a IN (1, 2) IN (3, 4)"] {
            assert!(parse(&format!("SELECT {expr}")).is_err(), "{expr}");
        }
    }

    /// `n` subqueries, each in the FROM of the one around it.
    fn subqueries(n: usize) -> String {
        (0..n).fold("SELECT x".to_string(), |inner, _| {
            format!("SELECT x FROM ({inner})")
        })
    }

    /// Run `f` on a thread with `stack` bytes of stack.
    fn on_stack<T: Send>(stack: usize, f: impl FnOnce() -> T + Send) -> T {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(stack)
                .spawn_scoped(scope, f)
                .expect("spawn test thread")
                .join()
                .expect("test thread panicked")
        })
    }

    /// The stack the deepest query [`parse`] accepts must fit in, in this
    /// (unoptimized) test build. `parse` runs on the caller's stack, and a
    /// cargo-test or rayon worker thread has 2 MiB.
    const SMALL_STACK: usize = 1024 * 1024;

    /// Every bracketed shape at the deepest nesting the limits accept parses
    /// on [`SMALL_STACK`].
    #[test]
    fn test_parse_deepest_nesting_fits_a_small_stack() {
        let n = MAX_NESTING_DEPTH;
        let shapes = [
            format!("SELECT {}1{}", "(".repeat(n), ")".repeat(n)),
            format!("SELECT {}x{}", "abs(".repeat(n), ")".repeat(n)),
            format!("SELECT {}1{}", "1 IN (".repeat(n - 5), ", 2)".repeat(n - 5)),
            subqueries(n),
            format!(
                "SELECT x WHERE {}a = 1{}",
                "(NOT ".repeat(n / 2),
                ")".repeat(n / 2)
            ),
        ];
        for shape in shapes {
            let result = on_stack(SMALL_STACK, || parse(&shape).map(drop));
            assert!(result.is_ok(), "{}...: {result:?}", &shape[..60]);
        }
    }

    /// A subquery gives its recursion depth back when it ends, on every
    /// path the grammar retries: subqueries left open, which the grammar
    /// re-reads as it backtracks, up to the nesting limit, are an unclosed
    /// bracket and not a nesting past the limit (v0.25 mutation run:
    /// `depth -= 1` as `+= 1` or `/= 1` was not caught).
    #[test]
    fn test_parse_open_subqueries_are_unclosed_not_too_deep() {
        for open in [
            format!("{}SELECT *", "SELECT * FROM (".repeat(30)),
            "SELECT account FROM (".repeat(MAX_NESTING_DEPTH),
        ] {
            let err = parse(&open).expect_err("brackets left open");
            assert!(
                err.to_string().contains("expected ')' to close the '('"),
                "{err}"
            );
        }
        let closed = format!("{}SELECT *{}", "SELECT * FROM (".repeat(30), ")".repeat(30));
        assert!(parse(&closed).is_ok());
    }

    /// 10,000 nested brackets are refused with the nesting error, on a small
    /// stack: by the pre-scan in [`parse`], and by the grammar's own
    /// recursion bound when the grammar is handed them directly.
    #[test]
    fn test_parse_10000_nested_brackets_on_a_small_stack() {
        let n = 10_000;
        for query in [
            format!("SELECT {}1{}", "(".repeat(n), ")".repeat(n)),
            format!("SELECT {}x{}", "abs(".repeat(n), ")".repeat(n)),
            subqueries(n),
            format!("SELECT {}1{}", "1 IN (".repeat(n), ", 2)".repeat(n)),
        ] {
            for (via, result) in [
                ("parse", on_stack(SMALL_STACK, || parse(&query))),
                (
                    "grammar",
                    on_stack(SMALL_STACK, || parse_checked(&query, &query)),
                ),
            ] {
                let err = result.expect_err("nesting past the limit");
                assert!(
                    err.to_string().contains("nesting too deep"),
                    "{via}: {}...: {err}",
                    &query[..40]
                );
            }
        }
    }
}
