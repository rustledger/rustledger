//! The error each refused query gets from the hand-written BQL parser
//! (#3314): message and position, pinned exactly.
//!
//! The parser was checked against the chumsky parser it replaced on millions
//! of queries when it was written, but in-tree only a few messages were
//! pinned: a mutation run before 0.25 found that the error machinery
//! (`Input::add_alt`'s merging of expectations, the `Pattern` names, the
//! statement-keyword narrowing of #2830, the operand refusals, `separated`'s
//! minimum count) could be broken without any test noticing. Each query here
//! is the shortest one of the parser's fuzz seeds (and their prefixes) that
//! gives its shape of message, plus the queries that told each surviving
//! mutant apart from the parser.

use rustledger_query::parse;

/// `(query, format!("{:?}", parse(query)))`.
const PINS: &[(&str, &str)] = &[
    (
        "*'/ (a é \"/*",
        r#"Err(ParseError { kind: SyntaxError("found '*' expected identifier"), position: 0 })"#,
    ),
    (
        "BALANCES WHERE narration = 'odd')",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ''', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', ';', or end of input"), position: 32 })"#,
    ),
    (
        "BALANCES WHERE N)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '(', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ';', or end of input"), position: 16 })"#,
    ),
    (
        "BALANCES WHERE sum(*))",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ';', or end of input"), position: 21 })"#,
    ),
    (
        "B",
        r#"Err(ParseError { kind: SyntaxError("unexpected token 'B'"), position: 0 })"#,
    ),
    (
        "CREATE)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', or '\n'"), position: 6 })"#,
    ),
    (
        "CREATE",
        r"Err(ParseError { kind: UnexpectedEof, position: 6 })",
    ),
    (
        "CREATE TABLE b)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '(', ';', or end of input"), position: 14 })"#,
    ),
    (
        "CREATE  x",
        r#"Err(ParseError { kind: SyntaxError("unexpected token 'x'"), position: 8 })"#,
    ),
    (
        "#",
        r#"Err(ParseError { kind: SyntaxError("found '#' expected identifier"), position: 0 })"#,
    ),
    ("", r"Err(ParseError { kind: UnexpectedEof, position: 0 })"),
    (
        "INSERT ",
        r"Err(ParseError { kind: UnexpectedEof, position: 7 })",
    ),
    (
        "INSERT INTO nums VALUES (3),)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', or '('"), position: 28 })"#,
    ),
    (
        "INSERT INTO t VALUES )",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '(', ';', or end of input"), position: 21 })"#,
    ),
    (
        "JOURNAL 'Assets')",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ''', ' ', '\t', '\r', '\n', ';', or end of input"), position: 16 })"#,
    ),
    (
        "JOURNAL \"Cash\")",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', ';', or end of input"), position: 14 })"#,
    ),
    (
        "\n\"\"",
        r#"Err(ParseError { kind: SyntaxError("found '\"' expected identifier"), position: 1 })"#,
    ),
    (
        "\n\n\n \na\"\n' \"'",
        r#"Err(ParseError { kind: SyntaxError("unexpected token 'a\"'"), position: 5 })"#,
    ),
    (
        "PRINT)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', ';', or end of input"), position: 5 })"#,
    ),
    (
        "SELECT 0)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 8 })"#,
    ),
    (
        "SELECT 1 < 2)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', ',', ';', or end of input"), position: 12 })"#,
    ),
    (
        "SELECT 1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (1 IN (",
        r#"Err(ParseError { kind: SyntaxError("expression nesting too deep (exceeds maximum of 720)"), position: 342 })"#,
    ),
    (
        "SELECT .5)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 9 })"#,
    ),
    (
        "SELECT +6)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '*', '/', '%', '+', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 9 })"#,
    ),
    (
        "SELECT +abs(-2))",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 15 })"#,
    ),
    (
        "SELECT \"account\" AS \"acct\")",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '\"', ' ', '\t', '\r', '\n', ',', ';', or end of input"), position: 26 })"#,
    ),
    (
        "SELECT account WHERE account ~ \"Food\")",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', ';', or end of input"), position: 37 })"#,
    ),
    (
        "SELECT account WHERE 'Assets:Bank')",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ''', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ';', or end of input"), position: 34 })"#,
    ),
    (
        "SELECT A)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '(', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 8 })"#,
    ),
    (
        "SELECT +a)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '(', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 9 })"#,
    ),
    (
        "SELECT * AS d)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', ',', ';', or end of input"), position: 13 })"#,
    ),
    (
        "SELECT AVG(,",
        r#"Err(ParseError { kind: SyntaxError("found ',' expected identifier, '*', ' ', '\t', '\r', '\n', or ')'"), position: 11 })"#,
    ),
    (
        "SELECT AVG(n`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected identifier, ' ', '\t', '\r', '\n', '(', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', or ')'"), position: 12 })"#,
    ),
    (
        "SELECT count(*1)",
        r#"Err(ParseError { kind: SyntaxError("expected ')' after the '*': it stands alone in a call such as count(*)"), position: 14 })"#,
    ),
    (
        "SELECT count(*1,",
        r#"Err(ParseError { kind: SyntaxError("found ',' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', '!', '<', '>', '=', '~', or ')'"), position: 15 })"#,
    ),
    (
        "SELECT count(* (1),",
        r#"Err(ParseError { kind: SyntaxError("found ',' expected ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', or ')'"), position: 18 })"#,
    ),
    (
        "SELECT count(* +",
        r#"Err(ParseError { kind: SyntaxError("found '+' expected identifier, ' ', '\t', '\r', '\n', ',', or ')'"), position: 15 })"#,
    ),
    (
        "SELECT count(*) WHERE TRUE)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ';', or end of input"), position: 26 })"#,
    ),
    (
        "SELECT date WHERE length(* x,",
        r#"Err(ParseError { kind: SyntaxError("found ',' expected identifier, ' ', '\t', '\r', '\n', '(', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', or ')'"), position: 28 })"#,
    ),
    (
        "SELECT ++*",
        r#"Err(ParseError { kind: SyntaxError("a '+' sign takes a bare value, not another sign after it"), position: 8 })"#,
    ),
    (
        "SELECT (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((",
        r#"Err(ParseError { kind: SyntaxError("expression nesting too deep (exceeds maximum of 60)"), position: 67 })"#,
    ),
    (
        "SELECT )",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, or '*'"), position: 7 })"#,
    ),
    (
        "  SELECT ,",
        r#"Err(ParseError { kind: SyntaxError("found ',' expected identifier, or '*'"), position: 9 })"#,
    ),
    (
        "SELECT *)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', ',', ';', or end of input"), position: 8 })"#,
    ),
    (
        "SELECT '')",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ''', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 9 })"#,
    ),
    (
        "SELECT *;)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', or end of input"), position: 9 })"#,
    ),
    (
        "SELECT *!",
        r#"Err(ParseError { kind: SyntaxError("'*' is not a value: it stands only for the whole target list, or alone in a call such as count(*)"), position: 7 })"#,
    ),
    (
        "SELECT ",
        r"Err(ParseError { kind: UnexpectedEof, position: 7 })",
    ),
    (
        "  SELECT ",
        r"Err(ParseError { kind: UnexpectedEof, position: 9 })",
    ),
    (
        "SELECT foo('bar'`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected ''', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', or ')'"), position: 16 })"#,
    ),
    (
        "SELECT * FROM CLEAR year = 2024 CLEAR",
        r#"Err(ParseError { kind: SyntaxError("a FROM modifier (OPEN ON, CLOSE, CLEAR) is given twice"), position: 14 })"#,
    ),
    (
        "SELECT int(0`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', '!', '<', '>', '=', '~', ',', or ')'"), position: 12 })"#,
    ),
    (
        "SELECT int(0.`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', or ')'"), position: 13 })"#,
    ),
    (
        "SELECT * LIMIT 1)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ', '\t', '\r', '\n', ';', or end of input"), position: 16 })"#,
    ),
    (
        "SELECT * LIMIT )",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '0', '1', '2', '3', '4', '5', '6', '7', '8', or '9'"), position: 15 })"#,
    ),
    (
        "SELECT max(number > 0`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', ',', or ')'"), position: 21 })"#,
    ),
    (
        "SELECT narration WHERE 5)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', '!', '<', '>', '=', '~', ';', or end of input"), position: 24 })"#,
    ),
    (
        "SELECT narration WHERE 5 NOT IN m)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '(', '.', '[', '*', '/', '%', '+', '-', ';', or end of input"), position: 33 })"#,
    ),
    (
        "SELECT neg(NULL`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected identifier, ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', or ')'"), position: 15 })"#,
    ),
    (
        "SELECT 'note' IN m)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '(', '.', '[', '*', '/', '%', '+', '-', ',', ';', or end of input"), position: 18 })"#,
    ),
    (
        "SELECT NULL)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected identifier, ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 11 })"#,
    ),
    (
        "SELECT payee = 'Other')",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ''', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', ',', ';', or end of input"), position: 22 })"#,
    ),
    (
        "SELECT sum(*`",
        r#"Err(ParseError { kind: SyntaxError("found '`' expected ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', or ')'"), position: 12 })"#,
    ),
    (
        "SELECT * WHERE x = 42.)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', ';', or end of input"), position: 22 })"#,
    ),
    (
        "SELECT * WHERE x = 4)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '.', ' ', '\t', '\r', '\n', '[', '*', '/', '%', '+', ';', or end of input"), position: 20 })"#,
    ),
    (
        "SELECT ++* x",
        r#"Err(ParseError { kind: SyntaxError("a '+' sign takes a bare value, not another sign after it"), position: 8 })"#,
    ),
    (
        "SELECT \"x\")",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', '!', '<', '>', '=', '~', ',', ';', or end of input"), position: 10 })"#,
    ),
    (
        "SELECT x[)",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '\"', or '''"), position: 9 })"#,
    ),
    (
        "SELECT 'x' IN ('a,b'))",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ' ', '\t', '\r', '\n', '.', '[', '*', '/', '%', '+', '-', ',', ';', or end of input"), position: 21 })"#,
    ),
    (
        "SELECT x['k')",
        r#"Err(ParseError { kind: SyntaxError("found ')' expected ''', ' ', '\t', '\r', '\n', or ']'"), position: 12 })"#,
    ),
    (
        "SELECT x['k' x",
        r#"Err(ParseError { kind: SyntaxError("found 'x' expected ' ', '\t', '\r', '\n', or ']'"), position: 13 })"#,
    ),
];

#[test]
fn test_parse_refused_queries_keep_their_message_and_position() {
    let wrong: Vec<String> = PINS
        .iter()
        .filter_map(|&(query, want)| {
            let got = format!("{:?}", parse(query));
            (got != want).then(|| format!("{query:?}\n  got:  {got}\n  want: {want}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
