//! A BQL query generator driven by the fuzzer's bytes.
//!
//! Each byte is a choice: which statement, clause, operator, literal or
//! spacing comes next. Mutating the bytes mutates the query structurally, so
//! the fuzzer explores combinations of BQL constructs (and their spacing and
//! keyword case) rather than mostly invalid text. Choices past the end of the
//! input read as 0, the shortest option, so every input generates a query.
//!
//! It is the generator of the differential test the hand-written parser was
//! checked against the chumsky parser it replaced with.

/// The choices still to be made.
pub struct Choices<'a> {
    bytes: &'a [u8],
}

impl<'a> Choices<'a> {
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    /// A choice among `n` options.
    fn below(&mut self, n: usize) -> usize {
        match self.bytes.split_first() {
            Some((&b, rest)) => {
                self.bytes = rest;
                usize::from(b) % n
            }
            None => 0,
        }
    }

    /// True `pct` percent of the time.
    fn chance(&mut self, pct: usize) -> bool {
        self.below(100) >= 100 - pct
    }

    fn pick<'s>(&mut self, options: &[&'s str]) -> &'s str {
        options[self.below(options.len())]
    }
}

fn ws(c: &mut Choices<'_>) -> &'static str {
    c.pick(&[" ", " ", "", "  ", "\n", "\t", " /* c */ ", " \r\n "])
}

fn case(c: &mut Choices<'_>, keyword: &str) -> String {
    match c.below(4) {
        1 => keyword.to_lowercase(),
        2 => keyword
            .chars()
            .enumerate()
            .map(|(i, ch)| {
                if i % 2 == 0 {
                    ch.to_ascii_lowercase()
                } else {
                    ch
                }
            })
            .collect(),
        _ => keyword.to_string(),
    }
}

fn literal(c: &mut Choices<'_>) -> String {
    c.pick(&[
        "1",
        "42",
        "0",
        "2024",
        "1.5",
        ".5",
        "5.",
        "-3",
        "99999999999999999999",
        "1.00000000000000000000000000000001",
        "2024-01-01",
        "2024-13-01",
        "2024-02-30",
        "99999999999-01-01",
        "'abc'",
        "\"abc\"",
        "'it''s'",
        "\"a\"\"b\"",
        "''",
        "\"\"",
        "'(,)'",
        "TRUE",
        "false",
        "NULL",
        "'\\)'",
        "'Expenses:Food'",
        "123.456",
        "1e5",
        "0x10",
        "'unterminated",
        "\"open",
    ])
    .to_string()
}

fn ident(c: &mut Choices<'_>) -> String {
    c.pick(&[
        "account",
        "position",
        "date",
        "year",
        "number",
        "currency",
        "payee",
        "narration",
        "units",
        "cost",
        "meta",
        "entry",
        "tags",
        "flag",
        "ACCOUNT",
        "Total",
        "x",
        "_y",
        "café",
        "a1",
        "open",
        "close",
        "clear",
        "where",
        "order",
        "select",
        "by",
        "in",
        "not",
        "and",
        "or",
        "is",
        "between",
        "as",
        "over",
        "distinct",
        "from",
        "limit",
        "group",
        "pivot",
        "having",
        "asc",
        "desc",
        "on",
        "values",
    ])
    .to_string()
}

fn func(c: &mut Choices<'_>) -> String {
    c.pick(&[
        "sum",
        "count",
        "COUNT",
        "units",
        "cost",
        "min",
        "max",
        "first",
        "last",
        "abs",
        "meta",
        "root",
        "str",
        "convert",
        "coalesce",
        "DISTINCT",
        "NOT",
        "row_number",
    ])
    .to_string()
}

/// An expression, nested at most `depth` deeper.
fn expr(c: &mut Choices<'_>, depth: usize) -> String {
    if depth > 4 || c.below(10) < 3 {
        return match c.below(4) {
            0 => ident(c),
            1 => literal(c),
            2 => "*".to_string(),
            _ => ident(c),
        };
    }
    let d = depth + 1;
    match c.below(16) {
        0 | 1 => {
            let op = c.pick(&[
                "+", "-", "*", "/", "%", "=", "!=", "<", "<=", ">", ">=", "~", "!~", "AND", "OR",
                "and", "or", "=<", "<>", "==",
            ]);
            let sp = if op.chars().all(char::is_alphabetic) || c.chance(50) {
                " "
            } else {
                ""
            };
            format!("{}{sp}{op}{sp}{}", expr(c, d), expr(c, d))
        }
        2 => format!("({}{}{})", ws(c), expr(c, d), ws(c)),
        3 => {
            let inner = if c.chance(15) {
                if c.chance(50) { "* 1" } else { "*" }.to_string()
            } else {
                let n = c.below(4);
                let sep = format!("{},{}", ws(c), ws(c));
                (0..n).map(|_| expr(c, d)).collect::<Vec<_>>().join(&sep)
            };
            let over = if c.chance(15) {
                let partition = if c.chance(50) {
                    format!("PARTITION BY {}, {} ", ident(c), literal(c))
                } else {
                    String::new()
                };
                let order = if c.chance(50) {
                    format!("ORDER BY {} DESC", ident(c))
                } else {
                    String::new()
                };
                format!(" OVER ({partition}{order})")
            } else {
                String::new()
            };
            let gap = if c.chance(20) { " " } else { "" };
            format!("{}{gap}({inner}){over}", func(c))
        }
        4 => format!("{} {}", case(c, "NOT"), expr(c, d)),
        5 => format!("-{}", expr(c, d)),
        6 => format!("+{}", expr(c, d)),
        7 => {
            let n = 1 + c.below(3);
            let items: Vec<String> = (0..n).map(|_| expr(c, d)).collect();
            let trailing = if c.chance(30) { "," } else { "" };
            let op = c.pick(&["IN", "NOT IN", "in", "not  in"]);
            format!("{} {op} ({}{trailing})", expr(c, d), items.join(", "))
        }
        8 => format!("{} IN {}", expr(c, d), expr(c, d)),
        9 => format!(
            "{} {} {} {} {}",
            expr(c, d),
            case(c, "BETWEEN"),
            expr(c, d),
            case(c, "AND"),
            expr(c, d)
        ),
        10 => {
            let suffix = c.pick(&["IS NULL", "IS NOT NULL", "is null", "IS  NOT NULL", "IS"]);
            format!("{} {suffix}", expr(c, d))
        }
        11 => format!("{}{}.{}{}", expr(c, d), ws(c), ws(c), ident(c)),
        12 => format!("{}[{}]", expr(c, d), literal(c)),
        13 => {
            let signs = c.pick(&["--", "-+", "+-", "++", "- -", "+ "]);
            format!("{signs}{}", expr(c, d))
        }
        _ => {
            let op = c.pick(&["+", "*", "-"]);
            format!("{} {op} {}", expr(c, d), expr(c, d))
        }
    }
}

fn from_clause(c: &mut Choices<'_>, depth: usize) -> String {
    let mut s = format!(" {} ", case(c, "FROM"));
    match c.below(6) {
        0 => s.push_str(c.pick(&[
            "#postings",
            "#prices",
            "#entries",
            "MyTable",
            "Assets:Bank",
            "open",
            "CLEAR",
        ])),
        1 if depth < 3 => s.push_str(&format!("({})", select(c, depth + 1))),
        _ => {
            let mut parts = Vec::new();
            if c.chance(40) {
                let date = c.pick(&["2024-01-01", "2024-1-1", "x"]);
                parts.push(format!("{} ON {date}", case(c, "OPEN")));
            }
            if c.chance(40) {
                let close = c.pick(&[
                    "CLOSE",
                    "CLOSE ON 2024-12-31",
                    "CLOSE 2024-03-01",
                    "close on",
                ]);
                parts.push(close.to_string());
            }
            if c.chance(30) {
                parts.push(case(c, "CLEAR"));
            }
            let filter = expr(c, 2);
            let at = c.below(parts.len() + 2);
            if at <= parts.len() {
                parts.insert(at, filter);
            }
            s.push_str(&parts.join(" "));
        }
    }
    s
}

fn select(c: &mut Choices<'_>, depth: usize) -> String {
    let mut s = case(c, "SELECT");
    s.push(' ');
    if c.chance(15) {
        s.push_str(&case(c, "DISTINCT"));
        s.push(' ');
    }
    let n = 1 + c.below(3);
    let mut targets = Vec::with_capacity(n);
    for _ in 0..n {
        let target = if c.chance(15) {
            "*".to_string()
        } else {
            expr(c, 1)
        };
        targets.push(if c.chance(20) {
            let alias = c.pick(&["total", "\"Net Worth\"", "\"a\"\"b\"", "x", "\"\""]);
            format!("{target} {} {alias}", case(c, "AS"))
        } else {
            target
        });
    }
    let sep = format!("{},{}", ws(c), ws(c));
    s.push_str(&targets.join(&sep));
    if c.chance(40) {
        s.push_str(&from_clause(c, depth));
    }
    if c.chance(40) {
        let gap = if c.chance(90) { " " } else { "\n" };
        s.push_str(&format!("{gap}{} {}", case(c, "WHERE"), expr(c, 1)));
    }
    if c.chance(25) {
        s.push_str(&format!(" {} BY {}", case(c, "GROUP"), expr(c, 2)));
    }
    if c.chance(10) {
        s.push_str(&format!(" HAVING {}", expr(c, 2)));
    }
    if c.chance(25) {
        let direction = c.pick(&["", "ASC", "desc", "DESC, x"]);
        s.push_str(&format!(" ORDER BY {} {direction}", expr(c, 2)));
    }
    if c.chance(10) {
        s.push_str(&format!(" PIVOT BY {}, {}", ident(c), ident(c)));
    }
    if c.chance(20) {
        let n = c.pick(&["10", "0", "99999999999999999999", "x", "-1"]);
        s.push_str(&format!(" LIMIT {n}"));
    }
    s
}

/// A whole query.
pub fn query(c: &mut Choices<'_>) -> String {
    let body = match c.below(10) {
        0 => {
            let mut s = case(c, "BALANCES");
            if c.chance(50) {
                s.push_str(" AT cost");
            }
            if c.chance(50) {
                s.push_str(&from_clause(c, 2));
            }
            if c.chance(40) {
                s.push_str(" WHERE account ~ 'Assets'");
            }
            s
        }
        1 => {
            let mut s = case(c, "JOURNAL");
            if c.chance(60) {
                s.push_str(" 'Assets:Bank'");
            }
            if c.chance(40) {
                s.push_str(" AT units");
            }
            if c.chance(40) {
                s.push_str(&from_clause(c, 2));
            }
            s
        }
        2 => {
            let mut s = case(c, "PRINT");
            if c.chance(60) {
                s.push_str(&from_clause(c, 2));
            }
            s
        }
        3 => {
            let mut s = format!("CREATE TABLE {}", ident(c));
            if c.chance(50) {
                s.push_str(" (a int, b, c string)");
            }
            if c.chance(50) {
                s.push_str(&format!(" AS {}", select(c, 2)));
            }
            s
        }
        4 => {
            let mut s = format!("INSERT INTO {}", ident(c));
            if c.chance(50) {
                s.push_str(" (a, b)");
            }
            if c.chance(50) {
                s.push_str(&format!(
                    " VALUES ({}, {}), ({})",
                    expr(c, 2),
                    expr(c, 2),
                    expr(c, 3)
                ));
            } else {
                s.push(' ');
                s.push_str(&select(c, 2));
            }
            s
        }
        _ => select(c, 0),
    };
    let lead = if c.chance(10) { "  " } else { "" };
    let tail = c.pick(&["", "", "", ";", " ;", "  ", "; x", ")"]);
    format!("{lead}{body}{tail}")
}
