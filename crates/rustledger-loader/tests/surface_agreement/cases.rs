// Ledgers on which every diagnostic surface must report the same findings
// (#2937, #2949): `rledger check`, WASM (`validateSource`, `ParsedLedger`,
// `Ledger.fromFiles`), the FFI component (`validate`, `load`, `validate-file`,
// `load-file`) and the LSP.
//
// Shared, through `include!`, by the drift-guard test of each surface:
//
// - `rustledger/tests/surface_agreement_test.rs` (`rledger check --format json`),
// - `rustledger-wasm/tests/wasm_surface_agreement.rs` (`validateSource`,
//   `ParsedLedger`, `Ledger.fromFiles`, the last two also from cache),
// - `rustledger-ffi-component` (`validate`, `load`, `validate-file`,
//   `load-file`),
// - `rustledger-lsp` (`all_diagnostics`).
//
// Each surface must report exactly `findings`, in any order: the same code,
// on the same 1-based line, with a message starting with the given text.
// The expected findings are bean-check 3.2.3's:
//
// - bean-check does not flag closing an account that still holds a balance,
//   with or without `auto_accounts` / `currency_accounts`; `check` stays
//   silent on E1004 to match it, and `rledger lint closed-nonempty` reports
//   it (`ErrorCode::is_advisory_only`). The FFI, WASM and LSP reported it.
// - bean-check reports an ambiguous STRICT reduction AND the balance
//   assertion that fails after it, the refused transaction left out of the
//   balance (`-2100 USD`). WASM skipped validation after the booking error.
//   (bean-check places the booking error on the transaction's line, 14;
//   every rledger surface places it on the posting's, 15, #2330.)
// - bean-check reports a syntax error AND validates the entries that did
//   parse: the unbalanced transaction (`Transaction does not balance: (10
//   USD)`) and the balance assertion after it (`accumulated 100 USD`), with
//   the error on the same lines (8, 4, 10) as `check`. WASM, the FFI and the
//   LSP validated nothing after a parse error (#2949).
// - bean-check drops a transaction that holds an invalid token, so it checks
//   no balance there: the token is the transaction's one error. rledger keeps
//   the transaction under error recovery without the price or cost after the
//   token, and reported two `E3001` beside the token's parse error (#2954).
//   A transaction with no invalid token still has its residual reported.
// - A line a mid-file BOM starts, right where a transaction's postings go on,
//   is beancount's invalid token, so the statement is discarded whole and the
//   lines after it are no errors: the BOM is the one error there. rledger
//   ended the block at that line, kept the transaction with the postings
//   above it, reported its residual (`E3001`), and an orphan `P0012` for each
//   posting after the line (#2956). After a blank line the transaction is
//   complete in beancount too, so its residual is reported, and so it is
//   when the BOMs start an account (`<BOM>Assets:A`), where beancount's
//   grammar reduces the transaction before it fails at that account.
// - bean-check balances a `@@` total against its amount as written: `42.30
//   USD @@ 5641 MR` against `-5641 MR` balances, and against `-5640 MR` is
//   off by `1 MR`. `check` validates the total before the loader turns it
//   into a per-unit price; WASM's and the FFI's source surfaces validated the
//   finalized stream, so the exact balance check weighed the rounded per-unit
//   quotient and reported a `-3.40E-25 MR` residual on the first (#3604).
// - So it is for a line led by any other token beancount's lexer rejects
//   (`$x`, `x`, `2024-13-45`, `1,50`, `T@`), right after the transaction's
//   block: beancount discards the transaction and reports only the token,
//   where rledger reported its residual too (#2976).
// - So it is for any parse error on the transaction's own lines (an
//   indented `2024-13-45`), and for a column-0 directive whose date is no
//   calendar date right after the block, which builds no directive and so
//   was outside the transaction's span when it ends the file. A tag line
//   after the first posting is beancount's builder's error, not its
//   grammar's: the transaction is kept and its residual reported (#2987).

/// One finding every surface must report.
#[allow(dead_code)] // each surface reads the fields it needs
pub struct Finding {
    /// The diagnostic code (`E2001`, ...).
    pub code: &'static str,
    /// The 1-based line it is reported on.
    pub line: u32,
    /// The start of its message.
    pub message: &'static str,
}

/// One ledger and the findings every surface must report for it.
#[allow(dead_code)] // each surface reads the fields it needs
pub struct SurfaceCase {
    /// What the ledger shows, named in a failing assertion.
    pub name: &'static str,
    /// The ledger's text.
    pub source: &'static str,
    /// Exactly the findings reported, in any order.
    pub findings: &'static [Finding],
    /// Whether the ledger closes an account with a balance, which the
    /// validator raises (E1004) and no surface reports: `rledger lint
    /// closed-nonempty` must find it, so the case is not passing vacuously.
    pub closes_nonempty: bool,
    /// The narrations of the transactions booking refuses, in order, each
    /// beside the error that refused it.
    pub refused: &'static [&'static str],
}

/// The cases.
#[allow(dead_code)] // not every including test runs every case
pub const SURFACE_CASES: &[SurfaceCase] = &[
    SurfaceCase {
        name: "close with a balance",
        source: "2024-01-01 open Assets:Bank
2024-01-01 open Equity:Opening

2024-01-02 * \"fund\"
  Assets:Bank      100 USD
  Equity:Opening

2024-02-01 close Assets:Bank
",
        findings: &[],
        closes_nonempty: true,
        refused: &[],
    },
    SurfaceCase {
        name: "close with a balance under auto_accounts",
        source: "plugin \"beancount.plugins.auto_accounts\"

2024-01-02 * \"fund\"
  Assets:Bank      100 USD
  Equity:Opening

2024-02-01 close Assets:Bank
",
        findings: &[],
        closes_nonempty: true,
        refused: &[],
    },
    SurfaceCase {
        name: "close with a balance under currency_accounts",
        source: "plugin \"beancount.plugins.currency_accounts\" \"Equity:CurrencyAccounts\"

2024-01-01 open Assets:Bank
2024-01-01 open Assets:Euro
2024-01-01 open Equity:Opening

2024-01-02 * \"fund\"
  Assets:Bank      100 USD
  Equity:Opening

2024-01-03 * \"fx\"
  Assets:Euro      90 EUR @ 1.10 USD
  Assets:Bank     -99 USD

2024-02-01 close Assets:Bank
",
        findings: &[],
        closes_nonempty: true,
        refused: &[],
    },
    SurfaceCase {
        name: "validation after a STRICT booking error",
        source: "option \"booking_method\" \"STRICT\"

2024-01-01 open Assets:Stock
2024-01-01 open Assets:Cash

2024-01-01 * \"buy\"
  Assets:Stock   10 HOOL {100 USD}
  Assets:Cash

2024-01-02 * \"buy\"
  Assets:Stock   10 HOOL {110 USD}
  Assets:Cash

2024-01-03 * \"sell\"
  Assets:Stock   -5 HOOL {}
  Assets:Cash   500 USD

2024-01-04 balance Assets:Cash 0 USD
",
        findings: &[
            Finding {
                code: "E4003",
                line: 15,
                message: "Ambiguous lot match for HOOL: 2 lots match in Assets:Stock",
            },
            Finding {
                code: "E2001",
                line: 18,
                message: "Balance failed for Assets:Cash: expected 0 USD, got -2100 USD (2100 USD too little)",
            },
        ],
        closes_nonempty: false,
        refused: &["sell"],
    },
    SurfaceCase {
        name: "validation after a parse error",
        source: "2024-01-01 open Assets:Bank
2024-01-01 open Equity:Opening

2024-01-02 * \"fund\"
  Assets:Bank      100 USD
  Equity:Opening  -90 USD

garbage

2024-01-04 balance Assets:Bank 0 USD
",
        findings: &[
            Finding {
                code: "P0012",
                line: 8,
                message: "parse error: unexpected input",
            },
            Finding {
                code: "E3001",
                line: 4,
                message: "Transaction does not balance: residual 10 USD",
            },
            Finding {
                code: "E2001",
                line: 10,
                message: "Balance failed for Assets:Bank: expected 0 USD, got 100 USD (100 USD too much)",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    // beancount's grammar discards a transaction whose posting holds a number
    // its lexer rejects (`1,23`) and a `balance` whose tolerance stands after
    // its currency: each statement's one error is its parse error, and
    // beancount checks neither. rledger kept both under error recovery and
    // reported a residual (E3001) and a tolerance failure (E2002) beside it.
    // The error oracle's reduction trace says which statements beancount
    // drops (`beancount_drops_directive`).
    SurfaceCase {
        name: "no balance check for a transaction holding a misgrouped number",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B

2024-01-02 * \"x\"
  Assets:A  1,23 USD
  Assets:B  -1.23 USD
",
        findings: &[Finding {
            code: "P0012",
            line: 5,
            message: "parse error: unexpected trailing tokens after posting amount",
        }],
        closes_nonempty: false,
        refused: &[],
    },
    // A transaction beancount's grammar discards moves no inventory there
    // either (casc3): the `balance` after it sees `Assets:A` without its
    // posting, so it holds. rledger kept the posting under error recovery
    // and reported the balance failing (E2001) beside the parse error. Only
    // a transaction holding a parse error is asked about, so each surface
    // hands the validator where its parse errors are.
    SurfaceCase {
        name: "a transaction beancount's grammar discards moves no inventory",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-02 * \"x\"
  Assets:A  1 $ USD
  Assets:B  -1 USD
2024-01-03 balance Assets:A 0 USD
",
        findings: &[Finding {
            code: "P0012",
            line: 4,
            message: "parse error: unexpected input",
        }],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "no balance check for a balance beancount's grammar discards",
        source: "2024-01-01 open Assets:A
2024-01-02 balance Assets:A 1 USD ~ 0.1
",
        findings: &[Finding {
            code: "P0012",
            line: 2,
            message: "parse error: unexpected \"~\" in the balance directive",
        }],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "no balance check for a transaction holding an invalid token",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B

2024-01-02 * \"cost after a control character\"
  Assets:A  1 HOOL \u{11}{2 USD}
  Assets:B  -2 USD

2024-01-03 * \"price after an invalid run\"
  Assets:A  1 HOOL $x@ 2 USD
  Assets:B  -2 USD

2024-01-04 * \"total price after a BOM\"
  Assets:A  1 HOOL \u{feff}@@ 2 USD
  Assets:B  -2 USD

2024-01-05 * \"cost glued to a BOM\"
  Assets:A  1 HOOL\u{feff}{2 USD}
  Assets:B  -2 USD

2024-01-06 * \"unbalanced, no invalid token\"
  Assets:A  1 USD
  Assets:B  -2 USD
",
        findings: &[
            Finding {
                code: "P0012",
                line: 5,
                message: "parse error: unexpected input",
            },
            Finding {
                code: "P0012",
                line: 9,
                message: "parse error: unexpected input",
            },
            Finding {
                code: "P0026",
                line: 13,
                message: "Invalid token: UTF-8 BOM",
            },
            Finding {
                code: "P0026",
                line: 17,
                message: "Invalid token: UTF-8 BOM",
            },
            Finding {
                code: "E3001",
                line: 20,
                message: "Transaction does not balance: residual -1 USD",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "a line a BOM starts discards the transaction it breaks into",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B

2024-01-02 * \"broken by a BOM line\"
  Assets:A  1 USD
  Assets:B  -2 USD
\u{feff}  kk: \"v\"
  Assets:A  1 USD

2024-01-03 * \"complete before a blank line\"
  Assets:A  1 USD
  Assets:B  -2 USD

\u{feff}  kk: \"v\"
  Assets:A  1 USD
",
        findings: &[
            Finding {
                code: "P0026",
                line: 7,
                message: "Invalid token: UTF-8 BOM",
            },
            Finding {
                code: "E3001",
                line: 10,
                message: "Transaction does not balance: residual -1 USD",
            },
            Finding {
                code: "P0026",
                line: 14,
                message: "Invalid token: UTF-8 BOM",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "a BOM-led account after a transaction keeps its residual",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B

2024-01-02 * \"kept before a BOM-led account\"
  Assets:A  1 USD
  Assets:B  -2 USD
\u{feff}Assets:A 1 USD
",
        findings: &[
            Finding {
                code: "E3001",
                line: 4,
                message: "Transaction does not balance: residual -1 USD",
            },
            Finding {
                code: "P0026",
                line: 7,
                message: "Invalid token: UTF-8 BOM",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "a column-0 invalid token after a transaction discards its residual",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B

2024-01-02 * \"discarded before an invalid token\"
  Assets:A  1 USD
  Assets:B  -2 USD
$x

2024-01-03 * \"complete before a blank line\"
  Assets:A  1 USD
  Assets:B  -2 USD

$x
",
        findings: &[
            Finding {
                code: "P0012",
                line: 7,
                message: "parse error: unexpected input",
            },
            Finding {
                code: "E3001",
                line: 9,
                message: "Transaction does not balance: residual -1 USD",
            },
            Finding {
                code: "P0012",
                line: 13,
                message: "parse error: unexpected input",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "a parse error on a transaction's lines, or an invalid-date directive after it, discards its residual",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B

2024-01-02 * \"discarded at an indented invalid date\"
  Assets:A  1 USD
  Assets:B  -2 USD
  2024-13-45

2024-01-03 * \"kept: a tag line after a posting\"
  Assets:A  1 USD
  Assets:B  -2 USD
  #t

2024-01-04 * \"discarded before an invalid-date directive\"
  Assets:A  1 USD
  Assets:B  -2 USD
2024-02-30 open Assets:C
",
        findings: &[
            Finding {
                code: "P0015",
                line: 7,
                message: "invalid date: month 13 out of range",
            },
            Finding {
                code: "E3001",
                line: 9,
                message: "Transaction does not balance: residual -1 USD",
            },
            Finding {
                code: "P0012",
                line: 12,
                message: "parse error: tags and links are not allowed after a transaction's first posting (`#t`); write them on the header line or on a line before the first posting",
            },
            Finding {
                code: "P0015",
                line: 17,
                message: "invalid date: day 30 out of range for 2024-02",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "two elided postings are one E3002, on the posting beancount names, which is the booking failure refusing the transaction",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Assets:C

2024-01-02 * \"two fully elided: the last one\"
  Assets:A  1 USD
  Assets:B
  Assets:C

2024-01-03 * \"two in one currency: the first one\"
  Assets:A  1 USD
  Assets:B  USD
  Assets:C  USD
",
        findings: &[
            Finding {
                code: "E3002",
                line: 8,
                message: "Transaction has 2 postings with missing amounts; at most one is allowed",
            },
            Finding {
                code: "E3002",
                line: 12,
                message: "Transaction has multiple postings with missing amounts in the same currency (2 in USD)",
            },
        ],
        closes_nonempty: false,
        refused: &["two fully elided: the last one", "two in one currency: the first one"],
    },
    SurfaceCase {
        name: "an E3002 on a transaction that still books is reported from the postings as written",
        source: "2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Assets:C
2024-01-01 open Assets:D

2024-01-02 * \"a cost-bearing posting beside an elided one\"
  Assets:B  10 USD
  Assets:C  HOOL {2 USD}
  Assets:C

2024-01-03 * \"two currencies and two fully elided postings\"
  Assets:A  1 USD
  Assets:B  2 EUR
  Assets:C
  Assets:D

2024-01-04 * \"an elided amount in a currency beside a fully elided posting\"
  Assets:A  1 USD
  Assets:B  USD
  Assets:C
",
        findings: &[
            Finding {
                code: "E3002",
                line: 8,
                message: "Transaction has 2 postings with missing amounts; at most one is allowed",
            },
            Finding {
                code: "E3002",
                line: 15,
                message: "Transaction has 2 postings with missing amounts; at most one is allowed",
            },
            Finding {
                code: "E3002",
                line: 19,
                message: "Transaction has 2 postings with missing amounts; at most one is allowed",
            },
        ],
        closes_nonempty: false,
        refused: &[],
    },
    SurfaceCase {
        name: "a total price whose per-unit quotient does not terminate",
        source: "2018-01-01 open Assets:Test

2018-03-20 * \"balances as written\"
  Assets:Test   42.30 USD @@ 5641 MR
  Assets:Test   -5641 MR

2018-03-21 * \"off by one MR\"
  Assets:Test   42.30 USD @@ 5641 MR
  Assets:Test   -5640 MR
",
        findings: &[Finding {
            code: "E3001",
            line: 7,
            message: "Transaction does not balance",
        }],
        closes_nonempty: false,
        refused: &[],
    },
];
