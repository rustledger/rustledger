//! Each operation on hand-written files, pinned to the exact output: what
//! the edit writes, and that the odd formatting around it survives.

use rustledger_core::{Amount, Directive, MetaValue};
use rustledger_edit::beancount::BeancountEdit;
use rustledger_edit::{At, Beancount, ByteOffset, Edit, EditError, Edited, Line, Side, apply};

const LEDGER: &str = "\
; header comment
option \"title\" \"Books\"

2024-01-01 open Assets:Bank\t\tUSD ; opened
  bank: \"First\"

; lunch, paid by card
2024-01-02 *   \"Cafe\" \"Lunch\"  ; trailing
\tid: \"t-1\"
\tAssets:Bank     -12.50 USD ; card
    ; a body comment
\tExpenses:Food
2024-01-03 balance Assets:Bank  -12.50 USD
";

fn edit_at(source: &str, line: usize, edit: &BeancountEdit) -> Result<Edited, EditError> {
    apply(&Beancount::default(), source, At::Entry(Line(line)), edit)
}

fn directive(text: &str) -> Directive {
    rustledger_parser::parse(text).directives[0].value.clone()
}

fn amount(n: i64, scale: u32, currency: &str) -> Amount {
    Amount::new(rust_decimal::Decimal::new(n, scale), currency)
}

#[test]
fn test_set_meta_rewrites_an_existing_value_in_place() {
    let edited = edit_at(
        LEDGER,
        9,
        &Edit::SetMeta {
            key: "id".into(),
            value: MetaValue::String("t-2".into()),
        },
    )
    .unwrap();
    assert_eq!(edited.text, LEDGER.replace("\"t-1\"", "\"t-2\""));
}

#[test]
fn test_set_meta_adds_a_line_with_the_entrys_indent() {
    let edited = edit_at(
        LEDGER,
        8,
        &Edit::SetMeta {
            key: "receipt".into(),
            value: MetaValue::Bool(true),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        LEDGER.replace("\tid: \"t-1\"\n", "\tid: \"t-1\"\n\treceipt: TRUE\n")
    );
}

#[test]
fn test_set_meta_without_metadata_goes_after_the_header_line() {
    let edited = edit_at(
        LEDGER,
        13,
        &Edit::SetMeta {
            key: "statement".into(),
            value: MetaValue::String("jan.pdf".into()),
        },
    )
    .unwrap();
    assert_eq!(edited.text, format!("{LEDGER}  statement: \"jan.pdf\"\n"));
}

#[test]
fn test_set_meta_invalid_key_is_refused() {
    let err = edit_at(
        LEDGER,
        4,
        &Edit::SetMeta {
            key: "Bad Key".into(),
            value: MetaValue::Bool(true),
        },
    )
    .unwrap_err();
    assert_eq!(err, EditError::InvalidKey("Bad Key".into()));
}

#[test]
fn test_remove_meta_removes_only_its_line() {
    let edited = edit_at(LEDGER, 5, &Edit::RemoveMeta { key: "bank".into() }).unwrap();
    assert_eq!(edited.text, LEDGER.replace("  bank: \"First\"\n", ""));
    let err = edit_at(LEDGER, 5, &Edit::RemoveMeta { key: "nope".into() }).unwrap_err();
    assert_eq!(err, EditError::KeyNotFound("nope".into()));
}

#[test]
fn test_set_posting_amount_rewrites_the_amount_only() {
    let edited = edit_at(
        LEDGER,
        10,
        &Edit::SetPostingAmount {
            posting: 0,
            amount: amount(-1399, 2, "USD"),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        LEDGER.replace("-12.50 USD ; card", "-13.99 USD ; card")
    );
}

#[test]
fn test_set_posting_amount_fills_an_auto_posting() {
    let edited = edit_at(
        LEDGER,
        12,
        &Edit::SetPostingAmount {
            posting: 1,
            amount: amount(1250, 2, "USD"),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        LEDGER.replace("\tExpenses:Food\n", "\tExpenses:Food  12.50 USD\n")
    );
}

#[test]
fn test_set_posting_amount_on_a_non_transaction_is_refused() {
    let err = edit_at(
        LEDGER,
        4,
        &Edit::SetPostingAmount {
            posting: 0,
            amount: amount(1, 0, "USD"),
        },
    )
    .unwrap_err();
    assert!(matches!(err, EditError::NotApplicable(_)), "{err:?}");
}

#[test]
fn test_delete_keeps_the_comment_above() {
    let edited = edit_at(LEDGER, 9, &Edit::Delete).unwrap();
    let start = LEDGER.find("2024-01-02").unwrap();
    let end = LEDGER.find("2024-01-03").unwrap();
    assert_eq!(
        edited.text,
        format!("{}{}", &LEDGER[..start], &LEDGER[end..])
    );
}

#[test]
fn test_replace_rewrites_the_entry_canonically() {
    let edited = edit_at(
        LEDGER,
        13,
        &Edit::Replace {
            entry: directive("2024-01-03 balance Assets:Bank -13.99 USD\n"),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        LEDGER.replace(
            "2024-01-03 balance Assets:Bank  -12.50 USD\n",
            "2024-01-03 balance Assets:Bank -13.99 USD\n"
        )
    );
}

#[test]
fn test_replace_keeps_the_comments_above_a_comment_free_entry() {
    let source =
        "; groceries\n2024-01-02 * \"A\"\n\tAssets:Bank   -1 USD\n\tExpenses:Food\n\n; end\n";
    let edited = edit_at(
        source,
        3,
        &Edit::Replace {
            entry: directive("2024-01-02 * \"B\"\n  Assets:Bank  -2 USD\n  Expenses:Food\n"),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        "; groceries\n2024-01-02 * \"B\"\n  Assets:Bank  -2 USD\n  Expenses:Food\n\n; end\n"
    );
}

#[test]
fn test_replace_refuses_an_entry_with_comments_inside_it() {
    let new = directive("2024-01-02 * \"B\"\n  Assets:Bank  -2 USD\n  Expenses:Food\n");
    // The header's same-line comment (8), a posting's (10) and a comment
    // line between postings (11); the comment above it (7) is not inside.
    let err = edit_at(LEDGER, 9, &Edit::Replace { entry: new }).unwrap_err();
    assert_eq!(
        err,
        EditError::InnerComments {
            lines: vec![8, 10, 11]
        }
    );
    assert_eq!(
        err.to_string(),
        "the entry has comments inside it (line(s) 8, 10, 11); replacing it would drop them"
    );
    // A same-line comment alone is enough.
    let err = edit_at(
        LEDGER,
        4,
        &Edit::Replace {
            entry: directive("2024-01-01 open Assets:Bank USD\n"),
        },
    )
    .unwrap_err();
    assert_eq!(err, EditError::InnerComments { lines: vec![4] });
}

#[test]
fn test_insert_before_goes_above_the_attached_comment() {
    let new = directive("2024-01-02 price USD 0.9 EUR\n");
    let edited = edit_at(
        LEDGER,
        8,
        &Edit::Insert {
            entry: new,
            side: Side::Before,
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        LEDGER.replace(
            "; lunch, paid by card\n",
            "2024-01-02 price USD 0.9 EUR\n\n; lunch, paid by card\n"
        )
    );
}

#[test]
fn test_insert_after_and_at_end() {
    let new = directive("2024-01-04 close Assets:Bank\n");
    let after = edit_at(
        LEDGER,
        5,
        &Edit::Insert {
            entry: new.clone(),
            side: Side::After,
        },
    )
    .unwrap();
    assert_eq!(
        after.text,
        LEDGER.replace(
            "  bank: \"First\"\n",
            "  bank: \"First\"\n\n2024-01-04 close Assets:Bank\n"
        )
    );
    let end = apply::<_, ByteOffset>(
        &Beancount::default(),
        LEDGER,
        At::End,
        &Edit::Insert {
            entry: new,
            side: Side::After,
        },
    )
    .unwrap();
    assert_eq!(
        end.text,
        format!("{LEDGER}\n2024-01-04 close Assets:Bank\n")
    );
}

#[test]
fn test_crlf_and_missing_final_newline_are_kept() {
    let source = "2024-01-01 open Assets:Bank\r\n\r\n2024-01-02 note Assets:Bank \"hi\"";
    let edited = edit_at(
        source,
        3,
        &Edit::SetMeta {
            key: "who".into(),
            value: MetaValue::String("me".into()),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        "2024-01-01 open Assets:Bank\r\n\r\n2024-01-02 note Assets:Bank \"hi\"\r\n  who: \"me\""
    );
    let removed = edit_at(&edited.text, 3, &Edit::RemoveMeta { key: "who".into() }).unwrap();
    assert_eq!(removed.text, source);

    let inserted = edit_at(
        source,
        1,
        &Edit::Insert {
            entry: directive("2024-01-01 note Assets:Bank \"two\nlines\"\n"),
            side: Side::After,
        },
    )
    .unwrap();
    // The new entry's line ends are CRLF; the line break inside its string
    // is written as the canonical renderer writes it, escaped.
    assert_eq!(
        inserted.text,
        "2024-01-01 open Assets:Bank\r\n\r\n2024-01-01 note Assets:Bank \"two\\nlines\"\r\n\r\n2024-01-02 note Assets:Bank \"hi\""
    );
}

#[test]
fn test_bom_is_kept() {
    let source = "\u{feff}2024-01-01 open Assets:Bank\n";
    let edited = edit_at(
        source,
        1,
        &Edit::SetMeta {
            key: "id".into(),
            value: MetaValue::Bool(false),
        },
    )
    .unwrap();
    assert_eq!(
        edited.text,
        "\u{feff}2024-01-01 open Assets:Bank\n  id: FALSE\n"
    );
    let inserted = edit_at(
        source,
        1,
        &Edit::Insert {
            entry: directive("2023-12-31 commodity USD\n"),
            side: Side::Before,
        },
    )
    .unwrap();
    assert_eq!(
        inserted.text,
        "\u{feff}2023-12-31 commodity USD\n\n2024-01-01 open Assets:Bank\n"
    );
}

#[test]
fn test_insert_inside_a_pushtag_block_is_refused() {
    let source = "pushtag #trip\n2024-01-01 open Assets:Bank\npoptag #trip\n";
    let err = edit_at(
        source,
        2,
        &Edit::Insert {
            entry: directive("2024-01-02 * \"x\"\n  Assets:Bank  1 USD\n  Assets:Bank  -1 USD\n"),
            side: Side::After,
        },
    )
    .unwrap_err();
    assert!(matches!(err, EditError::NotCertified(_)), "{err:?}");
}

#[test]
fn test_parse_errors_and_missing_entries_are_refused() {
    let err = edit_at("2024-01-01 open\n", 1, &Edit::Delete).unwrap_err();
    assert!(matches!(err, EditError::ParseErrors { .. }), "{err:?}");
    let err = edit_at(LEDGER, 1, &Edit::Delete).unwrap_err();
    assert!(matches!(err, EditError::NoEntry(_)), "{err:?}");
    let err =
        apply::<_, ByteOffset>(&Beancount::default(), LEDGER, At::End, &Edit::Delete).unwrap_err();
    assert!(matches!(err, EditError::NotApplicable(_)), "{err:?}");
}
