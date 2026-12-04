//! `rledger query -f json` output, pinned byte for byte on a small lot ledger
//! (#3261).
//!
//! The JSON is now serialized straight to the writer instead of being built
//! as a `serde_json::Value` and then a `String`. The expected text below is
//! what the whole-document version printed for this ledger and query: the
//! key order (sorted, as the `serde_json::Map` kept it), the indentation,
//! the escaping of `"` and of a display-unsafe U+202E in a narration, a
//! position with and without a cost, and a running `balance` inventory with
//! a lot sold down to zero. A change to any of them is a change to the
//! output, and has to be made here on purpose.

use clap::Parser;
use rustledger::cmd::query::{Args, run_with_writer};

const LEDGER: &str = "2024-01-01 open Assets:Broker:HOOL HOOL \"FIFO\"
2024-01-01 open Assets:Cash USD
2024-01-01 open Income:Gains USD

2024-01-02 * \"Buy \\\"first\\\" lot\"
  Assets:Broker:HOOL  10 HOOL {100.00 USD}
  Assets:Cash  -1000.00 USD

2024-01-03 * \"Buy, second \u{202e}lot\"
  Assets:Broker:HOOL  5 HOOL {120.50 USD, \"lot-b\"}
  Assets:Cash  -602.50 USD

2024-01-04 * \"Sell from the oldest\"
  Assets:Broker:HOOL  -12 HOOL {} @ 130.00 USD
  Assets:Cash  1560.00 USD
  Income:Gains
";

const EXPECTED: &str = r#"
{
  "columns": [
    "date",
    "narration",
    "account",
    "position",
    "balance"
  ],
  "row_count": 8,
  "rows": [
    [
      "2024-01-02",
      "Buy \"first\" lot",
      "Assets:Broker:HOOL",
      {
        "cost": {
          "currency": "USD",
          "number": "100.00"
        },
        "units": {
          "currency": "HOOL",
          "number": "10"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "10"
          }
        ]
      }
    ],
    [
      "2024-01-02",
      "Buy \"first\" lot",
      "Assets:Cash",
      {
        "cost": null,
        "units": {
          "currency": "USD",
          "number": "-1000.00"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "10"
          },
          {
            "currency": "USD",
            "number": "-1000.00"
          }
        ]
      }
    ],
    [
      "2024-01-03",
      "Buy, second \u202elot",
      "Assets:Broker:HOOL",
      {
        "cost": {
          "currency": "USD",
          "number": "120.50"
        },
        "units": {
          "currency": "HOOL",
          "number": "5"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "10"
          },
          {
            "currency": "USD",
            "number": "-1000.00"
          },
          {
            "currency": "HOOL",
            "number": "5"
          }
        ]
      }
    ],
    [
      "2024-01-03",
      "Buy, second \u202elot",
      "Assets:Cash",
      {
        "cost": null,
        "units": {
          "currency": "USD",
          "number": "-602.50"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "10"
          },
          {
            "currency": "USD",
            "number": "-1602.50"
          },
          {
            "currency": "HOOL",
            "number": "5"
          }
        ]
      }
    ],
    [
      "2024-01-04",
      "Sell from the oldest",
      "Assets:Broker:HOOL",
      {
        "cost": {
          "currency": "USD",
          "number": "100.00"
        },
        "units": {
          "currency": "HOOL",
          "number": "-10"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "0"
          },
          {
            "currency": "USD",
            "number": "-1602.50"
          },
          {
            "currency": "HOOL",
            "number": "5"
          }
        ]
      }
    ],
    [
      "2024-01-04",
      "Sell from the oldest",
      "Assets:Broker:HOOL",
      {
        "cost": {
          "currency": "USD",
          "number": "120.50"
        },
        "units": {
          "currency": "HOOL",
          "number": "-2"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "0"
          },
          {
            "currency": "USD",
            "number": "-1602.50"
          },
          {
            "currency": "HOOL",
            "number": "3"
          }
        ]
      }
    ],
    [
      "2024-01-04",
      "Sell from the oldest",
      "Assets:Cash",
      {
        "cost": null,
        "units": {
          "currency": "USD",
          "number": "1560.00"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "0"
          },
          {
            "currency": "USD",
            "number": "-42.50"
          },
          {
            "currency": "HOOL",
            "number": "3"
          }
        ]
      }
    ],
    [
      "2024-01-04",
      "Sell from the oldest",
      "Income:Gains",
      {
        "cost": null,
        "units": {
          "currency": "USD",
          "number": "-319.00"
        }
      },
      {
        "positions": [
          {
            "currency": "HOOL",
            "number": "0"
          },
          {
            "currency": "USD",
            "number": "-361.50"
          },
          {
            "currency": "HOOL",
            "number": "3"
          }
        ]
      }
    ]
  ]
}
"#;

#[test]
fn test_query_json_running_balance_output_is_pinned() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("pin.beancount");
    std::fs::write(&path, LEDGER).expect("write ledger");
    let args = Args::try_parse_from([
        "query",
        "--no-cache",
        "-f",
        "json",
        path.to_str().expect("a temp path is UTF-8"),
        "SELECT date, narration, account, position, balance",
    ])
    .expect("query arguments parse");
    let mut out = Vec::new();
    run_with_writer(&args, &mut out, None, &mut std::io::sink()).expect("query runs");
    let out = String::from_utf8(out).expect("JSON is UTF-8");
    // `EXPECTED` opens with a newline so the document starts in column 0.
    assert_eq!(out, &EXPECTED[1..]);
}
