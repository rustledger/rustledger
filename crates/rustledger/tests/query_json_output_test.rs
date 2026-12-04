//! `rledger query -f json` output, pinned byte for byte on a small lot ledger
//! (#3261).
//!
//! The JSON is serialized straight to the writer instead of being built as a
//! `serde_json::Value` and then a `String`. The expected text below pins, for
//! this ledger and query: the key order (sorted, as the `serde_json::Map` the
//! streaming writer replaced kept it), the indentation, the escaping of `"`
//! and of a display-unsafe U+202E in a narration, a position with and without
//! a cost, and a running `balance` inventory. The inventory lists the
//! positions text and CSV print, each shaped as a position cell: its lots
//! netted, the lot sold down to zero left out. A change to any of them is a
//! change to the output, and has to be made here on purpose.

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
            "cost": {
              "currency": "USD",
              "number": "100.00"
            },
            "units": {
              "currency": "HOOL",
              "number": "10"
            }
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
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-1000.00"
            }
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
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-1000.00"
            }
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
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-1602.50"
            }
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
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-1602.50"
            }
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
            "cost": {
              "currency": "USD",
              "number": "120.50"
            },
            "units": {
              "currency": "HOOL",
              "number": "3"
            }
          },
          {
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-1602.50"
            }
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
            "cost": {
              "currency": "USD",
              "number": "120.50"
            },
            "units": {
              "currency": "HOOL",
              "number": "3"
            }
          },
          {
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-42.50"
            }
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
            "cost": {
              "currency": "USD",
              "number": "120.50"
            },
            "units": {
              "currency": "HOOL",
              "number": "3"
            }
          },
          {
            "cost": null,
            "units": {
              "currency": "USD",
              "number": "-361.50"
            }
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

/// Run `query` over [`LEDGER`] in `format`.
fn run_query(format: &str, query: &str) -> String {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("pin.beancount");
    std::fs::write(&path, LEDGER).expect("write ledger");
    let args = Args::try_parse_from([
        "query",
        "--no-cache",
        "-f",
        format,
        path.to_str().expect("a temp path is UTF-8"),
        query,
    ])
    .expect("query arguments parse");
    let mut out = Vec::new();
    run_with_writer(&args, &mut out, None, &mut std::io::sink()).expect("query runs");
    String::from_utf8(out).expect("output is UTF-8")
}

/// A JSON amount as text and CSV print one: `number currency`.
fn amount_text(amount: &serde_json::Value) -> String {
    format!(
        "{} {}",
        amount["number"].as_str().expect("number is a string"),
        amount["currency"].as_str().expect("currency is a string")
    )
}

/// An inventory cell lists, in JSON, exactly the positions CSV prints for it:
/// the same count, in the same order, each with the same units and cost.
///
/// Before #3261's follow-up the JSON listed raw lots as bare units, a lot
/// sold down to zero included, so the two disagreed on every row after the
/// sale (the `0 HOOL` lot) and on every cost. The ledger's numbers are all
/// written at their display precision, so CSV's rounding is the identity
/// here and the strings compare exactly.
#[test]
fn test_query_json_inventory_lists_the_positions_csv_prints() {
    for query in [
        "SELECT account, balance",
        "SELECT account, sum(position) GROUP BY account ORDER BY account",
    ] {
        let csv = run_query("csv", query);
        let json: serde_json::Value =
            serde_json::from_str(&run_query("json", query)).expect("JSON parses");
        let rows = json["rows"].as_array().expect("rows");
        let csv_rows: Vec<&str> = csv.lines().skip(1).collect();
        assert_eq!(rows.len(), csv_rows.len(), "{query}: row count");
        for (row, csv_row) in rows.iter().zip(&csv_rows) {
            // The inventory is the last column, and neither the account nor
            // an inventory of this ledger holds a comma.
            let csv_cell = csv_row.rsplit_once(',').expect("two columns").1;
            let csv_positions: Vec<&str> = if csv_cell.is_empty() {
                Vec::new()
            } else {
                csv_cell.split("   ").collect()
            };
            let json_positions: Vec<String> = row[1]["positions"]
                .as_array()
                .expect("an inventory cell has positions")
                .iter()
                .map(|p| {
                    let units = amount_text(&p["units"]);
                    match &p["cost"] {
                        serde_json::Value::Null => units,
                        cost => format!("{units} {{ {}}}", amount_text(cost)),
                    }
                })
                .collect();
            assert_eq!(json_positions, csv_positions, "{query}: {csv_row}");
        }
    }
}
