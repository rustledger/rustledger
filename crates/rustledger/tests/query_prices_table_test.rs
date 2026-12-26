//! `#prices` read from the price directives through the loader (#3493): rows
//! sharing a date in source order, each price's location through `meta()`
//! with the absolute path of the file that wrote it (an included one too),
//! its own metadata, and a `meta` column with the written keys only.
//!
//! Expected output is bean-query's (beanquery 0.2.0 on beancount 3.2.3,
//! `-f csv`) on the same two files, except where noted: bean-query's CSV
//! pads an amount (` 2.00 USD`) and prints a dict as a Python repr
//! (`{'note': 'spot'}`), rendering differences not about this table.
//!
//! Before #3493 the table came from the price database, which keeps neither
//! order nor metadata: same-date rows came back sorted by currency (AAA, BBB,
//! ZZZ), `meta('lineno')` and `meta('filename')` were NULL and there was no
//! `meta` column.
//!
//! The fixture keeps the included file's same-date price on a later line
//! than the main file's. Where it is on an earlier line, beancount (which
//! compares raw line numbers across files) interleaves the two files and
//! rledger keeps each file's directives together: the divergence recorded
//! in `build_balances_table` (#2166), shared by every table.

mod common;

use std::path::Path;
use std::process::Command;

const MAIN: &str = "2020-01-01 open Assets:Cash\n\
                    2020-01-02 price ZZZ 2.00 USD\n\
                    2020-01-02 price AAA 1.10 USD\n  \
                      note: \"spot\"\n\
                    include \"sub/other.beancount\"\n";

const INCLUDED: &str = "; prices from another file\n\n\n\n\n\
                        2020-01-02 price BBB 5.00 USD\n  \
                          source: \"inc\"\n\
                        2020-01-01 price BBB 4.00 USD\n";

fn query_csv(file: &Path, bql: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .args(["query", "--no-cache", "-f", "csv"])
        .arg(file)
        .arg(bql)
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "rledger query failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn test_prices_table_source_order_location_and_meta_across_include() {
    let dir = tempfile::tempdir().expect("tempdir");
    let main = dir.path().join("main.beancount");
    std::fs::create_dir(dir.path().join("sub")).expect("mkdir sub");
    std::fs::write(&main, MAIN).expect("write ledger");
    let included = dir.path().join("sub/other.beancount");
    std::fs::write(&included, INCLUDED).expect("write included file");
    let main_path = main.canonicalize().expect("canonical ledger path");
    let inc_path = included.canonicalize().expect("canonical included path");

    let out = query_csv(
        &main,
        "SELECT date, currency, amount, meta('lineno'), meta('filename'), \
         meta('note'), meta('source'), meta FROM #prices",
    );
    let expected = format!(
        "date,currency,amount,meta('lineno'),meta('filename'),meta('note'),meta('source'),meta\n\
         2020-01-01,BBB,4.00 USD,8,{inc},,,{{}}\n\
         2020-01-02,ZZZ,2.00 USD,2,{main},,,{{}}\n\
         2020-01-02,AAA,1.10 USD,3,{main},spot,,{{note: spot}}\n\
         2020-01-02,BBB,5.00 USD,6,{inc},,inc,{{source: inc}}\n",
        main = main_path.display(),
        inc = inc_path.display(),
    );
    assert_eq!(out, expected);

    // `SELECT *` is bean-query's three columns: `meta` is selectable by name
    // only, and the hidden column a location query adds stays out too.
    let all = "date,currency,amount\n\
               2020-01-01,BBB,4.00 USD\n\
               2020-01-02,ZZZ,2.00 USD\n\
               2020-01-02,AAA,1.10 USD\n\
               2020-01-02,BBB,5.00 USD\n";
    assert_eq!(query_csv(&main, "SELECT * FROM #prices"), all);
    assert_eq!(
        query_csv(&main, "SELECT * FROM #prices WHERE meta('lineno') > 0"),
        all
    );
}
