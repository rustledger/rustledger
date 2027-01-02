# Beancount Compatibility Report

This document describes the compatibility between rustledger and Python beancount, based on testing 1,278 real-world beancount files from multiple sources (the nightly compatibility run of 2026-12-03; its latest results are on the `compatibility` branch).

## Summary

| Metric | Value |
|--------|-------|
| Files tested | 1,278 |
| Check exit match | **100%** |
| BQL query data match | **100%** |
| Full-AST match | **100%** |

## Test Sources

Files were collected from:

- beancount v2/v3 official repositories
- beancount-parser-lima test suite
- fava web interface fixtures
- beangulp importer framework
- ledger2beancount converter tests
- beancount-import test data
- Community plugin repositories

## Compatibility Status

With 100% check compatibility on 1,278 files, rustledger matches Python beancount's validation behavior on the tested corpus. The test suite includes files from:

- Official beancount v2/v3 repositories
- Parser conformance tests
- Real-world example ledgers
- Edge cases and error scenarios

Files with expected Python-only errors (plugin configuration, deprecated options) were excluded from the test set as they test Python-specific features.

## Deliberate Differences From Python beancount

Every place rustledger behaves differently from beancount 3.2.3 or beanquery
0.2.0 on purpose, in one list. Each row names the bucket from the Python
compatibility policy in `AGENTS.md`:

- **F**, fixable: rustledger is stricter or more correct than Python.
- **N**, not fixable locally: a limit of rustledger's decimal type or regex
  engine, documented rather than fixed.
- **O**, out of scope: a display or tooling difference with no effect on the
  ledger's values.

The **Run** column says how the row was checked. **yes** means the example
was run through both tools (`bean-check`, `bean-query`, `bean-format` and
`beancount.ops.summarize.clamp_opt`, the last called as a library) and
rustledger at `5721ac5aadf`, with the outputs shown. **test** means a
rustledger test pins the behavior but the Python side was not run, because
the tool is not in beancount (Fava, beangrow, bean-price, third-party
plugins) or the case needs a fixture. The detailed sections below hold the
longer write-ups; the "Short Examples" after the tables cover the rows that
have no section of their own.

Differences found in the same audit that nothing marks as deliberate are not
listed here. Each has an open issue: #3234 (harness masks).

### Parsing

| ID | Difference | Bucket | beancount 3.2.3 | rustledger | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| P-1 | A BOM at byte 0 | F | `Invalid token` on line 1 | stripped | #3061, P1 | `test_byte_zero_bom_is_not_read` | yes |
| P-2 | A syntax error at the end of a line | F | reported on the next line | on the failing line | #2993, P2 | `test_eol_error_moves_to_the_failing_line` | yes |
| P-3 | A tag line after the first posting | F | error on the transaction's first line | error on the tag line | #2575, P4 | `test_parse_tags_after_first_posting_are_reported_on_the_tag_line` | yes |
| P-4 | An indented `;` comment after a gap | F | `syntax error, unexpected INDENT` | a comment | #3036, P5 | `test_parse_indented_comment_after_a_column_0_comment_is_accepted` | yes |
| P-5 | A BOM on an orphan indented line | F | two errors | one `P0026` | P6 | `test_bom_orphan_line_keeps_rledgers_errors` | yes |
| P-7 | Cost merging `{*}` | F | `Cost merging is not supported yet` | supported | #2802, P8, §20 | `test_parse_accepts_cost_merging_unlike_beancount` | yes |
| P-8 | Division by zero in an expression | F | the C parser crashes (exit 139) | `invalid arithmetic expression` | #2814, P9 | `tests/invalid_value_dates.rs` | yes |
| P-9 | An expression that overflows (`kk: 79228162514264337593543950335 * 10`) | N | evaluates it | `invalid arithmetic expression` | #2814, P9 | `test_meta_value_reports_an_overflowing_expression` | yes |
| P-10 | A number whose integer part needs more than 28 digits, or a non-zero number with so many decimal places it would round to zero (`0.00000000000000000000000000000001 USD`) | N | accepted, digits kept | `invalid number in amount`, value not loaded (other long fractions load rounded) | #3158, #3229, P10 | `test_parse_reports_a_number_beyond_precision_in_every_context` | yes |
| P-11 | A BOM where an account starts | F | `Invalid account name` at load | one `P0026` per line | #3065, P11 | `test_bom_in_account_is_one_error_per_line` | yes |
| P-12 | A metadata key repeated with the same short value | F | silent for some value kinds | every repeat reported | #2897, P12 | `test_parse_reports_a_repeat_with_an_identical_value_unlike_python` | yes |
| P-13 | A capital letter as the last byte, no final newline | N | `Invalid token` | accepted in an otherwise clean file | #2802, P13 | `test_parse_reports_a_one_letter_currency_before_cr_but_not_at_eof` | yes |
| P-14 | An expression nested about 10,000 deep | F | `MemoryError`, whole file fails | one `P0012`, rest loads | #3188, P14 | `test_parse_nesting_at_beancount_stack_limit` | test |
| P-15 | An unpopped `pushtag` / `pushmeta` | F | at `<load>:0` | on the push line | §3 | `test_rledger_lines_puts_an_unclosed_push_on_line_zero` | yes |
| P-16 | An account component starting with a caseless or titlecase letter (`Assets:日本`) | F | `Invalid account name` | valid | #816, #817 | `is_valid_account_name_matches_beancount` | yes |
| P-17 | Doubled thousands separators (`1,,000`) | F | read as `1000` | parse error | #2810 | `test_parse_reports_doubled_thousands_separators_instead_of_misreading_them` | yes |

### Formatting

| ID | Difference | Bucket | bean-format 3.2.3 | `rledger format` | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| F-1 | Alignment with wide characters | F | pads by code points, or leaves the line | aligns by display width | #2852, §19 | `tests/format_display_width.rs` | yes |
| F-2 | One canonical form | O | realigns amounts, keeps the rest | drops `,` separators and unary `+`, normalizes header spacing and cost braces | #1262 | `tests/format_compat.rs` `REQUIRED_FIXTURES` | yes |
| F-3 | Dated `balance` and `price` lines | O | aligned with postings, widening the column | not aligned | §19 | none | yes |
| F-4 | A booked total-cost lot whose total does not divide evenly by its units (<span v-pre>`3 ABC {{100 EUR}}`</span>), printed by BQL `PRINT` | F | the per-unit cost, rounded (`{33.33333333333333333333333333 EUR, 2023-01-01}`) | the total (<span v-pre>`{{100 EUR, 2023-01-01}}`</span>), the same lot read back | #3462, #3382, §18 | `test_print_uneven_total_cost_reads_back` | yes |

### Booking

| ID | Difference | Bucket | beancount 3.2.3 | rustledger | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| B-1 | An `@@` total that does not divide evenly | F | `does not balance (-1E-25 USD)` | balances, weighed at the written total | #2831, §18 | `total_price_face_value_test.rs` | yes |
| B-2 | A lot bought at a total or compound cost, sold whole | F | per-unit cost rounded to 28 digits; gain `3527.25` | exact total; gain `3527.24` | #2831, §18 | `exact_lot_total_test.rs` | yes |
| B-3 | A total cost spread over very many units (`30000000000 GGG` at a total of `1 USD`) | F | `does not balance (-1E-28 USD)` | balances exactly | #2689 | `the_integer_form_balances_exactly_and_books` | yes |
| B-4 | A number interpolation solves by a division that does not terminate (`3 X @ USD` against `-10 USD`; `EUR @ 17374 USD` against `-3552760 USD`) | F | its own 28-digit price leaves `-1E-27 USD` | balances: a solved number may miss by half a unit in its last place, times its weight factor | interpolate.rs, #3421 | `per_unit_numbers_derived_from_totals_are_beancounts`, `solved_number_rounding_test.rs` | yes |
| B-5 | A compound cost `{# 9.95 USD}` that disagrees with the other postings | F | solves the cost from the residual, ignoring the written number | weighs it as written, `E3001` | #1943 | `compound_cost_uses_the_written_numbers` | yes |
| B-6 | A sale with its units elided | F | adds a new negative lot beside the held one | reduces the held lot | #2647 | `an_elided_units_sale_books_as_the_written_one` | yes |
| B-7 | Units no posting can solve (`HOOL` at a total cost, no number) | F | crashes (`TypeError`) | booking error | interpolate.rs | none | yes |
| B-8 | A sale smaller than the lot's resolution | F | rounds the lot and accepts | `E4004` | #2554 | `a_sale_below_the_lot_resolution_is_an_overflow` | yes |
| B-9 | An interpolated price that would be negative | F | books the magnitude, then fails to balance | booking error naming the sign | #1919 | `KNOWN_POSTING_DIVERGENCES` in `compat-values.py` | yes |
| B-10 | A cost lot interpolated with its units elided | F | lot date left unset | the transaction date | compat-values.py | `KNOWN_POSTING_DIVERGENCES` | yes |
| B-11 | Same-date directives across `include`s | F | ordered by line number across files | include order | #2149, §7 | `cross_file_same_date_directives_keep_include_order` | yes |
| B-12 | A `pad` sharing its date with a note, price or close | O | pad, transaction, note | pad, note, ..., transaction | #2188, §8 | `merge_padding_into_sorted` | yes |
| B-13 | Adding to one side of a long-and-short holding | F | grows the old lot, or `Not enough lots to reduce` | a new lot at its own date | #2384, §14 | `mixed_sign_holdings_test.rs` | yes |
| B-14 | A sale whose price and cost currencies differ | F | books it | not booked | #2571, §17 | `cost_currency_2571.rs` | yes |
| B-15 | `AVERAGE` booking | F | `AVERAGE method is not supported` | sells at the pool's average | ADR 0007, §20 | `booking-average` upstream check | yes |
| B-16 | Posting order in a multi-currency transaction | O | regrouped by currency | as written | §22 | semantic differential | yes |
| B-17 | `option "use_total_cost_lot_matching"` (opt-in, off by default) | F | `Invalid option` | a total-only reduction names its lot at the total's precision | beancount#1055, #3008, #3159, #3183 | `total_cost_lot_matching_option_test.rs` | yes |
| B-18 | Pad running totals past 28 digits | F | pads the rounded-away difference | exact, pads nothing | pad.rs | `test_plan_pads_keeps_an_overflowed_total_exact` | test |
| B-19 | Pro-rated shares in `report capgains` exports | F | 28 digits, exponent form (`6.0E+2`) | 29 digits, `600` | #2349 | `prorate.rs` | test |
| B-20 | An interpolated number whose rounding would not balance | F | rounds it, then rejects its own transaction (`does not balance (0.0044 USD)`) | books the exact number | #2591, #3413, #3414 | `interpolation_guard_balance_check_test.rs`, `interpolation_tolerance_agreement.rs` | yes |
| B-21 | An elided posting whose residual is below `1e-28` (`0.000000000000000001 BTC @ 0.00000000001 EUR` against an elided `Assets:B`) | N | fills `-1E-29 EUR` | booking error: the value would round to zero (the P-10 rule) | #3460, #3229 | `test_check_elided_leg_of_rounded_residual_is_refused` | yes |

### Validation and Loading

| ID | Difference | Bucket | beancount 3.2.3 | rustledger | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| V-1 | An elided posting to an unopened account that interpolates to zero | F | silent | `E1001` | beancount#877 | `test_zero_interpolated_posting_to_unopened_account_is_reported` | yes |
| V-2 | A transaction booking refuses, with an unopened account | F | the booking error only | the booking error and `E1001` | #2686, #2706 | `test_refused_transaction_keeps_its_account_errors` | yes |
| V-3 | A `pad` from an unopened account | F | two unknown-account errors | one `E1001` | #2895 | `test_validate_pad_with_an_unopened_account_still_pads` | yes |
| V-4 | An unbalanced multi-currency transaction | O | one error listing every residual | one `E3001` per currency | §1 | none | yes |
| V-5 | A failed `balance` on an account that was never opened | O | `Invalid reference to unknown account` twice: from its balance check, beside `Balance failed`, and from its account check | `E2001`, then one `E1001` with the other unknown accounts | #3231 | `test_process_reports_a_failed_balances_unknown_account_once` | yes |
| L-1 | `name_*` set in an included file | F | applied | ignored (`E7009`), so that file's own accounts are invalid | #2925 | `included_name_option_does_not_root_its_own_file` | yes |
| L-2 | Text after the number in a tolerance map (`USD:0.01abc`) | F | reads `0.01` | `E7002` | #2925 | `test_parse_tolerance_map_trailing_text_is_rejected` | yes |
| L-3 | Option numbers the decimal type cannot hold (`NaN`, `1e100`) | N | accepted | `E7002` | #2925 | `test_set_tolerance_multiplier_non_finite_is_rejected` | yes |
| L-4 | A plugin declared only in an included file | F | ignored | runs, once | #3042, §21 | `plugins_in_run_order` tests | yes |
| L-5 | `rledger query` / `report` on a ledger with parse errors | F | prints rows from what loaded | refuses | #1908 | `parse_error_refusal_test.rs` | yes |
| L-6 | ... with a booking error | F | prints rows without the refused entry | refuses | #1987 | `no_errors_does_not_permit_answering_from_an_unbooked_ledger` | yes |
| L-7 | ... with an invalid `booking_method` | F | prints rows booked STRICT | refuses | #2911 | `invalid_booking_method_refusal_test.rs` | yes |
| L-8 | ... with an include under an unreadable directory | F | treats it as missing, answers | refuses | #2861 | `test_blocks_queries_refuses_an_include_under_a_locked_directory` | test |
| L-9 | A symlink cycle under a documents root | F | `os.walk` does not finish | stops and warns | #1997 | `symlink_cycle_terminates_and_warns` | test |
| L-10 | A missing include, an include glob that matches nothing or cannot be expanded, a missing documents root | O | at `<load>:0`, or its file at line 0 | on the `include` or `option "documents"` line that names it | #3238, #3234 | `test_missing_include_is_located_at_its_include`, `test_glob_no_match_is_located_at_its_include`, `test_missing_documents_root_is_located_at_its_option` | yes |
| L-11 | A directive that writes `filename:` / `lineno:` metadata | O | the entry and its errors move there (`ledger.beancount:999`; a `document` with `filename: "elsewhere.beancount"`, `lineno: 42` is reported at `elsewhere.beancount:42`) | its real position; the keys stay ordinary metadata | #3521, §23 | `tests/written_location_meta_test.rs` | yes |
| L-12 | One file included twice through a symlink: by its real path and a link to it, or by two links (to the file or to a directory above it) | F | compares path text, so reads it twice: its entries count twice, silently (`bean-check` exits 0) unless they collide, e.g. a `Duplicate open directive` | compares real paths: `Duplicate filename parsed`, named by the path that reached it, and the file is loaded once | #2681, #3494, #3544 | `test_load_file_included_by_real_path_and_symlink_is_loaded_once`, `test_check_still_finds_duplicates_and_cycles_through_symlinks` | yes |
| L-13 | A plugin that cannot be found, loaded or run (`E8001`, `E8002`, `E8004`, `E8005`, a WASM plugin's load or run failure, a Python plugin that raises) | O | at `<load>:0` (`Error importing ...`, `Error applying plugin ...`) | on the `plugin` line that declares it; a `--plugin` or `--auto` plugin has none, and is reported without a location | #3624 | `plugin_load_and_run_errors_are_located_at_the_declaration` | yes |

### BQL

| ID | Difference | Bucket | bean-query 0.2.0 | `rledger query` | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| Q-1 | `FIRST(balance)` | F | stale unless another aggregate reads `balance` | always the running balance | beanquery#279, #989 | `first_balance_accumulates.rs` | yes |
| Q-2 | A pure aggregate over no rows | F | no row | one row, the identity (`0`) | #1055 | `a_pure_aggregate_over_no_rows_still_returns_a_row` | yes |
| Q-3 | `FROM OPEN ON` residual and earnings | F | rounded at 28 digits per account (`7E-26`, `1E-25`) | exact (`1.1E-26`) | #3216, #3218, #3221 | `open_on_books_the_exact_residual_and_earnings` | yes |
| Q-4 | `FROM CLOSE ON` conversion and its narration | F | rounded (`7E-26`) | exact (`1.1E-26`) | #3218, #3221 | `close_books_the_exact_residual` | yes |
| Q-5 | `date + 30.0` | F | `operator not supported` | `date + 30` | #2324 | `date_arithmetic_test.rs` | yes |
| Q-6 | An attribute of a metadata map (`entry.meta.note`) | F | `column type is not structured` | the key's value, `NULL` where the entry has no such key | #1796 | `test_attribute_known_and_dynamic_attributes_still_work` | yes |
| Q-7 | `JOURNAL "account"` | F | rewritten to `account ~ account`, every posting | an account pattern, no rows | #2596 | `a_journal_account_pattern_stays_a_pattern` | yes |
| Q-8 | `balance` in `BALANCES WHERE` | F | the running balance | refused, with how to filter totals | #2630 | `balance_in_where_is_refused` | yes |
| Q-9 | Text after a `;` | F | ignored | syntax error | #2403, #2830 | `test_parse_still_refuses_text_after_a_semicolon` | yes |
| Q-10 | Very long `OR` / `AND` chains (400 terms) | F | runs | `nesting too deep` past depth 720 | parser.rs | `expression_depth_test.rs` | yes |
| Q-11 | `str()` of metadata and sets | O | Python repr (`{'k': 'v'}`, `frozenset({'t1', 't2'})`) | a map as its cell text (`{k: v}`); a set as its elements, sorted and joined with `,` (`t1,t2`), the same string as `joinstr()` and the CSV cell | #2822, #3598 | `test_str_of_meta_and_entry_is_the_cell_text`, `test_str_of_a_set_is_its_joinstr` | yes |
| Q-13 | `lineno` shadowed by a metadata key | F | the metadata value | the real line | #2168 | `user_metadata_cannot_shadow_the_lineno_column` | test |
| Q-14 | `id` of an entry or posting | O | a hash string | an integer | interactive.rs | `system_tables_are_described` | yes |
| Q-15 | `render_commas` in `SELECT` text output | O | ignored | honored | output.rs | `render_commas_applies_to_every_column_kind` | yes |
| Q-16 | `BALANCES` / `JOURNAL` column names | O | `SUM((position))`, `MAXWIDTH(payee, 48)` | `balance`, `payee` | #2221, §9 | `KNOWN_HEADER_DIVERGENCES` | yes |
| Q-17 | Numbers, amounts, positions and inventories in CSV (`-f csv`) | O | padded to line up as in its text table: a number to the column's widest integer and fractional parts (`-10.125`, ` -1.5  `), an amount's or position's number likewise (` 1.500 USD`), a multi-currency inventory in per-currency slots | each value's own text, unpadded (`-10.125`, `-1.5`, `1.500 USD`, the inventory) | #2222, #3626, §10 | none | yes |
| Q-18 | `PIVOT BY` with `ORDER BY` / `LIMIT` | F | applied before the pivot | applied to the pivoted rows | #2219, §11 | `pivot_pipeline_order_test.rs` | yes |
| Q-19 | A NULL `PIVOT BY` value | F | `TypeError` | a column of its own, first | #2440, §11 | `a_null_spread_value_is_the_first_column` | yes |
| Q-20 | `sum()` over a boolean | O | `TRUE`, and typed `bool`: `sum(number > 0) > 1` is `operator "greater(bool, int)" not supported` | the count, typed `int`, so it compares and adds with numbers (`sum(number > 0) + 1`, `add(bool, int)` there) | #2214, #3581, §12 | `sum_over_booleans_test.rs`, `test_function_type_resolves_as_beanquery` | yes |
| Q-21 | `ORDER BY` on positions in unlisted currencies | F | by name length | alphabetical | #2445, §15 | `order_by_amounts.rs` | yes |
| Q-22 | `MAX` across currencies | F | tuple fallback | `ORDER BY`'s last | #2447, §15 | `min_max_amounts_test.rs` | yes |
| Q-23 | `PRINT` layout | O | beancount's printer | `rledger format`'s | #2426, §16 | `print_entry_stream.rs` | yes |
| Q-24 | `x$` against a string ending in a newline | N | matches | no match | py_regex.rs | none | yes |
| Q-25 | A pair with no price, directly or through a position's cost currency | F | `getprice` is NULL and `convert` leaves the amount unconverted | chained through one other currency, ranked by the most recent oldest leg | #3453, #2158 | `test_price_lookup_chained_path_only_where_bean_query_has_none` | yes |
| Q-26 | `lineno`, `filename`, `location`, `meta('lineno')` and `any_meta('lineno')` of a posting a plugin created (`currency_accounts`) | F | `NULL` | the transaction's location | #1510, #3489, #3495 | `plugin_posting_location.rs` | yes |
| Q-27 | DISTINCT over amounts, positions or inventories that differ only by scale (`1.0 USD`, `1.00 USD`) | F | two rows, while `GROUP BY` makes one group of them | one value in both | #3512, #3515 | `test_distinct_amount_merges_scales_unlike_bean_query` | yes |
| Q-28 | `TRUE` and `1` in one column (`meta('kk')` over a `kk: TRUE` and a `kk: 1`) | F | `GROUP BY` makes one group of them (`True,2`), `DISTINCT` keeps both | two values in both | #3521, #3515 | `test_true_and_one_stay_apart_unlike_bean_query_group_by` | yes |
| Q-29 | `HAVING` reading a column outside its aggregates (`HAVING sum(number) > number`, `HAVING count(*) > 0 AND account = 'Assets:B'`) | F | runs, reading the column off the last posting scanned, the same one for every group, even one `WHERE` dropped | the SELECT column's value for each group; a column that is no SELECT column is refused | #3573 | `test_having_column_outside_aggregates_must_be_a_select_column` | yes |
| Q-30 | `HAVING` on an aggregate's alias (`count(*) AS cnt … HAVING cnt > 1`) | O | the alias is an unknown column, or, when it shares a column's name, that column (`count(*) AS balance … HAVING balance > 1` is refused, `greater(inventory, int)`) | the aggregate's value for each group, typed as the aggregate before any row is read, whatever column it shares a name with; a column under a function call (`HAVING abs(number) > 1`) is still the row source's | #3573 | `test_having_alias_of_an_aggregate_still_runs`, `test_having_alias_shadowing_a_column_is_typed_as_its_target` | yes |
| Q-31 | A metadata value in `BETWEEN` (`entry_meta('n') BETWEEN 1 AND 10`) | F | refused: `operator "object BETWEEN int AND int" not supported` (its `_between` casts nothing, where its comparisons cast) | the metadata value cast to the other operands' type per row, as `x >= a AND x <= b` casts it; NULL where it does not convert | #3507 | `test_between_casts_metadata_unlike_bean_query` | yes |
| Q-32 | `repr()` of a set, a metadata map, or an entry | O | a set in Python's hash order, which changes from run to run (`frozenset({'t2', 't1'})`); a map or an entry as the Python object, with the keys beancount adds (`{'filename': '...', 'lineno': 8, '__automatic__': True}`, `Transaction(meta=..., postings=[...])`) | a set sorted (`frozenset({'t1', 't2'})`); a map or an entry as `str()` gives it (Q-11). A whole-number metadata value (`nn: 12`) is `Decimal('12')` in both, as beancount parses it (#3591). `other_accounts` is a sorted list, as bean-query's is, so its `repr()` and `str()` are bean-query's, `['Income:Bonus', 'Income:Job']`, through an alias or a subquery too (#3592) | #3583, #3592 | `test_repr_of_sets_maps_and_entries_deviates_deliberately`, `test_other_accounts_is_the_bean_query_list` | yes |
| Q-33 | `interval(unit)` and `interval(count, unit)` | O | `interval('day')` is `NULL`, as is any string not in the `'1 day'` grammar; `interval(1, 'day')` is refused, `no function matches "interval(int, str)"` | rledger's own forms, kept from before bean-query's `interval('1 day')` was read (#3593): one unit (`'day'`, `'weeks'`, `'Q'`, any case), and `count` days, weeks, months, quarters or years. A string bean-query reads is read as there first | #3593 | `test_interval_unit_and_count_forms_are_rledger_extensions` | yes |
| Q-34 | An interval in a text or CSV cell, and `str()` of it | O | the Python `repr()` of its `relativedelta`, `relativedelta(days=+1)` | its non-zero fields, largest first: `1 day`, `-2 months`, `1 year 1 month 1 day`. A week prints as its days and a quarter as its months, and twelve months or more as years, as the `relativedelta` holds them: `interval(3, 'quarter')` is `9 months`, `interval('2 weeks')` is `14 days`, `interval('13 months')` is `1 year 1 month` (before #3602 these printed `3 quarters`, `2 weeks` and `13 months`); `repr()` gives bean-query's `relativedelta(days=+1)`, and JSON `{"years": 0, "months": 0, "days": 1}` | #3593, #2822, #3602 | `test_interval_str_is_the_cell_text` | yes |
| Q-35 | `interval()` of weeks, decades, centuries or millennia (`interval('3 weeks')`, `interval('1 decade')`) | F | `NULL`: its `interval()` (`query_env.py:685`) has branches for these units, but its pattern, `([-+]?[0-9]+)\s+(day\|month\|year)s?`, never reaches them | the interval those branches build: `relativedelta(days=+21)`, `relativedelta(years=+10)`; a century is 100 years and a millennium 1000. The plural is still only an added `s`, so `centuries` and `millennia` are `NULL`, as that code would give them | #3593 | `test_interval_string_reads_the_units_beanquery_cannot_reach` | yes |
| Q-36 | `date_bin()` of a source exactly on a month or year bin boundary (`date_bin('1 month', 2024-02-01, 2024-01-01)`), a zero stride, a stride of months and days that stops advancing, and one more than 100,000 strides from the origin | F | the bin before it (`2024-01-01`): its forward loop (`query_env.py:710`) stops on `n >= source`; a zero stride raises `ZeroDivisionError`; a stride that stops advancing loops forever, and any other is stepped however far the source is | the bin it starts (`2024-02-01`), as bean-query's own day strides and backward loop have it; a zero stride is the error `stride must not be zero`. A stride of months and days together (#3602) steps as bean-query's does, with the same boundary rule; one whose step stops advancing (`interval('1 month') + interval('-29 days')` from 2024-01-30 reaches 2024-01-31 and stays there) is an error, where bean-query's loop never ends. Such a stride is stepped at most 100,000 times from the origin: a bin further away is the error `stride ... takes more than 100000 steps from <origin> to <source>`, where bean-query has no limit and just takes the time (so an untrusted query cannot spend millions of steps on a row in the LSP or WASM). Every other bin is bean-query's, its clamped-step drift included (`date_bin('1 month', 2024-03-30, 2024-01-31)` is `2024-03-29`), and a negative stride is `NULL` in both | #3596 | `test_date_bin_source_on_a_boundary_starts_its_bin_unlike_bean_query`, `test_date_bin_negative_stride_is_null_and_zero_an_error`, `test_date_bin_stride_of_months_and_days_deliberate_differences`, `test_date_bin_stride_of_months_and_days_is_capped_at_100000_steps` | yes |
| Q-37 | The difference of two intervals (`interval('1 month') - interval('1 day')`) in a cell | F | typed `date` (its registry's `sub(relativedelta, relativedelta)`), so rendering the `relativedelta` it holds fails: `AttributeError: 'relativedelta' object has no attribute 'strftime'` | the interval, `1 month -1 day`, still typed `date` as bean-query types it (so `typeof()` of it is refused as there); `repr()` of it is bean-query's, `relativedelta(months=+1, days=-1)`. Two intervals add and subtract field by field as `relativedelta`s do, months and days together since #3602 | #3596, #3602 | `test_interval_plus_interval_adds_as_relativedelta`, `test_interval_of_months_and_days_is_one_relativedelta` | yes |
| Q-38 | `currency()` and `number()` of a position or an inventory (`currency(position)`, `number(sum(position))`) | O | refused: `no function matches "currency(position)" name and argument types` (and `currency(inventory)`, `number(position)`, `number(inventory)`); it takes an amount only | the units' currency and number of a position (`HOOL`, `2` on `2 HOOL {5 USD}`); of an inventory, its first held position's currency, and the total when it holds one currency, `NULL` when it holds several or nothing. `number()` of a bare number is refused, as there (`number(int)`) | #2821, #3606 | `test_currency_and_number_of_a_position_or_inventory_are_extensions` | yes |
| Q-39 | `getitem()` (and rledger's `get()`) of an inventory by currency (`getitem(balance, 'USD')`) | F | `NULL`: it matches `getitem(dict, str)`, as beancount's `Inventory` is a `dict`, but its keys are `(currency, cost)` pairs, so a currency finds nothing; `getitem(balance, 'EUR', 0)` is `0`; `get` is refused, `no function matches "get(inventory, str)"` | the units held in that currency (`10 USD`), `NULL` when none is held; the default for a currency not held (`0`). An inventory matches the `dict` signature as there | #2708, #3606 | `test_getitem_and_get_of_an_inventory_by_currency` | yes |
| Q-40 | `joinstr()` of one value that is no set, or of several (`joinstr(narration)`, `joinstr(payee, 1, date)`, `joinstr(open.currencies)`) | O | refused: `no function matches "joinstr(str)"`, `"joinstr(str, int, date)"`, `"joinstr(list)"`; it joins one set | each value as text, joined with `,` (`Salary`, `Employer,1,2024-01-02`), a `NULL` skipped, a set's elements in sorted order, a list's (`open.currencies`) in its declared order (`USD,EUR,CAD`); one set as there (`t1`) | #3598, #3606, #3609 | `test_joinstr_of_one_value_or_several_is_an_extension`, `test_open_currencies_list_typing_matches_bean_query` | yes |
| Q-41 | An integer where bean-query takes a decimal or an interval: `safediv(1, 3)`, `safediv(1, 1.5)`, `possign(5, 'Income:Job')`, `date_bin(7, date, 2024-01-01)` | O | refused: `no function matches "safediv(int, int)"`, `"safediv(int, decimal)"`, `"possign(int, str)"`, `"date_bin(int, date, date)"`; it takes `safediv(decimal, int)` | the decimal quotient (`0.3333333333333333333333333333`, `0.6666666666666666666666666667`; `0` for a zero divisor), the sign-flipped decimal (`-5`), the bin of that many days (`2024-01-01`). A boolean is refused, as there (`possign(bool, str)`), and a decimal where it takes an integer is refused, not truncated (`date(int, decimal, decimal)`, `maxwidth(str, decimal)`) | #944, #3599, #3606 | `test_an_integer_where_a_decimal_is_taken_is_an_extension` | yes |
| Q-42 | A `NULL` literal or a metadata value as a function's argument (`length(NULL)`, `length(meta('note'))`, `sum(entry_meta('nn'))`) | O | refused before any row is read: `no function matches "length(nonetype)"`, `"length(object)"`, `"sum(object)"` | read by its value on each row: `length(NULL)` is `NULL`, `sum(entry_meta('nn'))` is `24`. A metadata value of a type the function does not take is refused when its row is read, naming the value's type (`number(decimal)` for `number(entry_meta('nn'))`), so a query reading no row answers | #3605, #3606 | `test_null_and_metadata_arguments_are_read_by_value` | yes |
| Q-43 | `count()` | O | refused: `no function matches "count()" name and argument types` | the number of rows, as `count(*)` (`4`) | #3605, #3606 | `test_count_of_nothing_counts_the_rows` | yes |
| Q-44 | `GROUP BY` a set or list column (`tags`, `links`, `other_accounts`, `open.currencies`) | O | refused: `GROUP-BY a non-hashable type is not supported: "Column(name='tags')"` (for `open.currencies`, `"Attribute(operand=Column(name='open'), name='currencies')"`) | one group per value, in the order each is first met: tags written `#b #a` and `#a #b` are one group (`"a,b",4` in CSV), the empty set is a group of its own; a list's order counts, so `open.currencies` of `USD,EUR` and of `EUR,USD` are two groups (`['USD', 'EUR']`, `['EUR', 'USD']`), and an `open` naming none is the `NULL` group | execution.rs | `test_query_group_by_a_set_or_list_column_groups_by_its_value` | yes |
| Q-45 | CSV line endings (`-f csv`) | O | `\r\n`, Python `csv`'s default line terminator, on every line, the header's too | `\n` | output.rs | `test_query_csv_lines_end_with_a_bare_newline` | yes |
| Q-46 | The sign of a zero product (`number * -1` of `0.00`) | O | `-0.00`: Python's `decimal` gives a product the sign of its factors, zero or not | `0.00`: a zero is unsigned, the rule `checked_mul_python_scale` shares with the ledger parser's arithmetic (#3385). Negating a zero agrees: `-number` and `neg(number)` are `0.00` in both | #3385, #3626 | `test_negated_zero_is_unsigned_as_in_python` | yes |

### Reports

| ID | Difference | Bucket | beancount 3.2.3 | rustledger | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| R-1 | `rledger report ... --from`: earnings rolled up before the window | F | `clamp_opt` rounds each account at 28 digits (`+1E-25`) | exact (`-1.1E-26`) | #3216, #3217, #3222 | `test_clamp_earnings_is_the_exact_pnl` | yes |
| R-2 | Budget children matched by account component (Fava: raw prefix) | F | Fava counts `Expenses:FoodCourt` under `Expenses:Food` | it does not | report_cmd/budget.rs | `a_name_prefix_is_not_a_subaccount` | test |
| R-3 | Budget quarters | F | Fava puts April, July and October in the previous quarter (fava#2318) | quarters start Jan, Apr, Jul, Oct 1 | calendar.rs | `quarters_anchor_to_jan_apr_jul_oct` | test |
| R-4 | Returns on a falling price | F | beangrow fails (`complex rate of return`) | a real negative rate | beangrow#4, beangrow#16 | `messy_returns_test.rs` | test |
| R-5 | `rledger price`: an inverse quote | F | bean-price: 7 digits (`ecbrates`), any pair inverted, zero aborts | 28 digits, other pairs refused, zero tries the next source | #2731 | `price/mod.rs` tests | test |
| R-6 | `rledger report register`: a running total whose sum needs more than 28 digits | F | bean-query's running `balance` sums in 28 digits: three `2.6666666666666666666666666667 USD` shares against `-8.00 USD` round to an empty cell (duxbury2015) | summed exactly, shown at the display precision: `0.00 USD` | #3237 | `a_two_place_ledger_shows_thirds_and_residues_at_two_places` | yes |

### Plugins

| ID | Difference | Bucket | beancount 3.2.3 | rustledger | Refs | Pinned by | Run |
|---|---|---|---|---|---|---|---|
| G-1 | `leafonly` and a `note` on a parent account | F | `Non-leaf account` | silent | #2594 | none | yes |
| G-2 | `nounused` and an account named only in a `custom` | F | `Unused account` | used | #2642 | none | yes |
| G-3 | `sellgains` and an `@@` total | F | off by `1E-26` | exact | #2642 | none | yes |
| G-4 | `check_average_cost` bounds | F | float bounds: 90 is outside `0.1` of 100 | exact bounds: 90 is inside | #2642 | none | yes |
| G-5 | `check_drained` with an explicit `balance` on the close date | F | skips its zero check | still checks: `E2001` when not drained | #2642 | none | yes |
| G-6 | `currency_accounts` with no config | F | `TypeError` | `Equity:CurrencyAccounts` | #2642 | none | yes |
| G-7 | Plugin config read with `literal_eval` rules (`check_commodity "dict(a='b')"`) | F | `eval`, accepted | invalid configuration | runtime.rs | none | yes |
| G-8 | `commodity_attr "{'name': null}"` | F | `NameError` | accepted | commodity_attr.rs | none | yes |
| G-9 | Regex features Rust's engine lacks (lookaround, backreferences) in plugin configs | N | applied | refused by name | #2601, #2656 | py_regex.rs tests | yes |
| G-10 | `noduplicates`: an `event` and a `query` with the same fields | F | duplicates | different types never match | dedup.rs | `structural_directives_of_different_types_never_match` | yes |
| G-11 | `noduplicates` message | O | the repr of both entries | `Duplicate entry: <date> <summary>` | #2539 | `structural_duplicate_message_names_the_directive` | yes |
| G-12 | `document_discovery` and a file under an account never named | F | silent | warning | #1434, #1436 | `test_document_discovery_unknown_account_warns_not_errors` | yes |
| G-13 | `currency_accounts` posting order | O | grouped by currency | written order, neutralizing postings after | "Plugin Differences" | `currency_accounts.rs` tests | yes |
| G-14 | `effective_date` (five differences) | F | upstream `beancount_reds_plugins` | see "Plugin Differences" | | `effective_date.rs` tests | test |
| G-15 | `long_short`: closing a short is short-term | F | by holding period | always short-term | #2733, §2 | `test_capital_gains_long_short_written_option_held_over_a_year_is_short_term` | test |
| G-16 | `long_short` keeps the booked gain's number | O | recomputes it, so its scale differs | reclassifies the account only | `KNOWN_RUST_DIVERGENCES` | none | test |
| G-17 | `valuation`: no phantom `1E-7` lot, exact units | F | leaves `0.0000001` of a fund | exact | #2018, #2360 | `partial_sell_leaves_no_phantom_residual` | test |
| G-18 | `zerosum` rewrites a matched posting in place | O | removes it and appends it last | keeps its position | `KNOWN_RUST_DIVERGENCES` | `test_matched_posting_keeps_its_position` | test |
| G-19 | `check_option_assignment` edge cases | F | see §2 | see §2 | #2746 | `test_option_assignment_same_root_and_right_trade_falls_back` | test |
| G-20 | Plugin configs with `\N{NAME}` escapes or complex numbers | N | read by `literal_eval` | refused | py_literal.rs | `parses_as_literal_eval_parses` | test |
| G-21 | `beancount.ops.documents` declared in the default mode, which runs it anyway | F | discovers each file under `option "documents"` twice, two `document` entries | once (a second run skips a file a `document` already names); a missing file is still reported twice | #3239 | `test_declared_documents_discovers_documents` | yes |

### Short Examples

Rows with a section of their own above or below are not repeated here.

**P-16, P-17.** Accounts and numbers beancount reads differently:

```beancount
2024-01-01 open Assets:日本        ; beancount: Invalid account name
2024-01-02 * "x"
  Assets:日本  1,,000 USD          ; beancount: 1000 USD; rustledger: parse error
  Equity:Opening-Balances
```

**F-2.** `bean-format` keeps `-1,024 USD`, `+0.1 USD` and `{  100 USD }`;
`rledger format` writes `-1024 USD`, `0.1 USD` and `{100 USD}`, and
`2024-01-01 open Assets:Money USD` with single spaces.

**B-3, B-4.** Weights rustledger keeps exact where beancount's 28-digit
quotient leaves a residual:

```beancount
2024-01-02 *
  Assets:A     3 X @ USD           ; beancount: price 3.333333333333333333333333333,
  Assets:Cash  -10 USD             ;   then does not balance (-1E-27 USD)
```

No stored number balances a quotient that does not terminate exactly. The
balance check sums the residual as beancount does, in posting order to 28
significant digits, which rounds many such misses away (`EUR @ 17374 USD`
against `-3552760 USD` books `204.4871647289052607344307586 EUR`, exactly
`8.36E-23 USD` short, which 28 digits round to `3552760`), but not every one:
a solved number keeps at most 28 places where beancount's keeps 28
significant digits. So the check judges a number booking solved by whether it is the correctly rounded
exact solution: each solved posting allows `½ ulp(number) × |factor|` in
the currency its weight lands in, where the factor turns the number into
that currency (1 for units alone; the price or per-unit cost for units; the
units for a per-unit price or cost; 1 for a solved total). Booking records
which of a posting's numbers it solved, so the factor is that number's own
(#3423): a price solved against units of 15 or more digits keeps only the
places a 28-place scale leaves it, and its rounding is allowed in full
(`9024964022381449 EUR @ USD` against `-49 USD`, which beancount accepts as
well). A correctly rounded solved number passes even where beancount's own
28-digit product of it leaves a residual: `LOT {124751 USD}` solved against
`5335977 USD` and `-8443008 USD` books `24.90586047406433615762599097 LOT`
in both, and bean-check reports `(-0.000000000000000000001 USD)` for its own
interpolation. A posting a plugin passed back through its wire format carries only
the `__automatic__` mark, which does not say which number was solved; where
its weight is a product of two, the smaller allowance is taken, never more
than the true one. Numbers the author wrote allow nothing, so an imbalance
among them that beancount's arithmetic finds is still reported (#1240,
#3421).

The `sellgains` plugin compares a sale's priced value with its proceeds
using the same allowance (#3427). Its difference also contains how far the
price is from the cost, so each allowance there is capped by the rounding
the solved number actually left in the transaction's residual: units solved
to an exact quotient allow nothing. Beancount rounds every product to 28
digits, so its verdict on a solved number's last digit depends on where that
rounding falls. It accepts `DYNE {135.6559 USD} @ 135.6559 USD` against
`-1843 USD`, and so does rustledger. It rejects proceeds solved through
`EUR @ 3 USD` against a `10 USD` sale, a difference of its own rounding,
which rustledger accepts.

**B-5.** The written cost wins:

```beancount
2024-01-02 * "buy"
  Assets:Stock  10 AAPL {# 9.95 USD}   ; beancount books 1.990 per unit and balances
  Assets:Cash  -19.90 USD              ; rustledger: E3001, residual -9.95 USD
```

**B-6.** After buying `2.5 X {12.50 USD}`, a sale written `X {12.50 USD} @
15.00 USD` with `15.00 USD` cash and `-2.50 USD` of gains leaves
`2.5 X {12.50}, -1.0 X {12.50}` in beancount and `1.5 X {12.50}` here.

**B-20.** Both tools round an elided posting to the grid of its currency's
tolerance (here the `*` default's cents). Beancount keeps the rounded number
even when the balance check, whose USD tolerance comes from `-12.3456`'s own
four places, then rejects it; rustledger keeps a rounded number only while it
balances, and otherwise books the exact one:

```beancount
option "inferred_tolerance_default" "*:0.005"

2024-01-02 * "t"
  Assets:Cash  -12.3456            ; the account holds USD
  Equity:Open                      ; beancount: 12.35 USD, then
                                   ;   does not balance (0.0044 USD)
                                   ; rustledger: 12.3456 USD
```

**V-1, V-2.** Account errors beancount does not report:

```beancount
2024-01-01 open Assets:A
2024-01-02 * "zero to an unopened account"
  Assets:A   10 USD
  Assets:A  -10 USD
  Assets:Unopened                 ; interpolates to 0: E1001 here, silent in beancount
```

A transaction whose booking fails (`-1 HOOL {10 USD}` from an account holding
only `1 HOOL {20 USD}`) and that also posts to an unopened account gets the
booking error in both tools, and `E1001` too in rustledger.

**L-12.** With `link.beancount` a symlink to `real/txn.beancount`, which
holds one 10 USD transaction:

```beancount
2020-01-01 open Equity:Open
2020-01-01 open Assets:Cash
include "real/txn.beancount"
include "link.beancount"          ; the same file again
```

`bean-check` exits 0 and `bean-query` sums `Assets:Cash` to 20 USD: the
two paths differ as text, so beancount reads the file twice. Had the file
held an `open`, the second copy would show up only as `Duplicate open
directive`. A file included twice by the same text is `Duplicate filename
parsed` in both tools. rustledger compares the files' real paths, so the
second include is `Duplicate filename parsed: ".../link.beancount"` and
`Assets:Cash` is 10 USD. The real path has been the file's identity for
duplicate and cycle detection from the first release, and #2681 kept it
there on purpose when it made relative paths resolve next to the link:
reading one file twice is never what a ledger means.

**Q-1.** Three postings of 10, 5 and 1 USD on January 5 and 20 and February 5:

```sql
SELECT month, FIRST(balance) WHERE account = 'Assets:A' GROUP BY month
```

bean-query answers `10`, `11` for the two months, and `10`, `16` once
`LAST(balance)` is also selected; rustledger answers `10`, `16` either way.

**Q-3, Q-4, R-1.** Two three-way splits whose per-account totals need about
30 digits (the ledger in
`crates/rustledger-query/tests/open_on_summarize_test.rs`, `SPLITS`) leave an
exact `1.1E-26 USD` of residual and P&L before 2016. `FROM OPEN ON 2016-01-01`
books `Equity:Conversions:Previous 7E-26` and `Equity:Earnings:Previous 1E-25`
in bean-query, and `1.1E-26` and `-1.1E-26` here. `clamp_opt`, which
`rledger report --from` mirrors, moves `1E-25` to earnings in beancount and
`-1.1E-26` here. An income or expense lot held at cost (`-2 XYZ {5.25 USD}`)
rolls into earnings at cost, `-10.50 USD`, in both.

**Q-25.** rustledger answers with the price bean-query would use wherever
bean-query finds one: `getprice` and `convert` of an amount read the pair
itself (either direction), and `convert` of a position reads the pair, then
one hop through the position's cost currency, as beancount's
`convert_position` does. Only where both come up empty does it chain through
another currency. With

```beancount
2024-01-01 price GBP 4.80 SAR
2024-01-01 price USD 3.75 SAR
```

`getprice('GBP', 'USD')` is NULL in bean-query and `1.28` here, and
`convert` of `100.00 GBP` to USD is `100.00 GBP` there and `128.00 USD`
here. With

```beancount
2024-01-01 price HOOL 100 USD
2024-01-01 price USD 0.90 EUR
2024-01-01 price HOOL 80 GBP
2024-01-01 price GBP 1.20 EUR
```

`convert` of `10 HOOL {100 USD}` to EUR is `900.00 EUR` in both, through the
cost currency USD; `convert(units(position), 'EUR')` of the same lot, which
has no cost currency to go through, is `10 HOOL` in bean-query and
`960.00 EUR` here (through GBP, which ties with USD on date and sorts first).
`rledger report returns` values a holding by the same rule.

**G-1 to G-6.** Each built-in plugin reports or skips the case named in its
row, with that ledger and the plugin declared; for example
`plugin "beancount.plugins.check_average_cost" "0.1"`, a buy of
`10 AAA {100 USD}` and a sale `-1 AAA {90 USD}` from a `"NONE"` account fails
in beancount (`too far from the average cost (90 vs. 100)`) and passes here.

## Known Differences

### 1. Multi-Currency Transactions

Both engines refuse a transaction whose postings in different currencies do
not balance (`Assets:A 1 USD` against `Assets:B -1 EUR`, no price): each
currency must balance on its own unless a price or cost converts it. The
only difference is the report. beancount gives one error listing every
residual (`Transaction does not balance: (1 USD, -1 EUR)`), and rustledger
gives one `E3001` per unbalanced currency, on the same line.

### 2. Python Plugin Loading

rustledger runs a Python plugin file in a sandbox (see [Python Plugin Compatibility](plugins.md#python-plugin-compatibility)), but it does not import Python modules by name. A `plugin` line that names no native plugin:

- Parses successfully
- Reports `E8004` for a dotted module name (`plugin "mypackage.mymodule"`), or `E8005` in a build without the plugin runtimes, and `E8001` "Plugin not found" for a bare name no plugin has
- Matches Python beancount's behavior of failing on a plugin it cannot import

Rustledger has 33 native plugins. These 30 match Python beancount behavior:

- `auto_accounts`, `auto_tag`, `box_accrual`, `gain_loss`
- `long_short`, `check_average_cost`, `check_closing`, `check_commodity`
- `check_drained`, `close_tree`, `coherent_cost`, `commodity_attr`
- `currency_accounts`, `effective_date`, `forecast`, `generate_base_ccy_prices`
- `implicit_prices`, `leafonly`, `noduplicates`, `nounused`
- `onecommodity`, `pedantic`, `rename_accounts`, `rx_txn_plugin`
- `sellgains`, `split_expenses`, `unique_prices`, `unrealized`
- `valuation`, `zerosum`

Several of these (`unrealized`, `forecast`, `split_expenses`, `auto_tag`,
`zerosum`, `valuation`, `effective_date` and others) are not modules of
beancount 3.2.3; "match" means they match the Python plugin they came from.
Name them by their bare name (`plugin "unrealized"`) or their third-party
module path, never `beancount.plugins.<name>`: see below.

`check_option_expiry` and `check_option_assignment` match `beancount_options.check_option_expiry` and `beancount_options.check_option_assignment` from [beancount-options](https://github.com/rustledger/beancount-options), the Python package that holds the counterparts of rustledger's option plugins. `check_option_assignment` differs on amounts past the supported decimal range (native reports the assignment as not checked) and on a config string (a warning natively, an error in beancount). Until beancount-options mirrors the fix for issue #2746 ([rustledger/beancount-options#6](https://github.com/rustledger/beancount-options/issues/6)), it also differs on an assignment entry that trades a second option of the same root and right: natively that trade's cash is not read as a commission, so the exact figure is required.

`long_short` deliberately diverges from its Python counterpart (`beancount_reds_plugins.capital_gains_classifier.long_short` 0.4.0, and `beancount_ln_plugins.ln.long_short`): closing a written option or any short position is always short-term whatever its holding period (US IRC 1234(b), and 1233(a) for short sales), where the Python plugin books it by holding period like a sale of a long lot, and a cover's gain carries the posting's sign. `rledger report capgains` already applied the short rule; the plugin now matches it (issue #2733).

A native plugin is named by exactly one of: its bare name (`zerosum`),
beancount's module path for it when beancount 3.2.3 ships that module
(`beancount.plugins.leafonly`; the list is
`rustledger_plugin::BEANCOUNT_MODULES`), or the exact module path of the
third-party plugin it replaces (`beancount_reds_plugins.zerosum.zerosum`; the
list is `rustledger_plugin::THIRD_PARTY_MODULES`). Any other module path is
not native, so a misspelled one (`beancount.plugin.unrealized`) is not found,
as beancount does not find it either.

The modules beancount 3.2.3 ships in `beancount/plugins/` are `auto`,
`auto_accounts`, `check_average_cost`, `check_closing`, `check_commodity`,
`check_drained`, `close_tree`, `coherent_cost`, `commodity_attr`,
`currency_accounts`, `implicit_prices`, `leafonly`, `noduplicates`,
`nounused`, `onecommodity`, `pedantic`, `sellgains` and `unique_prices`. A
`beancount.plugins.<name>` for any other native plugin
(`beancount.plugins.unrealized`, `beancount.plugins.zerosum`, ...) used to run
the native plugin, where `bean-check` fails with `ModuleNotFoundError`; it is
now `E8001` too, naming the bare name to use instead (issue #3230):

```text
Plugin not found: "beancount.plugins.unrealized": beancount 3 ships no such module; name the native plugin by its bare name: plugin "unrealized"
```

Additionally, `document_discovery` auto-discovers documents from `option "documents"` directories.

Beancount's own `beancount.ops.pad`, `beancount.ops.balance` and `beancount.ops.documents` are not imported either: they name rledger's built-in checks, which a raw-mode ledger declares to run them, with what bean-check 3.2.3 does in each mode (see [Beancount's own plugins](plugins.md#beancounts-own-plugins-beancountops)).

**Workaround**: Use rustledger's native plugins where available, or remove unsupported plugin directives.

### 3. Push/Pop Meta and Tag Validation

Both engines report the same four mistakes: a `poptag` or `popmeta` of
something never pushed (`P0020`, `P0022`), and a `pushtag` or `pushmeta`
never popped (`P0021`, `P0023`). The difference is where an unpopped push is
reported: beancount reports it at the end of the file (`<load>:0`),
rustledger on the `pushtag` or `pushmeta` line. See the `grammar-*` rows of
[Upstream Check Coverage](upstream-checks.md).

Which pushes and pops take effect is the same in both, around syntax errors
too: one on a line beancount's grammar rejects changes nothing, and one its
error recovery reads in the middle of a broken line (`  poptag #trip` in a
transaction's body, `option "a" "b"pushtag #t`) takes effect. rustledger
reads both from its model of beancount's grammar (the error oracle).

### 4. Deprecated and Unknown Options

Both engines report an unknown option name (`E7001`, beancount's `Invalid
option`), an option that may not be set (`E7005`), and each of beancount's
three deprecated options (`E7004`: `inferred_tolerance_multiplier`,
`allow_pipe_separator`, `allow_deprecated_none_for_tags_and_links`), with an
invalid value for a known option reported as `E7002` or `E7008`. rustledger
reports them when it loads the file, on the option's line, where beancount's
parser reports them.

### 5. BQL Display Precision

Both tools render amounts through a "display context" that infers a typical
decimal precision for each currency from the amounts in the file. When most
amounts of a currency are integers, both show `111.11 USD` as `111 USD`. This
section used to say rustledger shows `111.11 USD`; it no longer does, and the
two agree on this ledger:

```
# File contains 1 USD, 2 USD and 111.11 USD
bean-query  SELECT position:  1 USD, 2 USD, 111 USD
rledger     SELECT position:  1 USD, 2 USD, 111 USD
```

The values are unchanged; only their rendering is rounded.

The per-currency precision the display context infers also differs in one
input: an amount in a `custom` directive (Fava's `custom "budget" ... 400.00
USD`) does not inform it here, where beancount's parser counts it. The scale
a budget line is written with is a choice about the declaration, not about
the amounts the ledger holds, and a budget report's figures are pro-rated
(see `DisplayContext::from_directives`).

### 6. Balance Tolerance Grammar

Beancount's tolerance grammar is `NUMBER ~ NUMBER CURRENCY`: one currency,
trailing, and it rejects any currency written before the `~`. Rustledger
follows it exactly (#2802): every form beancount refuses is diagnosed here
too.

| form | beancount 3.2.3 | rustledger |
|---|---|---|
| `1.00 ~ 0.01 USD` | ok | ok |
| `0.25 + 0.75 ~ 0.01 USD` | ok | ok |
| `1.00 ~ 0.005 + 0.005 USD` | ok | ok |
| `1.00 USD ~ 0.01 USD` | syntax error | **diagnosed (kept)** |
| `0.25 + 0.75 USD ~ 0.01 USD` | syntax error | **diagnosed (kept)** |
| `1.00 USD ~ 0.01 EUR` | syntax error | **diagnosed** |
| `1.00 ~ 0.001 0.02 USD` | syntax error | **diagnosed** |
| `1.00 ~ 0.01 ~ 0.02 USD` | syntax error | **diagnosed** |
| `1.00 USD ~ 0.01` | syntax error | **diagnosed (kept)** |
| `1.00 USD ~` | syntax error | **diagnosed** |

**Once laxer, now aligned.** `1.00 USD ~ 0.01 USD` and `1.00 USD ~ 0.01` used
to be accepted on purpose, because each has one reading. Nothing about
correctness needs that leniency, and a file that loads here and not in
beancount breaks for anyone who takes it back, so they are now syntax errors
here as well. The error does not drop the directive: the assertion still
loads with its one reading, so the file fails with one error rather than a
cascade (rows marked *kept*).

**Diagnosed for a reason.** The mismatched forms keep their specific
messages. A tolerance denominated in a currency the amount does not use
asserts something the model has no field for, a second juxtaposed number has
no reading at all, and a second `~` is reported as a second tolerance, not as
juxtaposed numbers. All of these used to be accepted, read in part, and the
remainder discarded without a word, and `rledger format` then wrote that loss
back to the file.

Pinned by `balance_tolerance_accepts_one_reading_and_diagnoses_none`, whose
table records what beancount does for each row (issues #2193, #2802).

### 7. Cross-File Booking Order

Directives sharing a date and type keep the order they were parsed in. Within
one file that matches Python's `(date, type_priority, lineno)`. Across
`include`s it does not, and the difference shows up in reported gains.

Python compares `lineno` values taken from different files, so a directive on
line 1 of a file included second sorts ahead of one on line 5 of a file
included first. Rustledger keeps include order: everything from the first
included file, in its own order, then the second.

Two same-date lots therefore enter the inventory in different orders, and a
FIFO sale whose lot-date comparison ties falls through to that order:

```beancount
; first.beancount, included FIRST, buy on line 5
2024-06-01 * "buy-at-10"
  Assets:S      1 HOOL {10.00 USD}
  Assets:Cash            -10.00 USD

; second.beancount, included SECOND, buy on line 1
2024-06-01 * "buy-at-20"
  Assets:S      1 HOOL {20.00 USD}
  Assets:Cash            -20.00 USD
```

Selling one unit at 30.00:

| | lot consumed | `Income:Gains` |
|---|---|---|
| beancount 3.2.3 | 20.00 | -10.00 USD |
| rustledger | 10.00 | -20.00 USD |

Swapping the two `include` lines pins each rule down: beancount is invariant
and reports -10.00 either way; rustledger tracks include order and reports
-20.00 in one arrangement, -10.00 in the other. Neither errors nor warns.

This one is deliberate. Ordering two directives by comparing a line number from
one file against a line number from a different file is not a fact about the
ledger -- adding a comment to one file silently changes which lot a sale in
another file consumes. Include order at least reflects how the author assembled
the ledger. Beancount's rule is not purely line-number driven either:
directives sharing a line number across files fall back to include order
through its own stable sort.

Ledgers that need a specific lot should name it (`{10.00 USD, 2024-06-01}`, or
a label) rather than relying on either tiebreak.

Fixture: `tests/fixtures/cross-file-order/`. Pinned by
`cross_file_same_date_directives_keep_include_order` (issue #2149).

### 8. Same-Date Directive Ordering in `#entries`

beancount sorts entries by `(date, type_priority, lineno)`, and its priorities
put Transaction, Pad, Note, Price, Event, Query, Commodity and Custom in ONE
bucket, tie-broken by line number. We do too, except for `pad`, which keeps a
priority of its own between `balance` and that bucket. `event` and `custom`
joined the transaction priority in issue #2576, and `commodity`, `note`,
`query` and `price` in issue #2629: before, a same-date `commodity` came out
ahead of the date's balances, and a `note`, `query` or `price` after every
transaction of its date, whatever line it was written on.

Visible when a `pad` shares its date with a `note`, `price` or `close`:

```text
bean-query   balance pad transaction note price close
rustledger   balance pad note price close transaction
```

Cosmetic: notes, prices and closes carry no postings, so no balance moves. The
balance-affecting case -- a pad sharing its date with an unrelated transaction
-- agrees, and a synthesized padding transaction sits at the end of its date
group in both tools rather than displacing entries ahead of it.

This is the same type-grouping-versus-`lineno` difference as issue #2149,
which also covers the cross-file half described in section 7. Pad placement
specifically is pinned by `merge_padding_into_sorted` and its tests (issue #2188).

### 9. Shorthand Command Column Names

`BALANCES` and `JOURNAL` name their columns differently:

| query | bean-query | rustledger |
|---|---|---|
| `BALANCES` | `account, SUM((position))` | `account, balance` |
| `JOURNAL` | `date, flag, MAXWIDTH(payee, 48), MAXWIDTH(narration, 80), ...` | `date, flag, payee, narration, ...` |
| `JOURNAL ... AT COST` | `..., cost(position), cost(balance)` | `..., position, balance` |

The rows agree in every case; only the labels differ.

bean-query's names are not chosen. `transform_journal` builds the query by
parsing a SQL string template whose targets carry no `AS` aliases, so the names
fall through to the generic "render the expression as its name" path --
`MAXWIDTH(payee, 48)` is a display-truncation call leaking into a column name,
and `SUM((position))` carries the doubled parens of its desugared expression.
Ours are what the template meant.

Keeping ours on purpose: matching would mean printing an implementation detail
of bean-query's query compiler as a user-facing column name. Recorded in
`KNOWN_HEADER_DIVERGENCES` in `scripts/compat-bql-test.py`, scoped to headers
so a data regression on the same query is still caught (issue #2221).

Contrast `PIVOT BY`, whose column names bean-query sets in its evaluator and
exposes through its API -- those are part of the result's structure and we do
match them (issue #2217).

### 10. Multi-Currency Inventory Rendering

`SELECT account, SUM(position) GROUP BY account` over a multi-currency result:

```text
bean-query   Assets:CORP," 100 CORP { 1 USD},        "
             Assets:Cash,"                  ,-100 USD"

rustledger   Assets:CORP,100 CORP { 1 USD}
             Assets:Cash,-100 USD
```

bean-query renders one field holding a slot per currency seen anywhere in the
result, empty slots padded so currencies line up vertically. That is its
`InventoryRenderer` doing table layout -- its API returns a plain `Inventory`
(`(100 CORP {1 USD})`), with no slots and no padding, which is what we emit.

The values agree. Reproducing the slots would mean carrying a column-alignment
artifact into a machine-readable format, where the padding has nothing to align
(issue #2222).

The slots are one case of a wider rule: bean-query's CSV goes through the same
renderers as its text table, so every number, amount and position column is
padded to line up too (`SELECT number, position` over `-1.5 USD` and
`-10.125 USD`, with its `\r\n` line endings, Q-45):

```text
bean-query   -10.125,-10.125 USD
              -1.5  , -1.500 USD

rustledger   -10.125,-10.125 USD
             -1.5,-1.500 USD
```

rustledger writes each value's own text, for the same reason (issue #3626).

### 11. PIVOT BY, ORDER BY and LIMIT

`ORDER BY` and `LIMIT` apply to the PIVOTED rows here; bean-query applies them
to the rows going IN to the pivot, and its pivot then re-sorts by the key.

```text
... GROUP BY account, year ORDER BY account DESC PIVOT BY account, year LIMIT 2

bean-query   Equity:O                  <- one row; DESC not visible
rustledger   Equity:O, Assets:B        <- two rows, in the requested order
```

Two consequences of bean-query's order: an explicit `ORDER BY` never reaches
the output, and `LIMIT` can change the result's SHAPE — limiting the rows going
in can leave a pivot value unrepresented, so a column disappears. `LIMIT 2` on
the query above with no `ORDER BY` drops the 2025 column entirely.

These are one decision, not two. bean-query's `ORDER BY` loss is an artifact
rather than a policy: `EvalPivot.__call__` sorts rows by the key column
immediately before `itertools.groupby`, which only groups ADJACENT equal keys,
so the sort is a precondition of grouping and discards the requested order as a
side effect. Nothing upstream tests `PIVOT BY` with either clause. Its `LIMIT`
behavior is coherent under its own model — pivot as a display reshape over a
finished query — but that model is what discards `ORDER BY`. Once the requested
order is honored on the pivoted rows, `LIMIT` has to count those same rows:
ordering one row set and limiting a different one would be incoherent.

So matching bean-query here is a package deal that includes silently ignoring
an explicit clause. Pinned by
`crates/rustledger-query/tests/pivot_pipeline_order_test.rs` (issue #2219).

The other axes match bean-query (issue #2440). The COLUMNS are the spread
values sorted by value, whatever the `ORDER BY`, as bean-query's
`sorted(keys)` and DuckDB's `PIVOT` lay them out; they used to follow the
order values first appeared in the sorted rows, so with no `ORDER BY` on the
spread column the layout was ledger order and one new transaction could
reorder it. With no `ORDER BY`, the ROWS are the row keys sorted, as
bean-query's are. One deliberate difference: a NULL spread value is a column
of its own, sorted first as `ORDER BY` sorts NULL, where bean-query fails with
`TypeError: '<' not supported between instances of 'str' and 'NoneType'`.
Pinned by `crates/rustledger-query/tests/pivot_axis_order.rs`.

### 12. SUM Over a Boolean

`sum(number > 0)` counts the rows where the comparison is true. Python sums
booleans as integers, so bean-query computes the same number -- but prints it
as `TRUE`:

```
$ bean-query -f csv f.bean "SELECT sum(number > 0) FROM #postings"
TRUE

$ rledger query -f csv f.bean "SELECT sum(number > 0) FROM #postings"
2
```

The values agree; only the rendering differs. bean-query types the result
column from its argument, so the integer it computed is formatted through the
boolean formatter. Through its API the number is visible:

```python
conn.execute("SELECT sum(number > 0) FROM #postings").fetchall()
# [(2,)]
```

We print the value. Reproducing `TRUE` would mean reproducing a display bug,
and `2` is what a user asking "how many postings are positive" means.

The same typing makes bean-query refuse to compare the count with a number:
`HAVING sum(number > 0) > 1` is `operator "greater(bool, int)" not
supported` there, since its compiler takes the sum's type to be `bool`.
rledger's function registry types it by its value, an `int` (#3581), so the
comparison runs.

`count(number > 0)` answers a different question -- it counts non-NULL
comparisons, so on the same data it is 4, in both tools.

Pinned by `crates/rustledger-query/tests/sum_over_booleans_test.rs` (issue
#2214).

### 13. Comparisons Against a Missing Value

A comparison with a NULL operand is NULL, in both tools. On a posting whose
transaction has no payee, `payee != ''`, `payee ~ 'x'` and `payee IN ('a')` are
each NULL rather than a boolean, so `count(payee != '')` is 0 and not the row
count.

This is agreement, not divergence, and is listed here because it is easy to
assume the opposite: `WHERE payee != ''` still filters those rows out, since
NULL is falsy. Only projecting or counting a comparison shows the difference.

`NOT (NULL)` is `TRUE` -- Python's rule, which beanquery follows, rather than
SQL three-valued logic. An empty collection is not NULL: `'food' IN tags` on an
untagged posting is `FALSE`, again in both tools.

Pinned by `crates/rustledger-query/tests/null_comparison_test.rs` (issue
#2213).

### 14. Adding to One Side of a Long-and-Short Holding

When an account holds a commodity both long and short, a posting whose cost
names a lot of its own sign adds a new lot on that side, dated the transaction
date:

```beancount
2020-01-01 * "a short at 101, a long at 102"
  Assets:Stock  -2 X {101 USD}
  Assets:Stock   5 X {102 USD}
  Assets:Cash  -308 USD

2020-01-05 * "buy 3 more at 102"
  Assets:Stock   3 X {102 USD}
  Assets:Cash  -306 USD
```

| | holdings after the buy |
|---|---|
| rustledger | `-2 X {101, 2020-01-01}`, `5 X {102, 2020-01-01}`, `3 X {102, 2020-01-05}` |
| Python beancount | `-2 X {101, 2020-01-01}`, `8 X {102, 2020-01-01}` |

Python's lot matching ignores sign. The account holds a short, so it treats
the buy as a reduction, matches the long 102 lot, and "reduces" that lot by a
positive amount, which grows it: the three units take the 2020-01-01
acquisition date. It also rejects the same posting, with `Not enough lots to
reduce`, when the quantity is larger than that lot. rustledger keeps the
purchase's own date, and accepts it whatever its size. Units and cost basis
agree.

Both reject a cost that matches no lot on either side (`-5 X {101 USD}` while
holding only `10 X {100 USD}`), so a mistyped cost still fails, and so does a
posting that names only a lot date or label.

Under AVERAGE booking, which Python beancount does not implement, the cost on
a reduction (a sale or a cover) is a claim about the pool it reduces, so a
cost that pool accepts as its average reduces the pool even when a lot on the
posting's own side costs the same (ADR 0007, issue #2958).

Pinned by `crates/rustledger-loader/tests/mixed_sign_holdings_test.rs` and the
core test `a_cost_matching_only_its_own_side_is_an_augmentation` (issue
#2384).

### 15. ORDER BY on Positions

`ORDER BY` sorts amounts by currency, then number, exactly as bean-query does
(beancount's `amount.sortkey`). Positions sort by beancount's
`Position.sortkey`: units currency rank, then cost number, cost currency and
units number. The rank puts a fixed list first, in order (`USD`, `EUR`, `JPY`,
`CAD`, `GBP`, `AUD`, `NZD`, `CHF`), so an operating currency sorts before the
commodities held against it. It differs in how it ranks every OTHER currency:

| | `ORDER BY position` on `2 GLD {130 USD}`, `2 VHT {40 USD}`, `1 GLD {10 USD}` |
|---|---|
| rustledger | `1 GLD {10}`, `2 GLD {130}`, `2 VHT {40}` |
| bean-query | `1 GLD {10}`, `2 VHT {40}`, `2 GLD {130}` |

beancount ranks an unlisted currency by the LENGTH of its name, although its
comment says "all the rest in alphabetical order". So all unlisted currencies
of one length tie, and their lots interleave by cost, the fault a currency key
exists to prevent; longer names also sort after shorter ones (`HOOL` before
`BRICKHOME`). rustledger ranks unlisted currencies alphabetically. Over the
repository's test ledgers, inventory `ORDER BY` agrees with bean-query on 143
of 148, and the five that differ are exactly this.

Inventories sort as beancount's `Inventory.__lt__` does, by their positions
sorted, compared in turn, with this position order. A position of zero units,
which rustledger keeps for a cost-less holding that nets to zero, holds nothing
and is left out, as beancount has none. Pinned by
`crates/rustledger-query/tests/order_by_amounts.rs` (issue #2445).

`MIN` and `MAX` over amounts, positions and inventories use this same order:
`MIN` returns the first value `ORDER BY` gives ascending, `MAX` the first it
gives descending. The order has ties between values that are not equal (two
lots that differ only in date or label, as in beancount's `Position.sortkey`);
those keep input order, and `MIN` and `MAX` both return the first of them.
bean-query's `MIN` does too; its `MAX` uses the tuple fallback described
below, which compares the lot dates and picks the later lot. `MIN` agrees with
bean-query, except over positions whose currencies the rank above orders
differently: `min(position)` over `2 X {20 USD}` and `1 Y {5 USD}` is
`2 X {20 USD}` here and `1 Y {5 USD}` in bean-query, as with `ORDER BY`. `MAX`
differs where values span currencies, deliberately:
bean-query's `MAX` keeps a value when `value > current`, and beancount's
`Amount` and `Position` define only `<`, so `>` falls back to plain tuple
comparison, number first.

| | over `Assets:A` holding `5 EUR` and `3 USD` |
|---|---|
| `SELECT units(position) AS u ORDER BY u` (both) | `5 EUR`, `3 USD` |
| rustledger `min(units(position)), max(units(position))` | `5 EUR`, `3 USD` |
| bean-query `min(units(position)), max(units(position))` | `5 EUR`, `5 EUR` |

bean-query's `MAX` names as largest the value its own `ORDER BY` sorts first.
Under beancount's comparisons `5 EUR < 3 USD` and `5 EUR > 3 USD` are both
true, so its `MAX` follows no order at all. Within one currency the two agree.
Across currencies neither rule measures size: rustledger's `MAX` of `-30 USD`
and `10 EUR` is `-30 USD`, the last value in currency order. Pinned by
`crates/rustledger-query/tests/min_max_amounts_test.rs` (issue #2447).

### 16. PRINT Output Layout

`PRINT` writes each entry the way `rledger format` writes it, so the layout
comes from rustledger's formatter, not beancount's printer. This table lists
layout differences only. The loader differences elsewhere on this page show
up in `PRINT` as well:

| | rustledger | bean-query |
|---|---|---|
| `open` | `2024-01-01 open Assets:Cash USD` | account padded to a fixed column, then `USD` |
| `price` | `2024-01-03 price X 110 USD` | number right-aligned at a fixed column |
| `balance` | `2024-01-04 balance Assets:Cash -300 USD` | number right-aligned at a fixed column |
| failing `balance` | the assertion only | adds `; Diff: <amount>` |
| postings | aligned within each entry | aligned within each entry |
| `render_commas` | no separators | separators |
| comments inside a transaction | kept | dropped |
| empty payee or narration | `""` kept | omitted |
| newline in a string | `\n` escape | raw newline |

The fixed columns are beancount's printer layout. rustledger keeps one
canonical form for every directive it writes as text (`rledger format`,
`rledger add`, `rledger extract`, the component's `format.entry`), so
anything `PRINT` prints is already formatted. Metadata keys come out in
source order on both, and on every surface that writes an entry as text
(issue #3232). One
difference from `rledger format` remains: `rledger format` aligns postings
across a whole file, and `PRINT`, like bean-query, aligns each entry on its
own. `PRINT` writes no thousands separators, as plain `rledger format` writes
none; `rledger format --ledger` adds the ones a ledger's `render_commas`
declares.

Over the 742 files of the downloaded compatibility corpus, 342 of the 615
that both tools print (bean-query fails on 45 more, and rustledger declines
82 that did not parse or book, #1908) come out identical, or identical but
for spacing. The rest differ by the rows above, or by the loader differences
listed elsewhere on this page (decimal precision, booking, plugins), which
`SELECT` shows as well. Pinned by
`crates/rustledger-query/tests/print_entry_stream.rs` (issue #2426).

### 17. Cost Currencies Beancount Refuses to Categorize

Both engines report a posting whose cost and price currencies are both written
and differ (`2 HOOL {11.00 EUR} @ 14.50 USD`: `Cost and price currencies must
match`), a purchase and a sale alike, at parse time. What follows differs for
a sale: beancount books it, and rledger does not, whether it reduces a lot,
opens a short or sells under NONE. The price says what the units fetched in one
currency and the lot what they cost in another, so with no exchange rate the
sale has no computable gain, and booking it put a gain in two currencies
(#2571). rledger reports that it did not book the sale (`sale from ... not
booked`), since a later balance assertion then sees the unsold units.

Both engines give a cost spec written without a currency (`{}`) the currency
of beancount's `categorize_by_currency`, so `-1 HOOL {}` beside
`Assets:Cash 13.00 USD` matches no EUR lot (issue #2571). Two more cases
differ:

| Ledger | rustledger | Python beancount |
|---|---|---|
| A `{}` sale whose only other postings are auto-postings, from an account holding lots in two cost currencies | sells by the account's booking method (FIFO: the oldest lot) | `Failed to categorize posting` |
| A `{}` sale of X whose only other group is X itself (`10 X` moved in beside `-4 X {}`) | reads the cost currency from the account's lots, and sells | takes X as the cost currency, and `No position matches` |

In the unresolved `{}` sale nothing names a currency: the account's method
names the lot, as for any `{}` sale, and the auto-postings absorb whatever it
cost. Beside a posting that does name one, rustledger refuses the sale too.
And no lot of X is held at a cost in X, so the commodity's own postings say
nothing about which lot a sale takes (a purchase there keeps beancount's cost
in X). Each answer is well defined and is what rustledger booked before #2571,
so it is kept; whether to refuse them as beancount does is an open decision.

One more, older than #2571 and outside it: a cost spec with no currency on
a posting that does not reduce a lot (a purchase, a sale under NONE, or one
opening a short), where no step of beancount's rule resolves the currency,
still takes the currency rustledger infers from the other postings, where
beancount refuses (`Failed to categorize posting`). No gain lands in two
currencies there. The other postings include a sale in the same transaction,
whose cost comes from its lot: `-10 HOOL {}` out of a USD lot beside
`10 HOOL {}` into another account books the purchase at that USD cost. Where
nothing in the transaction names a currency at all (`10 HOOL {}` beside
`5 HOOL {}`, or `{2024-01-01}`, `{"label"}`, `{100}`), there is nothing to
infer: rustledger refuses the posting as beancount does (`cannot infer the
cost currency of the ... posting`), rather than book the lots without a cost
and accept a transaction that balances nothing (#3580).

Pinned by `test_parse_reports_a_cost_and_price_currency_mismatch`
(`crates/rustledger-parser/tests/stray_char_matrix.rs`), by
`crates/rustledger-booking/tests/cost_currency_2571.rs`
(`an_unresolved_empty_cost_sells_by_the_accounts_method`,
`the_commoditys_own_postings_do_not_name_its_cost_currency`) and by
`crates/rustledger-loader/tests/empty_cost_no_currency_3580.rs`.

### 18. Total Prices and Total Costs That Do Not Divide Evenly

rustledger weighs a total price (`@@`) at the total as written. Beancount
divides it into a per-unit price, rounded to 28 significant digits, and
multiplies that back when it checks the balance. When the total does not
divide evenly by the units, beancount is left with a tiny residual:

```beancount
2024-01-02 * "buy"
  Assets:Stock  3 HOOL @@ 1000 USD
  Assets:Bank  -1000 USD
```

The `@@` posting weighs `999.9999999999999999999999999 USD` in beancount, so
with whole-number amounts (a zero tolerance) bean-check reports `Transaction
does not balance: (-0.0000000000000000000000001 USD)`. rustledger weighs it
at `1000 USD` and the transaction balances, as written. With a non-zero
tolerance (`1000.00 USD`) both accept it.

This is deliberate: the residual comes only from rounding the division, and
refusing a transaction balanced to the cent would be wrong. A total that is
really off (`-999.99 USD` here) is still refused. The BQL `weight` column
is not the written total: it is the units times the booked per-unit price,
`999.9999999999999999999999999 USD` here, as in beancount (#2031, closed as
won't-fix). Pinned by
`crates/rustledger-loader/tests/total_price_face_value_test.rs` (issue #2831).

The same holds for a lot bought at a total or compound cost
(<span v-pre>`{{1525.49 USD}}`</span>, `{286.04 # 2.75 USD}`) and later sold whole: rustledger
weighs the sale at the lot's exact total, beancount at its per-unit cost
(rounded to 28 significant digits) times the units, and the balance is
checked on those weights.
Two consequences:

- A sale balanced to the edge of its tolerance balances in both. Its
  residual from the lot's total is compared, never one inflated by the rounded per-unit cost (a
  whole sale of `19.25 VTI {94.94 # 3.83 USD}` beside another lot, residual
  exactly `-0.005` against a tolerance of `0.005`, was reported unbalanced
  here).
- An elided gain that falls exactly on a half-cent can differ by one cent.
  `17.125 ACME {286.04 # 2.75 USD}` sold whole at `80.23` against `1373.94`
  cash leaves exactly `3527.245`, which rounds half-even to `3527.24 USD`
  here; beancount's rounded per-unit cost makes it
  `3527.245000000000000000000001`, which it books as `3527.25 USD`. Only a
  gain the rounding residue pushes across a half-cent differs, and the
  semantic differential counts such a ledger as this deviation.

Pinned by `crates/rustledger-loader/tests/exact_lot_total_test.rs`.

Printing such a lot (BQL `PRINT`, or any caller of the core printer that
hands it booked directives) writes its total, <span v-pre>`{{100 EUR, 2023-01-01}}`</span>, where beancount's printer writes the
rounded per-unit cost. Read back, the per-unit form is a different lot: it
weighs `99.99999999999999999999999999 EUR`, so a transaction with whole-number
amounts fails `check` (`E3001 … residual -1E-26 EUR`), and with a tolerance it
passes but its lot's total is no longer the written one. The total form books
the same lot again (#3462). A lot whose per-unit cost times its units is the
total exactly prints per-unit, as beancount prints it. beancount never meets
the zero-tolerance case, because it rejects the purchase.

The semantic differential compares numbers to 20 significant digits, so
the digits where the two part (21 to 28) are guarded by
`crates/rustledger/tests/exact_quotient_digits_test.rs` instead (#3340). It
pins every digit rledger books and prints at each division point: an
interpolated `@` price and `{}` cost (`3 X @ USD` against `-10 USD`), an `@@`
price, a <span v-pre>`{{T}}`</span> and a compound cost with an elided leg, a total-cost lot
sold whole, and an `AVERAGE` sale, with beancount's value beside each.

### 19. Amount Alignment With Wide Characters

`rledger format` aligns amounts by display width: the number of cells an
account name takes in a monospaced editor. East Asian Wide and Fullwidth
characters take two cells, combining marks none, and ambiguous-width
characters one (as most terminals render them). Emoji take the width
`unicode-width` gives them (two cells for emoji-presentation characters).

bean-format 3.2.3 handles such accounts in one of two ways, neither of which
lines the amounts up:

- **It leaves the line as written.** Its alignment regex,
  `[\p{Lu}][\p{L}\p{Nd}\-]*(?::[\p{Lu}\p{Nd}][\p{L}\p{Nd}\-]*)+` followed by
  whitespace, needs each component after the root to start with an uppercase
  letter or a digit, and every character to be a letter, a digit or a hyphen.
  So a posting to `Expenses:생활` or `Expenses:食品` (a component starting with
  a letter that has no case) does not match, and neither does an account with
  an emoji (`Assets:CORP✨`) or a combining mark anywhere in it (`Expenses:Cafe`
  followed by U+0301 COMBINING ACUTE ACCENT, a decomposed `é`). bean-format
  keeps whatever spacing such a line has, while still aligning every
  matching line, in that transaction and elsewhere in the file, to its one
  file-wide column. (A precomposed `Expenses:Café`, with U+00E9, matches;
  `é` takes one cell, so both tools align it the same way.)
- **It pads by code points.** When the account does match but contains a
  wide character (`Expenses:X생활`, fullwidth `Expenses:Ｆｏｏｄ`), the line is
  padded with Python's `len()`, so the wide character puts the amount further
  right on screen. Emoji and combining marks never reach this case; they
  always leave the line as written:

```beancount
2021-01-02 * "x"
  Expenses:X생활   12345 KRW
  Assets:Bank   -12345 KRW
```

That is bean-format's output: `Expenses:X생활` and `Assets:Bank` get the
same padding, so the Korean amount starts two cells to the right. rustledger
writes both kinds of line with the amounts ending in the same column on
screen.

This is deliberate: lining amounts up on screen is what alignment is for.
Only files with wide or combining characters in an account name or posting
flag are affected; for ASCII-only text, rledger's amount alignment is
unchanged by this. (It still differs from bean-format's in other ways:
bean-format also aligns dated `balance` and `price` lines, which widen the
posting column, and leaves other spacing as written, such as the gaps inside
`2021-01-01   open  Assets:Bank   USD`.) Pinned by
`crates/rustledger-parser/tests/format_display_width.rs` (issue #2852).

### 20. AVERAGE Booking and Cost Merging

Beancount 3.2.3 parses both but implements neither. A reduction from an
account booked `AVERAGE` fails with `AVERAGE method is not supported`, and a
cost spec holding `*` fails with `Cost merging is not supported yet`.
rustledger implements both: an `AVERAGE` account sells from the pool of its
lots at their average cost, and `{*}` reduces that pool from an account
booked any other way (ADR 0007,
`docs/reference/adr/0007-average-booking-realization.md`).

| Ledger | rustledger | Python beancount |
|---|---|---|
| A sale from an `AVERAGE` account holding two lots | sells at the pool's average cost | `AVERAGE method is not supported` |
| `-1 HOOL {*}` from an account holding two lots | sells from the merged pool | `Cost merging is not supported yet` |

This is deliberate: both are documented beancount syntax with well-defined
semantics, and a ledger that uses them cannot load in beancount at all, so
nothing that loads there changes here. A second `*` (`{*, *}`) is refused
in both (`Duplicate merge-cost spec` there, `duplicate merge marker` here).
Pinned by the `booking-average` and
`grammar-cost-merge` cases in `crates/rustledger/tests/fixtures/upstream-checks/`
(see [Upstream Check Coverage](upstream-checks.md)).

### 21. Plugins Declared in Included Files

Beancount 3.2.3 runs the plugins the top-level file declares and ignores a
`plugin` line in an included file: such a file's `auto_accounts` or
`implicit_prices` does nothing when the file is included. rustledger runs an
included file's plugins too, so a sub-ledger that declares the plugins it
needs still works when it is included, and runs each distinct plugin (its
name and config) once, from the first file that declares it, so a plugin
declared in the main file and again in an include does not add its entries
twice.

| Ledger | rustledger | Python beancount |
|---|---|---|
| `included.beancount` declares `plugin "beancount.plugins.implicit_prices"` | prices are added | no prices |
| Both files declare `implicit_prices` | it runs once | it runs once (the main file's) |

This is deliberate: a file that is checked on its own and also included
should mean the same thing both ways. Pinned by the rustdoc and tests of
`rustledger_loader::plugins_in_run_order` (issue #3042). The semantic
differential (`scripts/compat-semantic-parity.py`) counts a ledger with a
plugin only an included file declares as this deviation.

### 22. Posting Order in a Multi-Currency Transaction

Beancount's booking regroups a transaction's postings by the currency each
weighs in (its cost currency, else its price currency, else its own),
groups in the order they first appear; rustledger keeps the postings in the
order they were written. Amounts, costs and balances are the same; only the
order `print`, `#postings` and the journal show differs.

```beancount
2018-03-26 *
  Expenses:Travel:Airfare   30.00 GBP
  Expenses:Travel:Airfare    9000 AVIOS
  Assets:Rewards            -9000 AVIOS
  Liabilities:Airline      -30.00 GBP
```

| | posting order after loading |
|---|---|
| beancount 3.2.3 | `30.00 GBP`, `-30.00 GBP`, `9000 AVIOS`, `-9000 AVIOS` |
| rustledger | as written |

This is deliberate: the written order is the author's, and regrouping it is
an artifact of how beancount's booking walks currency groups. The semantic
differential (`scripts/compat-semantic-parity.py`) counts a ledger whose
only difference is this regrouping as this deviation.

### 23. A Written `filename` or `lineno`

Beancount takes an entry's location from its metadata: the parser sets
`filename` and `lineno` to the real position, then a key the directive
writes itself replaces them. So a directive that writes `lineno:` or
`filename:` is placed there, and so are its errors. rustledger always
places an entry at its real position: errors, LSP ranges and BQL's
location columns all use it, and the written keys stay ordinary metadata.

```beancount
2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:Food USD

2024-01-02 * "lunch"
  lineno: 999
  Assets:Cash   -10 USD
  Expenses:Food   9 USD

2024-01-03 document Assets:Cash "missing.pdf"
  filename: "elsewhere.beancount"
  lineno: 42
```

| | the unbalanced transaction | the missing document |
|---|---|---|
| `bean-check` 3.2.3 | `ledger.beancount:999: Transaction does not balance: (-1 USD)` | `elsewhere.beancount:42: File does not exist` |
| `rledger check` | `E3001` at `ledger.beancount:4` | `E8001` at `ledger.beancount:9` |

In BQL, the location columns differ and the metadata functions agree: both
tools' `meta()` and `entry_meta()` read the written keys. On the same
ledger with the transaction balanced:

| query | bean-query 0.2.0 | `rledger query` |
|---|---|---|
| `SELECT type, lineno FROM #entries` | `999` for the transaction, `42` for the document | `4` and `9`, the real lines |
| `SELECT filename FROM #entries WHERE type = 'document'` | `elsewhere.beancount` | the ledger's path |
| `SELECT meta('lineno') FROM #transactions` | `999` | `999` |
| `SELECT entry_meta('lineno'), meta('lineno')` (postings) | `999`, and each posting's own line (`6`, `7`) | the same |
| `SELECT meta('filename'), meta('lineno') FROM #documents` | `elsewhere.beancount`, `42` | the same |

A posting is not moved in either tool: beancount sets a posting's
`filename` and `lineno` before its written keys, so it reports a written one
as a repeated key (`Duplicate posting metadata field`), and so does
rustledger. Q-13 is the same rule for the `lineno` column read past a
metadata key of that name.

This is deliberate: the real position is what an editor, the LSP and a
reader of an error need, and a written location key is almost always
accidental or left by a converter. Checked with bean-check 3.2.3,
bean-query 0.2.0 and rustledger at `dcc8fc48fe1`. Pinned by
`crates/rustledger-loader/tests/written_location_meta_test.rs`, and named
at `rustledger_loader::SourceMap::locate`. The semantic differential
(`scripts/compat-semantic-parity.py`) counts a ledger whose only difference
is this relocation as this deviation (`written-location`), which is how the
fixture `tests/compatibility/files/bql/written_location_meta.beancount` is
compared there.

## Parse-Error Differences

rledger reports beancount 3.2.3's syntax errors on the same lines and in the
same number, as measured by `scripts/compat-parse-error-parity.py`. The
parser computes them from a reference model of beancount's parser: a
clean-room LALR grammar and lexer specification from
[pta-standards](https://github.com/rustledger/pta-standards)
(`formats/beancount/v3/grammar/`, MIT), replayed with bison's error recovery
(`crates/rustledger-parser/src/cst/oracle/`). Where rledger deliberately
reports differently, the difference is one named overlay in
`cst/oracle/beancount/overlays.rs`, documented below. The parity harness
normalizes the same differences.

### P1. A BOM at the Start of the File

A UTF-8 byte-order mark at byte 0 is stripped, and the file parses as if it
were not there. beancount reads it as the start of an invalid token and
reports `Invalid token` on line 1. Overlay `byte-0-bom`. A BOM anywhere else
is reported (`P0026`), a second one right after the first included: only the
first is stripped, and line 1 is then read as a line starting with a BOM is
anywhere else (`<BOM><BOM>; x` is an error there, not a comment), with the
same one `P0026` (`<BOM><BOM>*x` names the BOM, not the `x`).

### P2. An Error at the End of a Line

A syntax error found at the end of a line (`option "title"` with no value)
is reported on that line. beancount reports it on the next line, because
bison takes the line from its lexer, which has already read the `\n`. Overlay
`eol-error-on-failing-line` (issue #2993). An error at the end of the file is
on the statement's line on both.

### P4. A Tag Line After the First Posting

A line of tags or links after a transaction's first posting is reported on
that line. beancount's builder reports it on the transaction's first line.
Overlay `tags-after-first-posting` (issue #2575).

### P5. An Indented Comment After a Gap

A line of blanks and a `;` comment after a blank line, a column-0 comment, a
line beancount's lexer skips, or the top of the file (other such lines
between) is a comment. beancount reports `syntax error, unexpected INDENT`
there, since its grammar takes an indented line only inside an entry, and its
error recovery then stays quiet for a few tokens. After a directive that
takes no indented lines (`option`, `pushtag`, ...) both report it.
`rledger format` keeps such a comment's indent wherever it stands, as
bean-format does: moved to column 0 it would be an ordinary comment to
beancount too, and the error beancount reports there would be gone. Overlay
`indented-comment-after-gap`. Where beancount's recovery from that indent
swallows the next line, and the file holds no other error, rledger reports
the error it finds on that line (`  ; c` then `Z`): with no error at the
comment it has nothing to recover from, and a file rledger finds an error in
never comes out of its parse clean.

### P6. A BOM on an Orphan Indented Line

On an indented line that no entry continues, beancount reports the indent and
then each invalid token on the line. Where the line's invalid token holds a
BOM, rledger's BOM diagnostic (`P0026`) names it and stands for both, so the
line has one error where beancount has two. The rest of the line is held to
beancount's verdict as any line is: `  <BOM>x<CR>y` is `P0026` and an invalid
`y`, as beancount reports `<BOM>x` and `y`. Overlay `bom-orphan-line`; the
parity harness drops beancount's indent error on such a line
(`bom_orphan_lines`).

### P7. An Entry Before an Unreadable Line

No longer a difference (#3233). beancount drops an entry whose own lines
hold a syntax error, or whose next column-0 line starts with an invalid
token, and with it the errors its builder would report on that entry (too
many strings, an invalid booking method, a repeated metadata key). rledger
used to report those errors too; it does not load such an entry either, so
it now reports the syntax error only, as beancount does. The section stays
so the numbering of the others does not move.

### P8. Cost Merging

rledger supports cost merging (`{*}`, see section 20 above). beancount's
builder refuses it (`Cost merging is not supported yet`). It is no syntax
error to either. Overlay `cost-merge`.

### P9. An Expression That Cannot Be Evaluated

An arithmetic expression that divides by zero or overflows is reported where
it is (`invalid arithmetic expression`). beancount's C parser crashes on some
of these and, on a division by zero, replaces the next token with a lexer
error, so its errors there depend on what follows. This is a beancount bug
rledger does not copy (Python compatibility policy: fixable locally). An
expression holding a number beyond 28 digits is reported at that number, as
P10 below. Overlay `divide-by-zero`. The parity harness compares this error,
and P10's, only on a line beancount reports (`keep_rledger_errors`, by the
error's `number_error`).

### P10. Numbers Beyond 28 Digits

A number whose integer part needs more significant digits than rledger's
decimal type holds (about 28) is an error (`invalid number in amount (likely
exceeds 28-digit Decimal precision)`), where beancount's arbitrary-precision
decimals accept it. It is reported at the number wherever the number stands:
an amount, an `@` or `@@` price, a cost spec, a `price` or `balance` directive
and its tolerance, a metadata, `custom` or `pushmeta` value (the message names
the place: `in cost`, `in metadata value`, ...), alone or in an expression. Its
value is not loaded: a cost with such a number is unknown, a `price` or
`balance` directive whose amount holds it is dropped, a balance keeps no
tolerance, a metadata value has none (its key still counts: a repeat of it is
reported, as in beancount). On a line beancount reports an error
on, or skips while recovering from one, its verdict on the line stands
instead. See "Decimal Precision" in the project's `AGENTS.md`. Overlay
`decimal-precision`.

Decimal places past what fits are rounded when the number is read, as
Python's own arithmetic rounds at 28 significant digits:
`1.0000000000000000000000000000001 USD` loads as
`1.000000000000000000000000000`, and a float repr such as
`0.9990799999999999680966311643715016543865203857421875` as
`0.9990799999999999680966311644`, where beancount keeps every digit. The one
exception is a non-zero number that rounding would turn into zero:
`0.00000000000000000000000000000001 USD` used to load as `0E-28`, a non-zero
amount silently zero, where beancount reads `1E-32`. It is now the error above,
at the number (issue #3229). Rounding cannot flip a sign (the number's sign is
written apart from its digits, and a magnitude never rounds below zero), so
zero is the only wrong value it can reach. This is not fixable locally: the
value cannot be held, so rledger refuses it rather than load zero. Zeros past
the 28th decimal place change nothing and are accepted.

### P11. A BOM in an Account

beancount's lexer reads a word holding a BOM, with a `:` in it, as an
account, so its parser reports nothing there; its `Invalid account name` for
it is a load-time error in rledger's terms. rledger reports the mid-file BOM
(`P0026`) instead, once per line however many BOMs or accounts the line
holds, and no other syntax error on that line. Overlay `bom-in-account`.
The parity harness compares that `P0026` with beancount's rejection of the
account's name, where rledger reports it (`pair_bom_account_errors`).

### P12. A Repeated Metadata Key With the Same Value

A metadata key written twice on a transaction or on one of its postings is
reported on every repeat (`duplicate metadata field on entry`, `duplicate
posting metadata field`), and the first value stands. beancount reports a
repeat too, except one whose value is the same as the key's first value when
that value is `TRUE` or `FALSE`, an empty or one-character string, an
account, a tag, or empty (`kk:`): `kk: "x"` twice is silent there, while
`kk: "ab"`, `kk: USD`, `kk: 1`, a date or an amount twice is reported. Since
beancount compares each repeat with the first value, `kk: "a"`, `kk: "b"`,
`kk: "a"` is one error there and two here. The exception follows from how
beancount represents those values, not from a rule, so rledger does not copy
it (Python compatibility policy: fixable locally; issue #2897). No overlay:
the repeat is a check of beancount's builder, which the error oracle leaves
to rledger. Any other directive takes a repeated key's last value with no
error, in both.

### P13. A Capital Letter at the End of the Input

No longer a difference (#3233). beancount's lexer reads a lone capital
letter (its `CAPITAL` token, a one-letter currency) only before a space, a
tab or a `\n`, so one that is the last byte of an input with no final
newline (`\r`s after it included) is an invalid token there:
`…\n0861-02-13T` and `…open Assets:C A` give `Invalid token: 'T'` and `'A'`.
rledger reports the same invalid token, in an otherwise clean file too.
`rledger format` copies a directive holding a parse error as written, so it
leaves such a file as it is (adding the final newline by hand fixes it in
both tools). rledger used to accept the capital, so that formatting, which
writes a final newline on a clean file, would never turn an invalid file into
a valid one; matching beancount was chosen over that. The section stays so the numbering of the others does not move.

### P14. An Expression Nested Past beancount's Parser Stack

beancount's parser holds at most 10,000 states, and an arithmetic expression
is the one construct of its grammar that nests (every list in it keeps the
stack flat). An expression nested about 10,000 deep runs it out: at 9,986
`(` in a posting amount bean-check 3.2.3 accepts the file, at 9,987 it fails
the whole file with `MemoryError: Parser ran out of memory`, loading nothing
and naming no line. The depth at which this happens varies by a few with
where the expression stands, and a sign or a `(1+` counts toward it too.
rledger reads any depth (#3188), and reports the error where beancount's
parser would run out, from its emulation of that parser: one `P0012` ("the
input nests too deeply for beancount's parser") on the expression's line,
whatever else the file holds, with every other directive loaded and checked
as usual. Where the expression is also malformed (an unclosed `(`), rledger's
own error on that line stands for it. The emulation runs on a clean file
only if some line is at least 5,000 bytes long, which an expression that
deep needs. No overlay: the harnesses count beancount's side of such a file
as a crash, with no verdict to compare.

## BQL Query Compatibility

BQL (Beancount Query Language) compatibility was tested with 11 standard queries on 50 files:

| Query | Description |
|-------|-------------|
| `SELECT DISTINCT account ORDER BY account LIMIT 20` | List accounts |
| `SELECT COUNT(*) AS total` | Count postings |
| `SELECT currency, COUNT(*) GROUP BY currency` | Currency breakdown |
| `SELECT YEAR(date), COUNT(*) GROUP BY YEAR(date)` | Annual counts |
| `SELECT DISTINCT ROOT(account)` | Account roots |
| `SELECT DISTINCT LEAF(account)` | Account leaves |
| `SELECT account, SUM(position) GROUP BY account` | Balance summary |
| `SELECT MONTH(date), COUNT(*) GROUP BY MONTH(date)` | Monthly counts |
| `SELECT date, narration ORDER BY date LIMIT 10` | Transactions |
| `SELECT account, FIRST(date) GROUP BY account` | First dates |
| `SELECT MIN(date), MAX(date)` | Date range |

**Results: 100% data match**

These standard queries agree. The deliberate BQL differences beyond them are
the `Q-` rows of
[Deliberate Differences From Python beancount](#deliberate-differences-from-python-beancount).

## Plugin Differences

### The `effective_date` Plugin

rustledger runs `beancount_reds_plugins.effective_date.effective_date` natively
(by that module path or as `effective_date`). It moves the same
postings to the same holding accounts as upstream on an ordinary config, and
deliberately differs in five places:

| | rustledger | upstream |
|---|---|---|
| prefix matching | whole account components: `Expenses:Car` matches `Expenses:Car:Gas`, not `Expenses:Cards:Fee` | raw `startswith`, so `Expenses:Car` matches `Expenses:Cards:Fee` |
| two matching prefixes | the most specific wins, whatever the config order | the last one in config order, so a general prefix listed after a specific one shadows it |
| holding-account name | only the leading prefix is replaced: `Income:Interest:Income` becomes `Assets:Hold:Income:Interest:Income` | `str.replace` replaces every occurrence: `Assets:Hold:Income:Interest:Assets:Hold:Income` |
| a marked posting it cannot move | an error naming the posting, and the whole transaction left as written | no prefix matches: the plugin fails (`KeyError: ''`) and changes nothing; a non-date value: the posting is skipped silently; no amount: the plugin fails (`-None`) |
| the link | `edate-<yymmdd>-<n>`, `n` counting the entries of that date moved before it, so the same ledger always gets the same links; a moved entry added earlier on the same date renumbers the later ones of that date | `edate-<yymmdd>-<three random letters>` |

The rule behind the fourth row: a posting marked `effective_date` is either
moved or reported, never left in place beside siblings that moved. An
`effective_date` equal to the transaction's own date is an error in both, and
the transaction is left as written. A config `literal_eval` rejects is an
error in both and changes nothing; a falsy one (`{}`, `None`) means the
default config in both. A dict entry missing `earlier` or `later`, a
non-string account, or a truthy value that is not a dict is an error here as
soon as the config is read; upstream fails only when a posting reaches it.
The config reader follows Python's literal grammar, checked against
`ast.literal_eval` on hundreds of thousands of generated configs, with one
gap: a `\N{NAME}` escape is rejected here.

As upstream does, the new entry at the effective date keeps the transaction's
payee, tags, links and metadata, adding `original_date` and the link, and the
moved posting keeps its metadata, `effective_date` included. Pinned by the
tests in `crates/rustledger-plugin/src/native/plugins/effective_date.rs`.

### The `currency_accounts` Plugin

Both add the same neutralizing postings, with the same amounts, to the same
`Equity:CurrencyAccounts:<CUR>` accounts, and strip the same prices. Only the
order of a transaction's postings differs: beancount moves each currency
group's postings together, each followed by its neutralizing posting
(`EUR`, `-EUR`, `USD`, `-USD`), while rustledger keeps the postings in the
order they were written and appends the neutralizing ones after them
(`EUR`, `USD`, `-EUR`, `-USD`), as `zerosum` does. No balance moves either
way. Pinned by the tests in
`crates/rustledger-plugin/src/native/plugins/currency_accounts.rs`; the
semantic differential counts a posting-order difference in a ledger that
runs this plugin as this deviation.

## Running Compatibility Tests

```bash
# Inside nix develop shell:

# Download the full test suite first
./scripts/fetch-compat-test-files.sh   # Populates tests/compatibility/files

# Run BQL comparison (bean-query vs rledger)
python scripts/compat-bql-test.py
```

## Directory Structure

```
tests/compatibility/                    # Compatibility test suite
├── README.md                    # Test documentation
├── sources.toml                 # Source documentation and licenses
├── exclusions.toml              # Files excluded from the metric
├── bql-queries.toml             # BQL queries run by compat-bql-test.py
└── files/                       # beancount files (mostly gitignored, downloaded)
```

## Scripts

- `scripts/fetch-compat-test-files.sh` - Downloads full test suite from GitHub, each repository at the commit the script pins (bump with `--bump`, then regenerate `tests/baselines/`; see `tests/baselines/README.md`)
- `scripts/compat-bql-test.py` - BQL query comparison (bean-query vs rledger)

## Improving Compatibility

If you encounter a file that works with Python beancount but not rustledger:

1. Check if it uses Python plugins (expected to fail)
1. Check for multi-currency transactions without prices
1. File an issue at https://github.com/rustledger/rustledger/issues

______________________________________________________________________

*Generated: February 2026*
*Test environment: Beancount 3.2.0, beanquery 0.2.0, rustledger 0.15.0*
