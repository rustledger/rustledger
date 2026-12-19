//! Amount and cost formatting.

use super::escape_string;
use crate::{Amount, BookedCost, CostSpec, PriceAnnotation};
use rust_decimal::Decimal;

/// Format an amount through a config's optional number-display
/// context (#1766).
pub fn format_amount_with(amount: &Amount, config: &super::FormatConfig) -> String {
    format!(
        "{} {}",
        super::render_number(amount.number, amount.currency.as_str(), config),
        amount.currency
    )
}

/// Format a cost specification on a posting of `units` (`None` when the
/// posting's units number is not written).
///
/// The parser only ever emits `CostNumber::PerUnit` or `CostNumber::Total`,
/// so a spec as written prints as written. A booked `{{ total }}` lot
/// (`CostNumber::PerUnitFromTotal`) prints its derived per-unit in single
/// braces, as Python beancount's printer does, when that per-unit times
/// the units gives the total exactly (`4 X {{100 EUR}}` prints `{25 EUR}`),
/// and as its total when only that reads back as the same lot
/// (`3 X {{100 EUR}}` prints `{{100 EUR}}`, #3462).
pub fn format_cost_spec(
    spec: &CostSpec,
    units: Option<Decimal>,
    config: &super::FormatConfig,
) -> String {
    // Max 4 elements: amount, date, label, merge.
    let mut parts = Vec::with_capacity(4);

    // Amount (per-unit or total). Currency is required for either
    // shape; the per-unit / total distinction comes from the typed
    // `CostNumber` (post-#1164 the invalid both-set state is
    // unrepresentable). `PerUnitFromTotal` renders in per-unit form
    // to match Python beancount's post-booking output. `Total` uses
    // double braces — pre-fix this short-circuit-returned without
    // emitting date/label/merge, causing `{{1500 USD, 2024-01-15,
    // "lot1"}}` to round-trip as `{{1500 USD}}` (review A-3.9).
    let uses_double_braces = match spec.number {
        Some(crate::CostNumber::Total { .. }) => true,
        Some(crate::CostNumber::PerUnitFromTotal(b)) => prints_as_total(b, units),
        _ => false,
    };
    if let Some(curr) = &spec.currency {
        let render = |n| super::render_number(n, curr.as_str(), config);
        // A one-letter currency glued to the `,` or `}` after it is
        // beancount's invalid token (`{1 G}` holds `G}`, `{1 G, D}` holds
        // `G,`), so it keeps a blank after it: `{1 G }`, `{1 G , D}`, the
        // form the parser crate's canonical emitter writes too
        // (`super::is_lone_capital`).
        //
        // Stricter than Python: beancount's printer (bean-query 0.2.0
        // `PRINT`, beancount 3.2.3) writes `{1 G, 2024-01-02}`, which its own
        // bean-check rejects (`Invalid token: 'G,'`); we print text that
        // reads back.
        let blank = if super::is_lone_capital(curr.as_str()) {
            " "
        } else {
            ""
        };
        match spec.number {
            Some(crate::CostNumber::PerUnit { value: num }) => {
                parts.push(format!("{} {curr}{blank}", render(num)));
            }
            Some(crate::CostNumber::PerUnitFromTotal(b)) => {
                let number = if uses_double_braces {
                    b.total
                } else {
                    b.per_unit
                };
                parts.push(format!("{} {curr}{blank}", render(number)));
            }
            Some(crate::CostNumber::Total { value: num }) => {
                parts.push(format!("{} {curr}{blank}", render(num)));
            }
            Some(crate::CostNumber::Compound { per_unit, total }) => {
                parts.push(format!(
                    "{} # {} {curr}{blank}",
                    render(per_unit),
                    render(total)
                ));
            }
            None => {}
        }
    }

    // Date
    if let Some(date) = spec.date {
        parts.push(date.to_string());
    }

    // Label
    if let Some(label) = &spec.label {
        parts.push(format!("\"{}\"", escape_string(label)));
    }

    // Merge marker
    if spec.merge {
        parts.push("*".to_string());
    }

    if uses_double_braces {
        format!("{{{{{}}}}}", parts.join(", "))
    } else {
        format!("{{{}}}", parts.join(", "))
    }
}

/// Whether a booked `{{ total }}` cost on a posting of `units` prints as
/// its total rather than its per-unit cost: when only the total form reads
/// back as the same lot (#3462).
///
/// The per-unit form `{per_unit}` reads back weighing `per_unit × |units|`,
/// so it is the same lot only when that is the total EXACTLY. When the total
/// does not divide evenly (`3 X {{100 EUR}}`), the per-unit is rounded
/// (`33.33333333333333333333333333`) and the printed transaction weighs
/// `99.99999999999999999999999999 EUR`: it fails `check` (`E3001 … residual
/// -1E-26 EUR`) where the ledger it was printed from passed, or, with a
/// tolerance, passes as a lot whose total is no longer the written one.
///
/// The total form `{{total}}` reads back as the same lot when booking derives
/// this per-unit from it again: `py_div(total, |units|)`, the division
/// booking applies to a `{{T}}` augmentation and to the lot filter of a
/// `{{T}}` reduction (#2652). That holds for every lot bought at a total
/// (`{{100 EUR, 2023-01-01}}`), and for a reduction that takes a lot whole.
/// A reduction's share of a lot (`-1 X` of the 3) is rounded on its own, so
/// its total does not divide back to the lot's per-unit; neither form reads
/// back exactly, and it keeps the per-unit form, which at least names its lot.
/// Units the posting does not write leave nothing to check, and keep the
/// per-unit form too.
///
/// Stricter than Python, deliberately: beancount's printer (bean-query 0.2.0
/// `PRINT`) writes the per-unit form for every booked lot. With whole-number
/// amounts it never meets the uneven case, because bean-check 3.2.3 rejects
/// such a purchase in the first place (its 28-digit per-unit leaves the same
/// residual); rledger accepts it, weighed at the exact total
/// (compatibility.md §18), so it prints text that reads back (the rule of
/// #3382). A lot that divides evenly prints as beancount prints it.
fn prints_as_total(booked: BookedCost, units: Option<Decimal>) -> bool {
    let Some(units) = units.map(|units| units.abs()) else {
        return false;
    };
    crate::checked_mul_exact(booked.per_unit, units) != Some(booked.total)
        && crate::py_div(booked.total, units) == Some(booked.per_unit)
}

/// Format a price annotation through the config's optional
/// number-display context (#1766).
pub fn format_price_annotation(price: &PriceAnnotation, config: &super::FormatConfig) -> String {
    let sigil = price.kind.to_string();
    match &price.amount {
        Some(crate::IncompleteAmount::Complete(amt)) => {
            format!("{sigil} {}", format_amount_with(amt, config))
        }
        Some(inc) => format!("{sigil} {}", super::format_incomplete_amount(inc, config)),
        None => sigil,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BookedCost, CostNumber, CostSpec};
    use rust_decimal_macros::dec;

    #[test]
    fn cost_spec_per_unit_renders_single_braces() {
        let spec = CostSpec::empty()
            .with_number(crate::CostNumber::PerUnit { value: dec!(150) })
            .with_currency("USD");
        assert_eq!(
            format_cost_spec(&spec, None, &crate::format::FormatConfig::default()),
            "{150 USD}"
        );
    }

    #[test]
    fn cost_spec_total_renders_double_braces() {
        let spec = CostSpec::empty()
            .with_number(crate::CostNumber::Total { value: dec!(1500) })
            .with_currency("USD");
        assert_eq!(
            format_cost_spec(&spec, None, &crate::format::FormatConfig::default()),
            "{{1500 USD}}"
        );
    }

    #[test]
    fn cost_spec_per_unit_from_total_renders_as_per_unit() {
        // Python-compat post-booking rendering: the source `{{...}}`
        // becomes per-unit braces after booking derives a per_unit.
        // This is the load-bearing assertion for matching upstream
        // beancount's `Position.__str__` after booking — the original
        // `{{...}}` form is gone post-booking even in upstream.
        let b = BookedCost::new(dec!(150), dec!(300), dec!(2));
        let spec = CostSpec::empty()
            .with_number(CostNumber::PerUnitFromTotal(b))
            .with_currency("USD");
        assert_eq!(
            format_cost_spec(
                &spec,
                Some(dec!(2)),
                &crate::format::FormatConfig::default()
            ),
            "{150 USD}"
        );
    }

    /// #3462: a booked `{{100 EUR}}` lot of 3 units has the per-unit
    /// `33.33333333333333333333333333`, which times 3 is not 100, so the
    /// per-unit form would read back as a different, unbalanced lot. It
    /// prints as its total, with the date, label and merge marker, whatever
    /// the sign of the units. A lot that divides evenly, a share of a lot
    /// whose total does not divide back, and unwritten units print per-unit
    /// as before.
    #[test]
    fn test_format_cost_spec_uneven_total_prints_the_total() {
        let cfg = crate::format::FormatConfig::default();
        let date = crate::naive_date(2023, 1, 1).unwrap();
        let per_unit = crate::py_div(dec!(100), dec!(3)).expect("divides");
        let uneven = CostSpec::empty()
            .with_number(CostNumber::PerUnitFromTotal(BookedCost::new(
                per_unit,
                dec!(100),
                dec!(3),
            )))
            .with_currency("EUR")
            .with_date(date);
        assert_eq!(
            format_cost_spec(&uneven, Some(dec!(3)), &cfg),
            "{{100 EUR, 2023-01-01}}"
        );
        assert_eq!(
            format_cost_spec(&uneven, Some(dec!(-3)), &cfg),
            "{{100 EUR, 2023-01-01}}"
        );
        assert_eq!(
            format_cost_spec(
                &uneven.clone().with_label("l").with_merge(),
                Some(dec!(3)),
                &cfg
            ),
            "{{100 EUR, 2023-01-01, \"l\", *}}"
        );
        assert_eq!(
            format_cost_spec(&uneven, None, &cfg),
            format!("{{{per_unit} EUR, 2023-01-01}}")
        );
        let g = CostSpec::empty()
            .with_number(CostNumber::PerUnitFromTotal(BookedCost::new(
                per_unit,
                dec!(100),
                dec!(3),
            )))
            .with_currency("G");
        assert_eq!(format_cost_spec(&g, Some(dec!(3)), &cfg), "{{100 G }}");

        let even = CostSpec::empty()
            .with_number(CostNumber::PerUnitFromTotal(BookedCost::new(
                dec!(25),
                dec!(100),
                dec!(4),
            )))
            .with_currency("EUR")
            .with_date(date);
        assert_eq!(
            format_cost_spec(&even, Some(dec!(4)), &cfg),
            "{25 EUR, 2023-01-01}"
        );
        assert_eq!(
            format_cost_spec(&even, Some(dec!(-4)), &cfg),
            "{25 EUR, 2023-01-01}"
        );

        // A reduction's share of the uneven lot, rounded on its own: its total
        // does not divide back to the lot's per-unit, so `{{share}}` would
        // name no lot. It keeps the per-unit form, which does.
        let share = CostSpec::empty()
            .with_number(CostNumber::PerUnitFromTotal(BookedCost::new(
                per_unit,
                dec!(33.3333333333333333333333333),
                dec!(-1),
            )))
            .with_currency("EUR")
            .with_date(date);
        assert_eq!(
            format_cost_spec(&share, Some(dec!(-1)), &cfg),
            format!("{{{per_unit} EUR, 2023-01-01}}")
        );
    }

    #[test]
    fn cost_spec_empty_renders_braces() {
        let spec = CostSpec::empty();
        assert_eq!(
            format_cost_spec(&spec, None, &crate::format::FormatConfig::default()),
            "{}"
        );
    }

    #[test]
    fn cost_spec_currency_only_renders_bare() {
        // Pin the existing behavior: `format_cost_spec` only emits
        // currency when a number is present. A currency-only spec
        // renders as `{}` (currency is dropped). This matches Python
        // beancount's `Position.__str__` for currency-only lot
        // matches.
        let spec = CostSpec::empty().with_currency("USD");
        assert_eq!(
            format_cost_spec(&spec, None, &crate::format::FormatConfig::default()),
            "{}"
        );
    }

    #[test]
    fn cost_spec_total_preserves_date_label_merge() {
        // Pre-A-3.9 the Total arm short-circuited after writing the
        // amount, dropping date/label/merge. A round-trip through the
        // parser would silently lose those fields. Exact-match
        // assertion (review A-4.2) — pins delimiter, order, and
        // whitespace, not just field presence.
        let spec = CostSpec::empty()
            .with_number(CostNumber::Total { value: dec!(1500) })
            .with_currency("USD")
            .with_date(crate::naive_date(2024, 1, 15).unwrap())
            .with_label("lot1")
            .with_merge();
        assert_eq!(
            format_cost_spec(&spec, None, &crate::format::FormatConfig::default()),
            "{{1500 USD, 2024-01-15, \"lot1\", *}}"
        );
    }

    /// A one-letter currency glued to `,` or `}` is beancount's invalid token
    /// (`G,`, `G}`), so it keeps a blank after it in every cost shape; a
    /// longer currency keeps the tight form.
    #[test]
    fn test_format_cost_spec_one_letter_currency_keeps_a_blank() {
        let cfg = crate::format::FormatConfig::default();
        let date = crate::naive_date(2024, 1, 1).unwrap();
        let per_unit = |c: &str| {
            CostSpec::empty()
                .with_number(CostNumber::PerUnit { value: dec!(1) })
                .with_currency(c)
        };
        let cases = [
            (per_unit("G"), "{1 G }"),
            (per_unit("G").with_date(date), "{1 G , 2024-01-01}"),
            (per_unit("G").with_label("l"), "{1 G , \"l\"}"),
            (per_unit("G").with_merge(), "{1 G , *}"),
            (
                CostSpec::empty()
                    .with_number(CostNumber::Total { value: dec!(1) })
                    .with_currency("G"),
                "{{1 G }}",
            ),
            (
                CostSpec::empty()
                    .with_number(CostNumber::Compound {
                        per_unit: dec!(1),
                        total: dec!(2),
                    })
                    .with_currency("G"),
                "{1 # 2 G }",
            ),
            (
                CostSpec::empty()
                    .with_number(CostNumber::PerUnitFromTotal(BookedCost::new(
                        dec!(1),
                        dec!(2),
                        dec!(2),
                    )))
                    .with_currency("G")
                    .with_date(date),
                "{1 G , 2024-01-01}",
            ),
            (per_unit("GG").with_date(date), "{1 GG, 2024-01-01}"),
            (per_unit("GG"), "{1 GG}"),
        ];
        for (spec, want) in cases {
            assert_eq!(format_cost_spec(&spec, None, &cfg), want, "{spec:?}");
        }
    }

    #[test]
    fn cost_spec_per_unit_preserves_date_label_merge() {
        // Symmetric coverage for the per-unit shape (single braces).
        let spec = CostSpec::empty()
            .with_number(CostNumber::PerUnit { value: dec!(150) })
            .with_currency("USD")
            .with_date(crate::naive_date(2024, 1, 15).unwrap())
            .with_label("lot1")
            .with_merge();
        assert_eq!(
            format_cost_spec(&spec, None, &crate::format::FormatConfig::default()),
            "{150 USD, 2024-01-15, \"lot1\", *}"
        );
    }
}
