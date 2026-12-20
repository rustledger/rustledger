//! Cross-check a sale's proceeds against its price.

use bigdecimal::BigDecimal;
use rust_decimal::Decimal;
use rustledger_core::PriceKind;
use rustledger_core::decimal::{add_python_scale, to_bigdecimal};

use crate::types::{
    DirectiveData, PluginAccountTypes, PluginError, PluginInput, PluginOp, PluginOutput,
    PostingData, PriceAnnotationView,
};

use super::super::{NativePlugin, RegularPlugin};
use super::utils::at_entry;

/// Plugin that cross-checks a sale's proceeds against the price it was sold
/// at, as beancount's `sellgains` does.
///
/// For a transaction whose postings at cost all carry a price, the priced
/// value of those postings (`-units × price`) must match, currency by
/// currency and within twice the transaction's tolerance, the weight of its
/// postings to Assets, Liabilities, Equity and Expenses accounts (Income is
/// left out: that is the gain the check lets you elide).
///
/// This replaces a check of rledger's own (#2600) that only warned when a
/// priced sale had no Income or Expenses posting at all, and so missed the
/// typo in the proceeds this plugin exists to catch.
///
/// The tolerance is inferred as beancount infers it, with the ledger's
/// `inferred_tolerance_default`, `tolerance_multiplier` and
/// `infer_tolerance_from_cost` options, and leaving out a posting booking
/// interpolated (its precision is booking's, not the ledger's): a cash leg
/// booking computed as `40.00` allows no slack. Plugins were given neither
/// the options nor the interpolation mark before #2653, so this used
/// beancount's default options and counted that leg's precision.
///
/// A number booking solved is allowed its own rounding, as the balance check
/// allows it (#3427): units solved through `{135.6559 USD}` against
/// `-1843 USD` do not terminate, and their priced value misses `1843` in its
/// last digit. See `ExactComparison`.
///
/// Amounts tied in beancount's print order (same-length currencies outside
/// its list, equal numbers) print in the order the postings come in, which
/// can differ from beancount's: its booking regroups a transaction's
/// postings by weight currency before plugins run, rledger's keeps them as
/// written.
///
/// Deliberate divergence: a `@@` total price is used exactly. beancount
/// turns it into a 28-digit per-unit price and multiplies back, so `-3 AAA
/// @@ 40 USD` against 40 USD of proceeds fails there by 1e-26.
pub struct SellGainsPlugin;

/// Amounts per currency, in the order each currency first appears, as a
/// beancount `Inventory` of plain amounts keeps them; a currency summing to
/// zero is dropped, as the inventory drops an empty position.
#[derive(Default, Clone)]
struct Amounts(Vec<(String, Decimal)>);

impl Amounts {
    fn add(&mut self, currency: &str, number: Decimal) {
        if let Some(i) = self.0.iter().position(|(c, _)| c == currency) {
            let sum = add_python_scale(self.0[i].1, number);
            if sum.is_zero() {
                self.0.remove(i);
            } else {
                self.0[i].1 = sum;
            }
        } else if !number.is_zero() {
            self.0.push((currency.to_string(), number));
        }
    }

    fn get(&self, currency: &str) -> Option<Decimal> {
        self.0.iter().find(|(c, _)| c == currency).map(|(_, n)| *n)
    }
}

impl std::fmt::Display for Amounts {
    /// As beancount prints an inventory, `(26 USD, 1 EUR)`, through the
    /// canonical [`rustledger_core::python_inventory_str`] (its
    /// `Position.sortkey` and stable sort), not a copy of it.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let positions: Vec<rustledger_core::Position> = self
            .0
            .iter()
            .map(|(currency, number)| {
                rustledger_core::Position::simple(rustledger_core::Amount::new(
                    *number,
                    currency.as_str(),
                ))
            })
            .collect();
        f.write_str(&rustledger_core::python_inventory_str(&positions))
    }
}

/// One currency's comparison redone exactly, for a difference the `Decimal`
/// sums put beyond the tolerance, as the balance check escalates a residual
/// (#1240): the priced value and the proceeds summed in `BigDecimal`, and
/// the rounding of each number booking solved allowed for (#3427, as #3421
/// did for the balance check), by the balance check's own allowance
/// (`rustledger_booking::calculate_residual_precise_with_allowance`), through
/// [`rustledger_booking::weights_precise_with_allowance`] (the proceeds,
/// weighed as the residual weighs them) and
/// [`rustledger_booking::priced_value_precise_with_allowance`] (the lots at
/// their price), each capped by the rounding the solved number really left.
/// A number the author wrote gets no allowance, so a typo in the proceeds,
/// or a price set apart from a cost booking solved units through, is
/// reported as before.
///
/// Deliberately not beancount's arithmetic: beancount rounds each product
/// and sum to 28 significant digits, so whether a solved number's last
/// digit passes there depends on where that rounding lands. Here it always
/// passes (the issue's `DYNE {135.6559 USD} @ 135.6559 USD` against
/// `-1843 USD`, which beancount accepts too), also where beancount's own
/// rounding makes the difference: proceeds solved through `EUR @ 3 USD`,
/// weighed `9.999999999999999999999999999 USD` there, are not reported
/// against a `10 USD` sale. As the balance check, this does not report a
/// number the author did not write.
struct ExactComparison {
    price: rustledger_booking::PreciseResidual,
    proceeds: rustledger_booking::PreciseResidual,
}

impl ExactComparison {
    fn new(txn: &rustledger_core::Transaction, roots: &PluginAccountTypes) -> Self {
        Self {
            price: rustledger_booking::priced_value_precise_with_allowance(txn),
            // The postings `process` sums as proceeds.
            proceeds: rustledger_booking::weights_precise_with_allowance(txn, |p| {
                p.cost.is_none() && is_proceeds(roots, &p.account)
            }),
        }
    }

    /// Whether `currency`'s priced value, `-Σ units × price`, is within
    /// `tolerance` of its proceeds once the solved numbers' rounding is
    /// allowed for.
    fn within(&self, currency: &str, tolerance: Decimal) -> bool {
        let get = |sums: &rustc_hash::FxHashMap<rustledger_core::Currency, BigDecimal>| {
            sums.get(currency).cloned().unwrap_or_default()
        };
        let difference = -get(&self.price.residuals) - get(&self.proceeds.residuals);
        let allowance = get(&self.price.allowances) + get(&self.proceeds.allowances);
        difference.abs() <= to_bigdecimal(tolerance) + allowance
    }
}

/// Whether a posting not at cost counts as proceeds: Assets, Liabilities,
/// Equity and Expenses, Income left out (the gain the check lets you elide).
fn is_proceeds(roots: &PluginAccountTypes, account: &str) -> bool {
    !roots.is_income(account) && (roots.is_balance_sheet(account) || roots.is_expense(account))
}

fn number(text: &str) -> Option<Decimal> {
    text.parse().ok()
}

/// A posting's price as `(number, kind, currency)`, when complete.
fn price_of(posting: &PostingData) -> Option<(Decimal, PriceKind, &str)> {
    match posting.price.as_ref()?.view() {
        PriceAnnotationView::Unit(a) => Some((number(&a.number)?, PriceKind::Unit, &a.currency)),
        PriceAnnotationView::Total(a) => Some((number(&a.number)?, PriceKind::Total, &a.currency)),
        _ => None,
    }
}

impl NativePlugin for SellGainsPlugin {
    fn name(&self) -> &'static str {
        "sellgains"
    }

    fn description(&self) -> &'static str {
        "Cross-check a sale's proceeds against its price"
    }

    fn process(&self, input: PluginInput) -> PluginOutput {
        let roots = &input.options.account_types;
        let mut errors = Vec::new();
        let tolerance_policy = super::utils::tolerance_policy(&input.options);
        let tolerance_options = tolerance_policy.options();

        for wrapper in &input.directives {
            let DirectiveData::Transaction(txn) = &wrapper.data else {
                continue;
            };
            // Only transactions whose lots at cost all have a price.
            let mut at_cost = txn.postings.iter().filter(|p| p.cost.is_some()).peekable();
            if at_cost.peek().is_none() || !at_cost.all(|p| price_of(p).is_some()) {
                continue;
            }

            let mut total_price = Amounts::default();
            let mut total_proceeds = Amounts::default();
            let mut readable = true;
            for posting in &txn.postings {
                let Some(units) = &posting.units else {
                    readable = false;
                    break;
                };
                let Some(units_number) = number(&units.number) else {
                    readable = false;
                    break;
                };
                if posting.cost.is_some() {
                    // The priced value of the lot sold: `-units × price`.
                    let (price, kind, currency) = price_of(posting).expect("checked above");
                    let Some(weight) = rustledger_booking::price_weight(units_number, price, kind)
                    else {
                        readable = false;
                        break;
                    };
                    total_price.add(currency, -weight);
                } else if is_proceeds(roots, &posting.account) {
                    // Otherwise the posting's weight, Income left out.
                    let (weight, currency) = if let Some((price, kind, currency)) =
                        price_of(posting)
                    {
                        let Some(w) = rustledger_booking::price_weight(units_number, price, kind)
                        else {
                            readable = false;
                            break;
                        };
                        (w, currency)
                    } else {
                        (units_number, units.currency.as_str())
                    };
                    total_proceeds.add(currency, weight);
                }
            }
            if !readable {
                continue;
            }

            let Ok(rustledger_core::Directive::Transaction(t)) =
                crate::convert::wrapper_to_directive_with(
                    wrapper,
                    input.options.use_total_cost_lot_matching,
                )
            else {
                continue;
            };
            let tolerances = rustledger_booking::transaction_tolerances(&t, &tolerance_options);
            let mut exact = None;
            let mut remaining = total_proceeds.clone();
            let invalid = total_price.0.iter().any(|(currency, price_number)| {
                // Twice the usual tolerance: rounding happens differently on
                // the two sides, and satisfying both by hand is hard.
                let tolerance = tolerances
                    .get(currency.as_str())
                    .copied()
                    .unwrap_or(Decimal::ZERO)
                    * Decimal::TWO;
                let proceeds = remaining.get(currency).unwrap_or(Decimal::ZERO);
                remaining.0.retain(|(c, _)| c != currency);
                (*price_number - proceeds).abs() > tolerance
                    && !exact
                        .get_or_insert_with(|| ExactComparison::new(&t, roots))
                        .within(currency, tolerance)
            });
            if invalid || !remaining.0.is_empty() {
                let mut difference = total_price.clone();
                for (currency, number) in &total_proceeds.0 {
                    difference.add(currency, -*number);
                }
                errors.push(at_entry(
                    PluginError::error(format!(
                        "Invalid price vs. proceeds/gains: {total_price} vs. {total_proceeds}; difference: {difference}"
                    )),
                    wrapper,
                ));
            }
        }

        PluginOutput {
            ops: (0..input.directives.len()).map(PluginOp::Keep).collect(),
            errors,
        }
    }
}

impl RegularPlugin for SellGainsPlugin {}
