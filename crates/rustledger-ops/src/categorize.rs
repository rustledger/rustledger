//! Rules-based transaction categorization.
//!
//! The [`RulesEngine`] matches transaction payee/narration against a set of
//! rules to determine the contra-account. Rules can use substring matching,
//! regex patterns, or exact matching. They are evaluated in priority order
//! (highest first), with first match winning.
//!
//! The engine can also load the built-in merchant dictionary from
//! [`crate::merchants`] as low-priority fallback rules.

use crate::enrichment::CategorizationMethod;
use regex::Regex;
use rust_decimal::Decimal;
use std::sync::LazyLock;

/// Built-in merchant-dictionary regexes, compiled once on first use. Patterns
/// that fail to compile are skipped. Each entry pairs a case-insensitive,
/// unanchored regex with its `&'static` category and account; the `Regex` is
/// cheaply `Arc`-cloned into per-engine rules by [`RulesEngine::load_merchant_dict`].
static MERCHANT_REGEXES: LazyLock<Vec<(Regex, &'static str, &'static str)>> = LazyLock::new(|| {
    crate::merchants::MERCHANT_PATTERNS
        .iter()
        .filter_map(|entry| {
            regex::RegexBuilder::new(entry.pattern)
                .case_insensitive(true)
                .build()
                .ok()
                .map(|re| (re, entry.category, entry.account))
        })
        .collect()
});

/// A categorization rule.
#[derive(Debug)]
pub struct Rule {
    /// Optional name for this rule (for debugging/display).
    pub name: Option<String>,
    /// The pattern to match against payee/narration.
    pub pattern: RulePattern,
    /// The account to assign when this rule matches.
    pub account: String,
    /// Priority for ordering (higher = checked first). Default: 0.
    /// User rules should use positive priorities, merchant dict uses -1000.
    pub priority: i32,
}

/// Which transaction text a categorization rule can match.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleField {
    /// Try the payee first, then the narration.
    Any,
    /// Only the payee. A missing payee never matches.
    Payee,
    /// Only the narration.
    Narration,
}

/// Which signed-amount direction a categorization rule can match.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleDirection {
    /// A negative signed amount (money leaving the account).
    Outflow,
    /// A non-negative signed amount (money entering the account, including zero).
    Inflow,
}

impl RuleDirection {
    /// Determine the direction represented by a signed amount.
    ///
    /// Negative amounts are outflows; zero and positive amounts are inflows.
    #[must_use]
    pub fn from_signed_amount(signed_amount: Decimal) -> Self {
        if signed_amount < Decimal::ZERO {
            Self::Outflow
        } else {
            Self::Inflow
        }
    }
}

/// Pattern types for matching.
#[derive(Debug)]
pub enum RulePattern {
    /// Case-insensitive substring match (fast, no regex overhead).
    ///
    /// The stored value **must be lowercase** because [`RulesEngine::categorize`]
    /// lowercases input text before comparison using a case-sensitive `contains()`.
    Substring(String),
    /// Compiled regex pattern.
    Regex(Regex),
    /// Exact case-insensitive match.
    Exact(String),
}

impl RulePattern {
    /// Test if this pattern matches the given text.
    fn matches(&self, text: &str) -> bool {
        match self {
            Self::Substring(s) => text.contains(s.as_str()),
            Self::Regex(r) => r.is_match(text),
            Self::Exact(s) => text.eq_ignore_ascii_case(s.as_str()),
        }
    }
}

/// Result of a successful categorization match.
#[derive(Debug, Clone)]
pub struct RuleMatch {
    /// The matched account.
    pub account: String,
    /// Name of the rule that matched (if any).
    pub rule_name: Option<String>,
    /// How this match was determined.
    pub method: CategorizationMethod,
    /// Confidence score (1.0 for rules, lower for weaker matches).
    pub confidence: f64,
}

/// Rules engine for transaction categorization.
///
/// Evaluates rules by descending priority, in insertion order on ties.
/// The first matching rule wins, even if a later rule matches the payee.
/// Supports loading rules from user config, merchant dictionary, or both.
#[derive(Debug)]
pub struct RulesEngine {
    rules: Vec<(Rule, RuleField, Option<RuleDirection>)>,
}

impl RulesEngine {
    /// Create an empty rules engine.
    #[must_use]
    pub const fn new() -> Self {
        Self { rules: Vec::new() }
    }

    /// Add a rule matching either field and both amount directions.
    pub fn add_rule(&mut self, rule: Rule) {
        self.add_rule_for_field_and_direction(rule, RuleField::Any, None);
    }

    /// Add a rule after all rules with higher or equal priority.
    pub fn add_rule_for_field(&mut self, rule: Rule, field: RuleField) {
        self.add_rule_for_field_and_direction(rule, field, None);
    }

    /// Add a rule constrained to a text field and, optionally, amount direction.
    ///
    /// A missing direction matches both outflows and inflows.
    /// Rules are inserted after all rules with higher or equal priority.
    pub fn add_rule_for_field_and_direction(
        &mut self,
        rule: Rule,
        field: RuleField,
        direction: Option<RuleDirection>,
    ) {
        let index = self
            .rules
            .partition_point(|(r, _, _)| r.priority >= rule.priority);
        self.rules.insert(index, (rule, field, direction));
    }

    /// Load rules from substring-based mappings (existing `importers.toml` format).
    ///
    /// All patterns are lowercased. Priority is set to 0 (user rules).
    pub fn load_from_mappings(&mut self, mappings: &[(String, String)]) {
        for (pattern, account) in mappings {
            self.add_rule(Rule {
                name: None,
                pattern: RulePattern::Substring(pattern.to_lowercase()),
                account: account.clone(),
                priority: 0,
            });
        }
    }

    /// Load rules from regex-based mappings.
    ///
    /// Patterns that fail to compile are silently skipped.
    /// Priority is set to 0 (user rules).
    pub fn load_from_regex_mappings(&mut self, mappings: &[(String, String)]) {
        for (pattern, account) in mappings {
            if let Ok(regex) = regex::RegexBuilder::new(pattern)
                .case_insensitive(true)
                .build()
            {
                self.add_rule(Rule {
                    name: Some(pattern.clone()),
                    pattern: RulePattern::Regex(regex),
                    account: account.clone(),
                    priority: 0,
                });
            }
        }
    }

    /// Load the built-in merchant dictionary as low-priority rules.
    pub fn load_merchant_dict(&mut self) {
        // Merchant regexes are compiled once process-wide (see `MERCHANT_REGEXES`)
        // and cheaply `Arc`-cloned per engine. Recompiling them on every
        // `build_rules_engine` call — one per imported file — was a real cost;
        // this restores the cache the plain CSV path had before unification,
        // now shared by both the plain and enriched paths.
        for (regex, category, account) in MERCHANT_REGEXES.iter() {
            self.add_rule(Rule {
                name: Some((*category).to_string()),
                pattern: RulePattern::Regex(regex.clone()),
                account: (*account).to_string(),
                priority: -1000, // Below all user rules
            });
        }
    }

    /// Categorize a transaction by matching payee and narration against rules.
    ///
    /// Returns the first matching rule's account and metadata, or `None` if
    /// no rule matches. Direction-constrained rules do not match because this
    /// method has no signed amount; rules without a direction retain their
    /// existing behavior.
    pub fn categorize(&self, payee: Option<&str>, narration: &str) -> Option<RuleMatch> {
        self.categorize_inner(payee, narration, None)
    }

    /// Categorize a transaction using the sign of its signed amount.
    ///
    /// Negative amounts are outflows; zero and positive amounts are inflows.
    /// This is the amount after any importer sign inversion.
    pub fn categorize_with_signed_amount(
        &self,
        payee: Option<&str>,
        narration: &str,
        signed_amount: Decimal,
    ) -> Option<RuleMatch> {
        self.categorize_inner(
            payee,
            narration,
            Some(RuleDirection::from_signed_amount(signed_amount)),
        )
    }

    fn categorize_inner(
        &self,
        payee: Option<&str>,
        narration: &str,
        direction: Option<RuleDirection>,
    ) -> Option<RuleMatch> {
        let payee_lower = payee.map(str::to_lowercase);
        let narration_lower = narration.to_lowercase();

        for (rule, field, rule_direction) in &self.rules {
            if let Some(rule_direction) = rule_direction
                && direction != Some(*rule_direction)
            {
                continue;
            }

            let payee_matches = || {
                payee_lower
                    .as_deref()
                    .is_some_and(|p| rule.pattern.matches(p))
            };
            let matched = match field {
                RuleField::Any => payee_matches() || rule.pattern.matches(&narration_lower),
                RuleField::Payee => payee_matches(),
                RuleField::Narration => rule.pattern.matches(&narration_lower),
            };
            if matched {
                return Some(RuleMatch {
                    account: rule.account.clone(),
                    rule_name: rule.name.clone(),
                    method: if rule.priority <= -1000 {
                        CategorizationMethod::MerchantDict
                    } else {
                        CategorizationMethod::Rule
                    },
                    confidence: 1.0,
                });
            }
        }

        None
    }

    /// Number of loaded rules.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.rules.len()
    }

    /// Whether the engine has no rules.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }
}

impl Default for RulesEngine {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substring_match() {
        let mut engine = RulesEngine::new();
        engine.load_from_mappings(&[("amazon".to_string(), "Expenses:Shopping".to_string())]);

        let result = engine.categorize(Some("AMAZON MARKETPLACE"), "Order #123");
        assert!(result.is_some());
        assert_eq!(result.unwrap().account, "Expenses:Shopping");
    }

    #[test]
    fn substring_match_narration() {
        let mut engine = RulesEngine::new();
        engine.load_from_mappings(&[("coffee".to_string(), "Expenses:Dining:Coffee".to_string())]);

        let result = engine.categorize(None, "Morning coffee at the cafe");
        assert!(result.is_some());
        assert_eq!(result.unwrap().account, "Expenses:Dining:Coffee");
    }

    #[test]
    fn regex_match() {
        let mut engine = RulesEngine::new();
        engine.load_from_regex_mappings(&[(
            r"UBER(EATS)?".to_string(),
            "Expenses:Transport".to_string(),
        )]);

        let result = engine.categorize(Some("UBEREATS"), "food delivery");
        assert!(result.is_some());
        assert_eq!(result.unwrap().account, "Expenses:Transport");

        let result = engine.categorize(Some("UBER TRIP"), "ride");
        assert!(result.is_some());
    }

    #[test]
    fn no_match_returns_none() {
        let mut engine = RulesEngine::new();
        engine.load_from_mappings(&[("amazon".to_string(), "Expenses:Shopping".to_string())]);

        let result = engine.categorize(Some("STARBUCKS"), "Latte");
        assert!(result.is_none());
    }

    #[test]
    fn priority_ordering() {
        let mut engine = RulesEngine::new();
        // Low priority rule
        engine.add_rule(Rule {
            name: Some("general".to_string()),
            pattern: RulePattern::Substring("food".to_string()),
            account: "Expenses:Food".to_string(),
            priority: -100,
        });
        // High priority rule
        engine.add_rule(Rule {
            name: Some("specific".to_string()),
            pattern: RulePattern::Substring("food".to_string()),
            account: "Expenses:Groceries".to_string(),
            priority: 100,
        });

        let result = engine.categorize(None, "whole food market");
        assert!(result.is_some());
        assert_eq!(result.unwrap().account, "Expenses:Groceries");
    }

    #[test]
    fn user_rules_beat_merchant_dict() {
        let mut engine = RulesEngine::new();
        // User rule (priority 0)
        engine.load_from_mappings(&[("starbucks".to_string(), "Expenses:Coffee".to_string())]);
        // Merchant dict (priority -1000)
        engine.load_merchant_dict();

        let result = engine.categorize(Some("STARBUCKS"), "");
        assert!(result.is_some());
        let m = result.unwrap();
        assert_eq!(m.account, "Expenses:Coffee");
        assert_eq!(m.method, CategorizationMethod::Rule);
    }

    #[test]
    fn merchant_dict_as_fallback() {
        let mut engine = RulesEngine::new();
        engine.load_merchant_dict();

        // Netflix should be in the dictionary
        let result = engine.categorize(Some("NETFLIX.COM"), "");
        assert!(result.is_some());
        let m = result.unwrap();
        assert_eq!(m.method, CategorizationMethod::MerchantDict);
    }

    #[test]
    fn exact_match() {
        let mut engine = RulesEngine::new();
        engine.add_rule(Rule {
            name: None,
            pattern: RulePattern::Exact("rent".to_string()),
            account: "Expenses:Rent".to_string(),
            priority: 0,
        });

        // Exact match works
        let result = engine.categorize(None, "rent");
        assert!(result.is_some());

        // Substring doesn't match exact
        let result = engine.categorize(None, "rent payment");
        assert!(result.is_none());
    }

    #[test]
    fn test_rule_direction_from_signed_amount() {
        assert_eq!(
            RuleDirection::from_signed_amount(Decimal::new(-1, 0)),
            RuleDirection::Outflow
        );
        assert_eq!(
            RuleDirection::from_signed_amount(Decimal::ZERO),
            RuleDirection::Inflow
        );
        assert_eq!(
            RuleDirection::from_signed_amount(Decimal::new(1, 0)),
            RuleDirection::Inflow
        );
        assert_eq!(
            RuleDirection::from_signed_amount("-0.00".parse().unwrap()),
            RuleDirection::Inflow
        );
    }

    #[test]
    fn test_categorize_without_sign_skips_directional_rules() {
        let mut engine = RulesEngine::new();
        let rule = |account: &str| Rule {
            name: None,
            pattern: RulePattern::Exact("juniper supply".into()),
            account: account.into(),
            priority: 0,
        };
        engine.add_rule_for_field_and_direction(
            rule("Expenses:Supplies"),
            RuleField::Payee,
            Some(RuleDirection::Outflow),
        );
        engine.add_rule_for_field(rule("Expenses:General"), RuleField::Payee);

        assert_eq!(
            engine
                .categorize(Some("Juniper Supply"), "")
                .unwrap()
                .account,
            "Expenses:General"
        );
    }

    #[test]
    fn test_categorize_same_text_by_signed_amount_direction() {
        let mut engine = RulesEngine::new();
        let rule = |account: &str| Rule {
            name: None,
            pattern: RulePattern::Exact("juniper supply".into()),
            account: account.into(),
            priority: 0,
        };
        engine.add_rule_for_field_and_direction(
            rule("Expenses:Supplies"),
            RuleField::Payee,
            Some(RuleDirection::Outflow),
        );
        engine.add_rule_for_field_and_direction(
            rule("Income:Refunds"),
            RuleField::Payee,
            Some(RuleDirection::Inflow),
        );

        assert_eq!(
            engine
                .categorize_with_signed_amount(
                    Some("Juniper Supply"),
                    "Juniper Supply",
                    Decimal::new(-12, 0)
                )
                .unwrap()
                .account,
            "Expenses:Supplies"
        );
        assert_eq!(
            engine
                .categorize_with_signed_amount(
                    Some("Juniper Supply"),
                    "Juniper Supply",
                    Decimal::new(12, 0)
                )
                .unwrap()
                .account,
            "Income:Refunds"
        );
    }

    #[test]
    fn test_categorize_outflow_only_rule_does_not_match_inflow() {
        let mut engine = RulesEngine::new();
        engine.add_rule_for_field_and_direction(
            Rule {
                name: None,
                pattern: RulePattern::Exact("morrow transit".into()),
                account: "Expenses:Transit".into(),
                priority: 0,
            },
            RuleField::Payee,
            Some(RuleDirection::Outflow),
        );

        assert!(
            engine
                .categorize_with_signed_amount(Some("Morrow Transit"), "", Decimal::new(24, 0))
                .is_none()
        );
    }

    #[test]
    fn test_categorize_zero_signed_amount_as_inflow() {
        let mut engine = RulesEngine::new();
        engine.add_rule_for_field_and_direction(
            Rule {
                name: None,
                pattern: RulePattern::Exact("cedar kite".into()),
                account: "Income:Reimbursements".into(),
                priority: 0,
            },
            RuleField::Payee,
            Some(RuleDirection::Inflow),
        );

        assert_eq!(
            engine
                .categorize_with_signed_amount(Some("Cedar Kite"), "", Decimal::ZERO)
                .unwrap()
                .account,
            "Income:Reimbursements"
        );
    }

    #[test]
    fn test_categorize_rules_without_direction_match_both_directions() {
        let mut engine = RulesEngine::new();
        engine.add_rule_for_field(
            Rule {
                name: None,
                pattern: RulePattern::Exact("silver fern".into()),
                account: "Expenses:Meals".into(),
                priority: 0,
            },
            RuleField::Payee,
        );

        for amount in [Decimal::new(-1, 0), Decimal::ZERO, Decimal::ONE] {
            assert_eq!(
                engine
                    .categorize_with_signed_amount(Some("Silver Fern"), "", amount)
                    .unwrap()
                    .account,
                "Expenses:Meals"
            );
        }
        assert_eq!(
            engine.categorize(Some("Silver Fern"), "").unwrap().account,
            "Expenses:Meals"
        );
    }

    #[test]
    fn test_categorize_priority_and_insertion_order_with_direction() {
        let mut engine = RulesEngine::new();
        let rule = |account: &str, priority| Rule {
            name: None,
            pattern: RulePattern::Exact("morrow transit".into()),
            account: account.into(),
            priority,
        };
        engine.add_rule_for_field_and_direction(
            rule("Expenses:First", 0),
            RuleField::Payee,
            Some(RuleDirection::Outflow),
        );
        engine.add_rule_for_field_and_direction(
            rule("Expenses:Second", 0),
            RuleField::Payee,
            Some(RuleDirection::Outflow),
        );
        engine.add_rule_for_field_and_direction(
            rule("Income:HigherPriority", 1),
            RuleField::Payee,
            Some(RuleDirection::Inflow),
        );

        assert_eq!(
            engine
                .categorize_with_signed_amount(Some("Morrow Transit"), "", Decimal::new(-1, 0))
                .unwrap()
                .account,
            "Expenses:First"
        );
        assert_eq!(
            engine
                .categorize_with_signed_amount(Some("Morrow Transit"), "", Decimal::ONE)
                .unwrap()
                .account,
            "Income:HigherPriority"
        );
    }

    #[test]
    fn test_categorize_field_and_direction_conditions_combine() {
        let mut engine = RulesEngine::new();
        engine.add_rule_for_field_and_direction(
            Rule {
                name: None,
                pattern: RulePattern::Exact("moonbeam kites".into()),
                account: "Expenses:Hobbies".into(),
                priority: 0,
            },
            RuleField::Payee,
            Some(RuleDirection::Outflow),
        );
        engine.add_rule_for_field_and_direction(
            Rule {
                name: None,
                pattern: RulePattern::Exact("moonbeam kites".into()),
                account: "Income:Reimbursements".into(),
                priority: 0,
            },
            RuleField::Narration,
            Some(RuleDirection::Inflow),
        );

        assert_eq!(
            engine
                .categorize_with_signed_amount(
                    Some("Moonbeam Kites"),
                    "Workshop supplies",
                    Decimal::new(-1, 0),
                )
                .unwrap()
                .account,
            "Expenses:Hobbies"
        );
        assert_eq!(
            engine
                .categorize_with_signed_amount(
                    Some("Workshop supplies"),
                    "Moonbeam Kites",
                    Decimal::ONE,
                )
                .unwrap()
                .account,
            "Income:Reimbursements"
        );
        assert!(
            engine
                .categorize_with_signed_amount(
                    Some("Workshop supplies"),
                    "Moonbeam Kites",
                    Decimal::new(-1, 0),
                )
                .is_none()
        );
    }

    #[test]
    fn test_categorize_any_field_direction_matches_either_text_only_for_direction() {
        let mut engine = RulesEngine::new();
        engine.add_rule_for_field_and_direction(
            Rule {
                name: None,
                pattern: RulePattern::Exact("silver fern".into()),
                account: "Expenses:Meals".into(),
                priority: 0,
            },
            RuleField::Any,
            Some(RuleDirection::Outflow),
        );

        for (payee, narration) in [
            (Some("Silver Fern"), "Other text"),
            (Some("Other text"), "Silver Fern"),
        ] {
            assert_eq!(
                engine
                    .categorize_with_signed_amount(payee, narration, Decimal::new(-1, 0))
                    .unwrap()
                    .account,
                "Expenses:Meals"
            );
            assert!(
                engine
                    .categorize_with_signed_amount(payee, narration, Decimal::ONE)
                    .is_none()
            );
        }
    }

    #[test]
    fn test_categorize_scoped_rules_only_consider_their_field() {
        let mut engine = RulesEngine::new();
        engine.add_rule_for_field(
            Rule {
                name: None,
                pattern: RulePattern::Exact("moonbeam kites".into()),
                account: "Expenses:Hobbies".into(),
                priority: 0,
            },
            RuleField::Payee,
        );
        engine.add_rule_for_field(
            Rule {
                name: None,
                pattern: RulePattern::Substring("workshop".into()),
                account: "Expenses:Classes".into(),
                priority: 0,
            },
            RuleField::Narration,
        );

        assert!(engine.categorize(None, "Moonbeam Kites").is_none());
        assert!(
            engine
                .categorize(Some("Workshop"), "Moonbeam Kites")
                .is_none()
        );
        assert!(
            engine
                .categorize(Some("Moonbeam Kites Supplies"), "")
                .is_none()
        );
        assert_eq!(
            engine
                .categorize(Some("Moonbeam Kites"), "")
                .unwrap()
                .account,
            "Expenses:Hobbies"
        );
        assert_eq!(
            engine.categorize(None, "Kite Workshop").unwrap().account,
            "Expenses:Classes"
        );
    }

    #[test]
    fn test_categorize_priority_then_insertion_order_across_fields() {
        let mut engine = RulesEngine::new();
        engine.load_from_mappings(&[("workshop".into(), "Expenses:Classes".into())]);
        let payee_rule = |priority| Rule {
            name: None,
            pattern: RulePattern::Exact("kites".into()),
            account: "Expenses:Hobbies".into(),
            priority,
        };
        engine.add_rule_for_field(payee_rule(0), RuleField::Payee);
        let winner = |engine: &RulesEngine| {
            engine
                .categorize(Some("Kites"), "Workshop")
                .unwrap()
                .account
        };
        assert_eq!(winner(&engine), "Expenses:Classes");
        engine.add_rule_for_field(payee_rule(1), RuleField::Payee);
        assert_eq!(winner(&engine), "Expenses:Hobbies");
    }

    #[test]
    fn first_inserted_rule_wins_ties() {
        let mut engine = RulesEngine::new();
        engine.load_from_mappings(&[("whole foods".to_string(), "Expenses:Groceries".to_string())]);
        engine.load_from_mappings(&[("whole foods".to_string(), "Expenses:Organic".to_string())]);

        // First rule wins (same priority, same pattern — first added wins)
        let result = engine.categorize(Some("Whole Foods Market"), "weekly shopping");
        assert_eq!(result.unwrap().account, "Expenses:Groceries");
    }

    #[test]
    fn empty_engine() {
        let engine = RulesEngine::new();
        assert!(engine.is_empty());
        assert_eq!(engine.len(), 0);
        assert!(engine.categorize(Some("anything"), "anything").is_none());
    }
}
