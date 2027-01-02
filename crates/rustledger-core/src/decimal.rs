//! Decimal arithmetic with Python `decimal` scale semantics.
//!
//! `rust_decimal` and Python's `decimal` agree on the VALUE of a sum but not
//! always on its SCALE, and BQL renders a naked decimal at its intrinsic scale
//! (bean-query's `DecimalRenderer` pads for alignment only — it never
//! quantizes). So a scale difference is a visible output difference.
//!
//! Python's rule for `+`/`-` is that an exact result carries
//! `max(scale(a), scale(b))`:
//!
//! ```text
//!   Decimal("0.00") + Decimal("1")  ==  Decimal("1.00")
//! ```
//!
//! `rust_decimal` matches that for ordinary operands (`2.00 + 1 == 3.00`) but
//! not when one side is ZERO: its addition returns the other operand
//! unchanged, so the zero's scale is discarded and `0.00 + 1 == 1`.
//!
//! That makes an accumulation order-dependent, which is how it surfaced. A
//! `SUM` over `-1, 1, -111.11, 111.11, -2, 2` passes through `0.00` at the
//! fourth term; the `-2` that follows then resets the running total to scale
//! 0 and the query prints `0` where bean-query prints `0.00`. Move the
//! fractional pair last and the same multiset prints `0.00` — same value,
//! same inputs, different rendering.

use rust_decimal::Decimal;

/// Add two decimals with Python `decimal`'s scale rule.
///
/// The value is `a + b` either way; this only restores the scale
/// `rust_decimal` drops when an operand is zero (see the module docs). The
/// result is padded UP to `max(scale(a), scale(b))` and never truncated, so
/// it cannot lose significant digits.
///
/// Rescaling is best-effort: `Decimal::rescale` is a no-op when the target
/// scale would overflow the 96-bit mantissa (a value near `Decimal::MAX` at
/// high scale). Such a value cannot be represented at that scale at all, so
/// there is nothing to restore and the unrescaled sum is the best available
/// answer — the same one we returned before this function existed.
#[must_use]
pub fn add_python_scale(a: Decimal, b: Decimal) -> Decimal {
    let mut sum = a + b;
    let target = a.scale().max(b.scale());
    if sum.scale() < target {
        sum.rescale(target);
    }
    sum
}

/// Subtract with Python `decimal`'s scale rule — see [`add_python_scale`].
#[must_use]
pub fn sub_python_scale(a: Decimal, b: Decimal) -> Decimal {
    let mut diff = a - b;
    let target = a.scale().max(b.scale());
    if diff.scale() < target {
        diff.rescale(target);
    }
    diff
}

/// Overflow-checked [`add_python_scale`].
///
/// `None` on value-range overflow, matching `Decimal::checked_add` — BQL maps
/// that to NULL rather than panicking, so the checked form is what the
/// expression evaluator needs.
#[must_use]
pub fn checked_add_python_scale(a: Decimal, b: Decimal) -> Option<Decimal> {
    let mut sum = a.checked_add(b)?;
    let target = a.scale().max(b.scale());
    if sum.scale() < target {
        sum.rescale(target);
    }
    Some(sum)
}

/// Sum `values` exactly and round ONCE, with [`add_python_scale`]'s scale rule:
/// the result's scale is at least the largest operand scale.
///
/// A left fold of [`checked_add_python_scale`] is order-DEPENDENT at the edge
/// of the range: a partial sum can overflow even though the total fits
/// (`[MAX - k, MAX, -MAX]` fails at its first step, while `[MAX, -MAX,
/// MAX - k]` succeeds). This answers what the total IS, whatever the order.
/// `None` only when the exact total itself cannot be held in a `Decimal`.
///
/// Slower than the fold, since every operand goes through `BigDecimal`, so it
/// is for the fold's failure path, not a replacement for it (#2404).
#[must_use]
pub fn checked_exact_sum_python_scale<I>(values: I) -> Option<Decimal>
where
    I: IntoIterator<Item = Decimal>,
{
    let mut target = 0;
    let mut exact = bigdecimal::BigDecimal::from(0);
    for value in values {
        target = target.max(value.scale());
        exact += to_bigdecimal(value);
    }
    decimal_from_big_python_scale(&exact, target)
}

/// `exact` as a `Decimal` at Python's scale `scale`: rounded ONCE to what a
/// `Decimal` holds, then padded up to `scale` with trailing zeros.
///
/// The padding goes as far as the 96-bit mantissa allows. A value too large
/// to carry `scale` places keeps its value and loses only trailing zeros
/// (`Decimal::rescale` stops at the widest scale that fits); Python, adding
/// in its 28-digit context, rounds such a sum as well. `None` only when the
/// magnitude cannot fit at all.
///
/// `scale` is capped at `Decimal::MAX_SCALE`. `Decimal::rescale` pads a
/// NONZERO value past 28 places while its mantissa has room (`0.5` asked for
/// 36 places comes back at 29), and such a `Decimal` panics when displayed.
/// A product's Python scale is the sum of its factors' and can exceed 28.
///
/// The tail of [`checked_exact_sum_python_scale`], for a caller that keeps
/// its own `BigDecimal` accumulator (`rustledger-query`'s `OPEN ON` and `CLOSE`
/// balances).
#[must_use]
pub fn decimal_from_big_python_scale(
    exact: &bigdecimal::BigDecimal,
    scale: u32,
) -> Option<Decimal> {
    // `to_plain_string`, not `Display`, as in the AVERAGE escalation (#2353):
    // `Display` switches to exponent form. Parsing rounds to what a `Decimal`
    // can hold and fails only when the magnitude cannot fit at all.
    let mut sum = <Decimal as core::str::FromStr>::from_str(&exact.to_plain_string()).ok()?;
    let scale = scale.min(Decimal::MAX_SCALE);
    if sum.scale() < scale {
        sum.rescale(scale);
    }
    Some(sum)
}

/// `a - b`, or `None` when no `Decimal` holds the difference EXACTLY.
///
/// `checked_sub` fails only past `Decimal::MAX`. Where the exact difference
/// needs more than the 96-bit mantissa at the operands' scale it ROUNDS and
/// still answers `Some`: `MAX - 0.48` comes back as `MAX`. A quantity that
/// keeps shrinking through such a subtraction (a reduction's units still to
/// find, #2554) then never shrinks, and more is taken than was asked for.
///
/// An exact difference keeps the wider operand scale, so a narrower one is
/// the cheap signal -- the fast path costs one comparison. It is only a
/// signal: an exact result whose dropped digits were zeros, and
/// `rust_decimal`'s shortcut for a zero operand, narrow the scale as well, so
/// a narrower result is confirmed in `BigDecimal` before it is refused.
#[must_use]
pub fn checked_sub_exact(a: Decimal, b: Decimal) -> Option<Decimal> {
    let diff = a.checked_sub(b)?;
    if diff.scale() >= a.scale().max(b.scale()) {
        return Some(diff);
    }
    (to_bigdecimal(a) - to_bigdecimal(b) == to_bigdecimal(diff)).then_some(diff)
}

/// `a + b`, or `None` when no `Decimal` holds the sum EXACTLY -- see
/// [`checked_sub_exact`]. `checked_add(MAX, 0.48)` is `Some(MAX)`.
#[must_use]
pub fn checked_add_exact(a: Decimal, b: Decimal) -> Option<Decimal> {
    let sum = a.checked_add(b)?;
    if sum.scale() >= a.scale().max(b.scale()) {
        return Some(sum);
    }
    (to_bigdecimal(a) + to_bigdecimal(b) == to_bigdecimal(sum)).then_some(sum)
}

/// `a × b`, or `None` when no `Decimal` holds the product EXACTLY -- see
/// [`checked_sub_exact`].
///
/// `checked_mul` fails only past `Decimal::MAX`. A product needing more than
/// 28 fractional digits, or more than the mantissa at its scale, is ROUNDED to
/// nearest and still answers `Some`: `0.005 × 1.23456789012345678901234567`
/// comes back a unit in the 28th place too large (#2582), and `1e-15 × 1e-15`
/// comes back `0`. An exact product carries `scale(a) + scale(b)`, so a
/// narrower one is the cheap signal, confirmed in `BigDecimal` because a
/// product whose dropped digits were zeros narrows too.
#[must_use]
pub fn checked_mul_exact(a: Decimal, b: Decimal) -> Option<Decimal> {
    let product = a.checked_mul(b)?;
    if product.scale() >= a.scale() + b.scale() {
        return Some(product);
    }
    (to_bigdecimal(a) * to_bigdecimal(b) == to_bigdecimal(product)).then_some(product)
}

/// [`checked_add_python_scale`] that also refuses a sum it would have to ROUND.
///
/// For what a lot holds once a reduction is taken from it, where a rounded
/// sum keeps units the lot sold (`MAX` less `0.48` is still `MAX`, #2554).
///
/// Stricter than Python, deliberately: beancount subtracts in a 28-digit
/// context and rounds the same lot without a word. A lot is a count, and a
/// count that changes by a rounding step is a wrong number.
#[must_use]
pub fn checked_add_exact_python_scale(a: Decimal, b: Decimal) -> Option<Decimal> {
    let mut sum = checked_add_exact(a, b)?;
    let target = a.scale().max(b.scale());
    if sum.scale() < target {
        sum.rescale(target);
    }
    Some(sum)
}

/// The `Decimal` equal to `exact`, or `None` when there is none: the value is
/// out of range, or needs more digits than the mantissa holds.
///
/// Parsing alone is not enough -- `Decimal`'s parser ROUNDS excess digits --
/// so the parsed value is compared back against `exact`.
#[must_use]
pub fn decimal_from_big_exact(exact: &bigdecimal::BigDecimal) -> Option<Decimal> {
    // `to_plain_string`, as in `checked_exact_sum_python_scale`: `Display`
    // switches to exponent form, which the parser rejects.
    let parsed = <Decimal as core::str::FromStr>::from_str(&exact.to_plain_string()).ok()?;
    (to_bigdecimal(parsed) == *exact).then_some(parsed)
}

/// Overflow-checked [`sub_python_scale`] — see [`checked_add_python_scale`].
#[must_use]
pub fn checked_sub_python_scale(a: Decimal, b: Decimal) -> Option<Decimal> {
    let mut diff = a.checked_sub(b)?;
    let target = a.scale().max(b.scale());
    if diff.scale() < target {
        diff.rescale(target);
    }
    Some(diff)
}

/// Multiply with Python `decimal`'s scale rule, overflow-checked.
///
/// Python's product carries `scale(a) + scale(b)`: `0.000 * 1.10` is
/// `0.00000`. `rust_decimal` agrees for a nonzero product but shortcuts a zero
/// operand to a bare `0`, the multiplication twin of [`add_python_scale`]'s
/// zero case. So a ZERO product is padded to the summed scale (capped at
/// `Decimal::MAX_SCALE`; Python's `0E-30` has no `Decimal`), and comes back
/// unsigned, the crate's rule for zero (see [`negate_python`]; Python writes
/// `0 * -1` as `-0`). A nonzero product is `checked_mul`'s, unchanged: where
/// it is narrower than the summed scale it was ROUNDED, and padding a rounded
/// value would claim digits it does not have.
///
/// `None` on value-range overflow, as `Decimal::checked_mul`.
#[must_use]
pub fn checked_mul_python_scale(a: Decimal, b: Decimal) -> Option<Decimal> {
    let product = a.checked_mul(b)?;
    if !product.is_zero() {
        return Some(product);
    }
    let mut zero = product.abs();
    zero.rescale((a.scale() + b.scale()).min(Decimal::MAX_SCALE));
    Some(zero)
}

/// Divide with Python `decimal`'s scale rule.
///
/// Python defines an *ideal exponent* for division: `exp(a) - exp(b)`, i.e.
/// an ideal SCALE of `scale(a) - scale(b)`. An exact quotient is reduced
/// toward that scale but never below the scale exactness requires:
///
/// ```text
///   0.00 / 4     ->  0.00     ideal 2, exact needs 0  -> 2
///   7    / 2     ->  3.5      ideal 0, exact needs 1  -> 1
///   1.00 / 2     ->  0.50     ideal 2, exact needs 1  -> 2
///   1.000 / 8    ->  0.125    ideal 3, exact needs 3  -> 3
/// ```
///
/// `rust_decimal` misses this in BOTH directions, so a pad-only fix would be
/// half a fix:
///
/// * **Under**, on a zero dividend — the same zero shortcut behind
///   [`add_python_scale`]. `0.00 / 4` gives `0`, dropping the scale.
/// * **Over**, on an exact quotient — `7 / 2` gives `3.50`, one trailing
///   zero more than the ideal exponent allows.
///
/// So the quotient is stripped to its minimal form and then padded up to the
/// ideal scale; the two steps together land on Python's answer from either
/// side. An inexact quotient (`1 / 3`) has no trailing zeros to strip and a
/// scale far past the ideal, so both steps are no-ops and it is returned as
/// `rust_decimal` computed it.
///
/// Python's SCALE, not Python's precision: an inexact quotient keeps
/// `rust_decimal`'s up-to-29 digits (`10 / 3` has 28 places), where Python
/// rounds to 28 significant digits. [`py_div`] is Python's division
/// exactly; booking uses it for every per-unit number it derives from a
/// total (#2652). This one stays where more digits are wanted on purpose (an
/// interpolated `@` price, which must weigh back to its total, and
/// `rustledger_booking::prorate`) and in BQL's `/` and `avg`, whose
/// inexact quotients therefore still differ from bean-query's in the last
/// digit.
///
/// Returns `None` on divide-by-zero or overflow, matching
/// `Decimal::checked_div` — BQL maps that to NULL rather than panicking.
#[must_use]
pub fn checked_div_python_scale(a: Decimal, b: Decimal) -> Option<Decimal> {
    let quotient = a.checked_div(b)?;
    // `scale()` is u32; the ideal can be negative (a coarser dividend than
    // divisor), which simply means "no padding required".
    let ideal_scale = i64::from(a.scale()) - i64::from(b.scale());
    Some(with_ideal_scale(quotient, ideal_scale))
}

/// Convert to `BigDecimal` for arithmetic `Decimal` cannot do exactly.
///
/// Built from the parts, not a `to_string` / `from_str` round trip: a `Decimal`
/// IS `mantissa * 10^-scale` and `BigDecimal::new` takes exactly that, so this
/// is the same value AND the same scale, measured identical on 500,010 decimals
/// including `MAX`, `MIN`, `-0.00` and trailing-zero-padded 18-place values.
///
/// The ONE conversion: `rustledger_booking`'s precise residual (#1240) and this
/// crate's weighted-average escalation (#2353) both go through it.
#[must_use]
pub fn to_bigdecimal(d: Decimal) -> bigdecimal::BigDecimal {
    bigdecimal::BigDecimal::new(
        bigdecimal::num_bigint::BigInt::from(d.mantissa()),
        i64::from(d.scale()),
    )
}

/// `Decimal::from_str(&(num / den).to_plain_string()).ok()`, the same value
/// and the same scale, without the 100-digit division.
///
/// That expression is how an exact quotient is rounded into a `Decimal` (the
/// AVERAGE escalation of `weighted_average_cost`, #2353), and nearly all of
/// its cost is `BigDecimal`'s `/`, which long-divides one digit at a time out
/// to 100 significant digits, allocating as it goes, when the parse then keeps
/// at most 29 of them. On an AVERAGE account every sale after the first
/// escalates, because the pool's remainder lot carries a 28-place average
/// cost whose products with the units no longer fit a `Decimal` exactly, so
/// that division was a third of `rledger check` on an AVERAGE ledger.
///
/// What the parse reads of the quotient's digits: the integer part, then
/// fraction digits until it holds 28 places or its 96-bit mantissa would
/// overflow, then ONE more digit to round half-up on. So the plain string can
/// stop after the 29th fraction digit without changing the result, and those
/// digits are the EXACT quotient's, truncated, in every case this answers:
///
/// * `/` stops early only when the quotient is exact, keeping trailing zeros
///   down to the scale it started from (`10.00 / 4` is `2.50`). That scale is
///   reproduced below.
/// * Otherwise it rounds at its 100th significant digit, which changes a
///   digit the parse reads only by carrying through every digit in between.
///   That needs a run of 9s at least 40 long (the integer part is at most 29
///   digits, past which the parse fails on any string), and a quotient by an
///   integer below `10^m` cannot hold a run of `m` 9s short of its end. The
///   divisor's digits are kept under 2^126 < 10^38 for that reason.
///
/// Every other case goes through the expression itself: a divisor that big, a
/// zero numerator or a divisor equal to one (which `/` returns early from),
/// and equal digit strings (which `/` answers as 1). `quotient_to_decimal_matches_bigdecimal`
/// compares the two on a few hundred thousand quotients.
///
/// An AVERAGE fast path (`FastPath::Average` in [`crate::fast_paths`]):
/// switched off, every quotient takes the expression; under verify mode both,
/// held to the same `Decimal`, scale included.
pub(crate) fn quotient_to_decimal(
    num: &bigdecimal::BigDecimal,
    den: &bigdecimal::BigDecimal,
) -> Option<Decimal> {
    use crate::fast_paths::{self, FastPath};
    if fast_paths::plain(FastPath::Average) {
        return quotient_to_decimal_fast(num, den);
    }
    let general = quotient_to_decimal_general(num, den);
    if fast_paths::on(FastPath::Average) {
        let fast = quotient_to_decimal_fast(num, den);
        crate::verify_assert_eq!(
            FastPath::Average,
            format!("{fast:?}"),
            format!("{general:?}"),
            "quotient_to_decimal({num} / {den}) differs from the exact division"
        );
    }
    general
}

/// What [`quotient_to_decimal`] replaces: `BigDecimal`'s division, through
/// its plain string.
fn quotient_to_decimal_general(
    num: &bigdecimal::BigDecimal,
    den: &bigdecimal::BigDecimal,
) -> Option<Decimal> {
    use core::str::FromStr;
    Decimal::from_str(&(num.clone() / den.clone()).to_plain_string()).ok()
}

/// [`quotient_to_decimal`]'s fast path.
fn quotient_to_decimal_fast(
    num: &bigdecimal::BigDecimal,
    den: &bigdecimal::BigDecimal,
) -> Option<Decimal> {
    use bigdecimal::num_bigint::BigUint;
    use bigdecimal::num_traits::{ToPrimitive, Zero};
    use core::str::FromStr;

    // The fraction digits the parse can read: 28 kept and one to round on.
    const FRACTION_DIGITS: i64 = 29;

    let general = || quotient_to_decimal_general(num, den);
    let (num_int, n_scale) = num.as_bigint_and_scale();
    let (den_int, d_scale) = den.as_bigint_and_scale();
    if num_int.is_zero()
        || den_int.is_zero()
        || den.is_one_quickcheck() != Some(false)
        || num_int == den_int
    {
        return general();
    }
    let (dividend, divisor) = (num_int.magnitude(), den_int.magnitude());
    if divisor.bits() > 126 {
        return general();
    }
    let negative = num_int.sign() != den_int.sign();
    let pow10 = |exp: u64| BigUint::from(10u32).pow(u32::try_from(exp).unwrap_or(u32::MAX));

    // `/`'s first step: shift the numerator until it is at least the divisor,
    // one digit and one place of scale at a time.
    let s0 = n_scale - d_scale;
    let mut shifts = 0u64;
    let mut shifted = dividend.clone();
    while shifted < *divisor {
        shifted *= 10u32;
        shifts += 1;
    }
    let s1 = s0 + i64::try_from(shifts).ok()?;

    // (digits, scale) of what `/` returns, cut after the 29th fraction digit.
    let (digits, scale) = if (&shifted % divisor).is_zero() {
        // Exact at once: the quotient at the scale it started from.
        (shifted / divisor, s1)
    } else {
        // The exact quotient truncated to 29 places, and whether it ends there.
        let places = FRACTION_DIGITS - s0;
        let (mut truncated, rest) = if places >= 0 {
            let widened = dividend * pow10(places.unsigned_abs());
            (&widened / divisor, &widened % divisor)
        } else {
            let widened = divisor * pow10(places.unsigned_abs());
            (dividend / &widened, dividend % &widened)
        };
        let mut scale = FRACTION_DIGITS;
        if s1 < FRACTION_DIGITS && rest.is_zero() {
            // Exact within 29 places: `/` stops at the first scale past `s1`
            // that holds it, so the zeros the truncation added go.
            while scale > s1 + 1 && (&truncated % 10u32).is_zero() {
                truncated /= 10u32;
                scale -= 1;
            }
        }
        (truncated, scale)
    };

    // The plain string, as `to_plain_string` writes it.
    let body = match digits.to_u128() {
        Some(small) => small.to_string(),
        None => digits.to_str_radix(10),
    };
    let mut plain = String::with_capacity(body.len() + 4);
    if negative {
        plain.push('-');
    }
    match usize::try_from(scale) {
        Ok(0) => plain.push_str(&body),
        Ok(places) if places < body.len() => {
            let (int, frac) = body.split_at(body.len() - places);
            plain.push_str(int);
            plain.push('.');
            plain.push_str(frac);
        }
        Ok(places) => {
            plain.push_str("0.");
            plain.extend(core::iter::repeat_n('0', places - body.len()));
            plain.push_str(&body);
        }
        // A negative scale: the integer, padded with zeros.
        Err(_) => {
            plain.push_str(&body);
            plain.extend(core::iter::repeat_n('0', usize::try_from(-scale).ok()?));
        }
    }
    Decimal::from_str(&plain).ok()
}

/// Give a quotient Python's ideal-exponent scale: strip the trailing zeros the
/// division invented, then pad back up to `ideal_scale`.
///
/// The second half of [`checked_div_python_scale`], split out for a caller that
/// computed its quotient some other way: the exact `BigDecimal` path of
/// `rustledger_booking::prorate`, whose product does not fit in a `Decimal` and
/// so cannot be handed to the division above. One implementation, so the two
/// cannot drift on what "ideal" means.
///
/// ONLY for an exact quotient. Normalizing an inexact one can strip a trailing
/// zero that is a significant rounded digit, which Python keeps; the division
/// above never meets that case because `rust_decimal` does not emit a trailing
/// zero on an inexact quotient, so a caller with its own quotient must check
/// exactness first.
///
/// `ideal_scale` is `dividend.scale() - divisor.scale()` for a plain division,
/// or `a.scale() + b.scale() - c.scale()` for `a * b / c`, and may be negative
/// (a coarser dividend than divisor), which means no padding. Never changes the
/// value.
#[must_use]
pub fn with_ideal_scale(quotient: Decimal, ideal_scale: i64) -> Decimal {
    // Minimal form first: this is what removes the EXTRA trailing zero in
    // `7 / 2 -> 3.50`. `normalize` never loses value.
    let mut result = quotient.normalize();
    // Capped at `Decimal::MAX_SCALE`. `rescale` clamps only a ZERO to it; a
    // nonzero value scales up until its 96-bit mantissa is full, straight past
    // 28. `0.5` rescaled to 36 comes back with scale 29 — a `Decimal` that
    // `rust_decimal`'s own `from_parts` panics on, and that a `serialize` /
    // `deserialize` round trip silently turns into scale 28. `checked_div_
    // python_scale` cannot ask for more than 28 (its ideal is a difference of
    // two scales), but `prorate`'s `a * b / c` can ask for up to 56.
    let target = ideal_scale
        .max(i64::from(result.scale()))
        .min(i64::from(Decimal::MAX_SCALE));

    // `rescale` takes u32 and is a no-op past the mantissa's capacity; the
    // clamp keeps a pathological ideal from wrapping on the cast.
    if let Ok(target) = u32::try_from(target)
        && result.scale() < target
    {
        result.rescale(target);
    }
    result
}

/// Negate with Python `decimal`'s sign rule for zero.
///
/// Python defines unary minus as `0 - x`, so negating ANY zero yields a
/// POSITIVE zero:
///
/// ```text
///   -Decimal("0.00")   ==  0.00
///   -Decimal("-0.00")  ==  0.00
/// ```
///
/// `rust_decimal`'s `Neg` flips the sign bit unconditionally, so `-dec!(0.00)`
/// is a signed zero that renders `-0.00`. beancount normalizes it away — a
/// ledger posting written `-0.00 CNY` loads as `Decimal('0.00')` there, and
/// bean-query prints `0.00` — while rledger's parser applies the sign with a
/// bare `-n` and kept the `-0.00` all the way to the output.
///
/// A zero has no sign in bookkeeping; this is the canonical negation for any
/// site that flips a parsed or computed amount.
#[must_use]
pub fn negate_python(number: Decimal) -> Decimal {
    if number.is_zero() {
        // `abs` clears the sign bit and keeps the scale — `normalize` would
        // strip the scale too, and `+ ZERO` collapses it to `0`.
        number.abs()
    } else {
        -number
    }
}

/// Round to `dp` decimal places with Python `decimal`'s sign rule for zero.
///
/// Python's `quantize` keeps the sign when a small negative rounds away:
///
/// ```text
///   Decimal("-0.00495").quantize(Decimal("0.01"))  ==  -0.00
///   Decimal("-0.0000001").quantize(Decimal("0.01")) == -0.00
/// ```
///
/// `rust_decimal`'s `round_dp` returns an UNSIGNED zero there, which loses
/// the only information the cell still carries — that the underlying balance
/// is negative rather than exactly zero. bean-query renders `-0.00 USD` for a
/// `-0.00495 USD` position; rledger rendered `0.00 USD` and read as flat.
///
/// The result is padded to exactly `dp` (see the caller's note on `round_dp`
/// only ever reducing the scale).
#[must_use]
pub fn round_dp_python(number: Decimal, dp: u32) -> Decimal {
    let mut rounded = number.round_dp(dp);
    rounded.rescale(dp);
    if rounded.is_zero() && number.is_sign_negative() {
        // Re-apply the sign the rounding dropped. Negating a positive zero is
        // exactly how a signed zero is constructed in `rust_decimal`.
        return -rounded;
    }
    rounded
}

/// The precision of the `decimal` context beancount computes in.
///
/// beancount never installs a context of its own for booking — the only
/// `localcontext` calls in beancount 3.2.3 are in `display_context` and the
/// example generator — so every division booking does runs under Python's
/// default: `prec=28`, `rounding=ROUND_HALF_EVEN`, `Emin=-999999`,
/// `Emax=999999`. beanquery does not change it either.
const PY_PREC: usize = 28;

/// A finite Python `decimal` number: `(-1)^neg × coeff × 10^exp`.
///
/// Python's representation, not `rust_decimal`'s: the exponent is unbounded in
/// both directions (`Emin`/`Emax` are ±999999, which nothing here reaches), so
/// an intermediate like `1e-11 × 1e-18 = 1E-29` is held exactly where a
/// `Decimal` would round it to zero (#2351).
#[derive(Debug, Clone)]
struct PyNum {
    neg: bool,
    coeff: bigdecimal::num_bigint::BigUint,
    exp: i64,
}

impl PyNum {
    fn from_decimal(d: Decimal) -> Self {
        Self {
            neg: d.is_sign_negative(),
            coeff: bigdecimal::num_bigint::BigUint::from(d.mantissa().unsigned_abs()),
            exp: -i64::from(d.scale()),
        }
    }

    fn is_zero(&self) -> bool {
        self.coeff == bigdecimal::num_bigint::BigUint::ZERO
    }
}

fn pow10(n: u64) -> bigdecimal::num_bigint::BigUint {
    use bigdecimal::num_traits::Pow;
    match u32::try_from(n).ok().and_then(|n| 10u128.checked_pow(n)) {
        Some(small) => bigdecimal::num_bigint::BigUint::from(small),
        None => bigdecimal::num_bigint::BigUint::from(10u32).pow(n),
    }
}

fn digit_count(n: &bigdecimal::num_bigint::BigUint) -> usize {
    use bigdecimal::num_traits::ToPrimitive;
    match n.to_u128() {
        Some(0) => 1,
        Some(small) => small.ilog10() as usize + 1,
        None => n.to_str_radix(10).len(),
    }
}

/// Python's `Decimal._fix` for this context: round `coeff` to [`PY_PREC`]
/// significant digits, half to even, moving the exponent up by the digits
/// dropped. A carry that grows the coefficient to `PY_PREC + 1` digits
/// (`9.99…95` → `10.00…0`) drops one more, exactly as `_fix` does.
fn py_fix(mut n: PyNum) -> PyNum {
    let digits = digit_count(&n.coeff);
    if n.is_zero() || digits <= PY_PREC {
        return n;
    }
    let drop = (digits - PY_PREC) as u64;
    let unit = pow10(drop);
    let mut kept = &n.coeff / &unit;
    let rest = &n.coeff % &unit;
    let half = &unit / 2u32;
    let kept_is_odd = (&kept % 2u32) == bigdecimal::num_bigint::BigUint::from(1u32);
    if rest > half || (rest == half && kept_is_odd) {
        kept += 1u32;
    }
    n.exp += i64::try_from(drop).unwrap_or(i64::MAX);
    if digit_count(&kept) > PY_PREC {
        kept /= 10u32;
        n.exp += 1;
    }
    n.coeff = kept;
    n
}

/// `a × b` as Python computes it: exact, then rounded to the context.
fn py_mul_num(a: &PyNum, b: &PyNum) -> PyNum {
    py_fix(PyNum {
        neg: a.neg != b.neg,
        coeff: &a.coeff * &b.coeff,
        exp: a.exp + b.exp,
    })
}

/// `a + b` as Python computes it: exact at the smaller exponent, then rounded
/// to the context. (Python's zero-operand shortcut pads the other operand to
/// at most `prec + 1` extra digits before rounding; the rounded result is the
/// same, so it needs no case of its own.)
fn py_add(a: &PyNum, b: &PyNum) -> PyNum {
    use bigdecimal::num_bigint::{BigInt, Sign};
    let exp = a.exp.min(b.exp);
    let scaled = |n: &PyNum| {
        let magnitude = &n.coeff * pow10(u64::try_from(n.exp - exp).unwrap_or(0));
        BigInt::from_biguint(if n.neg { Sign::Minus } else { Sign::Plus }, magnitude)
    };
    let sum = scaled(a) + scaled(b);
    py_fix(PyNum {
        neg: sum.sign() == Sign::Minus,
        coeff: sum.magnitude().clone(),
        exp,
    })
}

/// A number in beancount's `decimal` context: Python's arithmetic, for a
/// caller that must know what beancount computed rather than what a `Decimal`
/// holds (#3623).
///
/// Every product and sum is rounded half-even to 28 SIGNIFICANT digits, as
/// Python rounds it ([`py_mul`]'s rule), and the exponent is unbounded, so a
/// product like `1e-18 × 1e-11` is `1E-29` here where `rust_decimal` rounds
/// it to zero. [`PyDecimal::from_decimal`] is exact, as a number beancount
/// reads from the ledger is: only arithmetic rounds.
#[derive(Debug, Clone)]
pub struct PyDecimal(PyNum);

impl Default for PyDecimal {
    /// Zero.
    fn default() -> Self {
        Self(PyNum {
            neg: false,
            coeff: bigdecimal::num_bigint::BigUint::ZERO,
            exp: 0,
        })
    }
}

impl PyDecimal {
    /// `d`, exactly.
    #[must_use]
    pub fn from_decimal(d: Decimal) -> Self {
        Self(PyNum::from_decimal(d))
    }

    /// The number beancount reads for a ledger number written as `d`.
    ///
    /// beancount's parser reads the digits exactly (`Decimal(text)`) and
    /// applies a leading `-` as Python's unary minus, which rounds to the
    /// context like any operation. So a positive number is exact and a
    /// negative one keeps 28 significant digits: `-11.000000000000000000000000021`
    /// reads as `-11.00000000000000000000000002` (bean-check 3.2.3), where a
    /// `Decimal` holds all 29. Only a number of more than 28 significant
    /// digits differs from [`PyDecimal::from_decimal`].
    #[must_use]
    pub fn from_ledger_number(d: Decimal) -> Self {
        let n = PyNum::from_decimal(d);
        Self(if n.neg { py_fix(n) } else { n })
    }

    /// `self × rhs`, rounded to 28 significant digits.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        Self(py_mul_num(&self.0, &rhs.0))
    }

    /// `self + rhs`, rounded to 28 significant digits.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        Self(py_add(&self.0, &rhs.0))
    }

    /// Whether this is zero (of either sign).
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// The same value as a `BigDecimal`, exactly.
    #[must_use]
    pub fn to_bigdecimal(&self) -> bigdecimal::BigDecimal {
        use bigdecimal::num_bigint::{BigInt, Sign};
        let sign = if self.0.neg { Sign::Minus } else { Sign::Plus };
        bigdecimal::BigDecimal::new(
            BigInt::from_biguint(sign, self.0.coeff.clone()),
            -self.0.exp,
        )
    }
}

/// `a / b` as Python computes it — `Decimal.__truediv__`, line for line.
///
/// `None` when `b` is zero (Python raises: `DivisionByZero`, or
/// `InvalidOperation` for `0 / 0`, both trapped by the default context).
fn py_div_num(a: &PyNum, b: &PyNum) -> Option<PyNum> {
    if b.is_zero() {
        return None;
    }
    let neg = a.neg != b.neg;
    let ideal_exp = a.exp - b.exp;
    if a.is_zero() {
        // `exp = self._exp - other._exp`, coefficient 0.
        return Some(PyNum {
            neg,
            coeff: bigdecimal::num_bigint::BigUint::ZERO,
            exp: ideal_exp,
        });
    }
    // Scale the dividend so the integer quotient has PY_PREC + 1 or + 2
    // digits: enough to round from.
    let shift = digit_count(&b.coeff) as i64 - digit_count(&a.coeff) as i64 + PY_PREC as i64 + 1;
    let mut exp = ideal_exp - shift;
    let (mut coeff, remainder) = if shift >= 0 {
        let num = &a.coeff * pow10(shift.unsigned_abs());
        (&num / &b.coeff, &num % &b.coeff)
    } else {
        let den = &b.coeff * pow10(shift.unsigned_abs());
        (&a.coeff / &den, &a.coeff % &den)
    };
    if remainder == bigdecimal::num_bigint::BigUint::ZERO {
        // Exact: strip the zeros the shift invented, but only down to the
        // ideal exponent. `10.00 / 4` stops at `2.50`; `10 / 4` at `2.5`.
        while exp < ideal_exp && (&coeff % 10u32) == bigdecimal::num_bigint::BigUint::ZERO {
            coeff /= 10u32;
            exp += 1;
        }
    } else if (&coeff % 5u32) == bigdecimal::num_bigint::BigUint::ZERO {
        // Inexact: a sticky digit, so a quotient just above a tie (or just
        // above an exact truncation) cannot round as if it were one.
        coeff += 1u32;
    }
    Some(py_fix(PyNum { neg, coeff, exp }))
}

/// `round(a / b)` to `Decimal::MAX_SCALE` places, half to even, exactly.
///
/// The fallback for a quotient Python carries further down than a `Decimal`
/// can: the EXACT quotient rounded once, never Python's already-rounded
/// result rounded a second time.
fn quotient_at_max_scale(a: &PyNum, b: &PyNum) -> Option<Decimal> {
    let k = a.exp - b.exp + i64::from(Decimal::MAX_SCALE);
    let (num, den) = if k >= 0 {
        (&a.coeff * pow10(k.unsigned_abs()), b.coeff.clone())
    } else {
        (a.coeff.clone(), &b.coeff * pow10(k.unsigned_abs()))
    };
    let mut q = &num / &den;
    let twice_rest = (&num % &den) * 2u32;
    let q_is_odd = (&q % 2u32) == bigdecimal::num_bigint::BigUint::from(1u32);
    if twice_rest > den || (twice_rest == den && q_is_odd) {
        q += 1u32;
    }
    if q == bigdecimal::num_bigint::BigUint::ZERO {
        // A nonzero quotient below half of `1e-28`: the only `Decimal` it
        // rounds to is zero, a number nobody wrote. Refuse it.
        return None;
    }
    to_decimal_parts(a.neg != b.neg, &q, Decimal::MAX_SCALE)
}

fn to_decimal_parts(
    neg: bool,
    magnitude: &bigdecimal::num_bigint::BigUint,
    scale: u32,
) -> Option<Decimal> {
    let m = i128::try_from(magnitude).ok()?;
    let d = Decimal::try_from_i128_with_scale(if neg { -m } else { m }, scale).ok()?;
    // A zero has no sign in bookkeeping (see `negate_python`).
    Some(if d.is_zero() { d.abs() } else { d })
}

/// Turn a Python result into the `Decimal` with the same value and digits.
///
/// Exact for every result whose exponent is in `-28..=0` — the
/// `to_string()` of the `Decimal` is then Python's `format(q, "f")`. Two
/// shapes have no such `Decimal`, and are documented on [`py_div`].
fn py_to_decimal(q: &PyNum, a: &PyNum, b: &PyNum) -> Option<Decimal> {
    if q.exp > 0 {
        // Python writes `2E+1`; `rust_decimal` has no negative scale, so the
        // same value is the integer `20`. `None` past `Decimal::MAX`.
        let value = &q.coeff * pow10(q.exp.unsigned_abs());
        return to_decimal_parts(q.neg, &value, 0);
    }
    let scale = u32::try_from(q.exp.unsigned_abs()).unwrap_or(u32::MAX);
    if scale <= Decimal::MAX_SCALE {
        return to_decimal_parts(q.neg, &q.coeff, scale);
    }
    if q.is_zero() {
        return Some(Decimal::new(0, Decimal::MAX_SCALE));
    }
    quotient_at_max_scale(a, b)
}

/// Divide exactly as Python's `decimal` does under beancount's context.
///
/// beancount derives every per-unit number it books from a total with a bare
/// `Decimal` division in Python's default context (`prec=28`,
/// `ROUND_HALF_EVEN`): `{{T}}` and `{a # b}` in
/// `booking_full.convert_costspec_to_cost`, `@@` in the parser's
/// `Builder.posting`, an interpolated `{}` cost or `@` price in
/// `booking_full.interpolate_group`, and units solved there through a price or
/// a per-unit cost (`weight / price.number`, #3452). (rustledger diverges on
/// purpose for the
/// interpolated `@` price, whose inexact quotient keeps
/// [`checked_div_python_scale`]'s extra digit so its posting still weighs
/// back to the total it was solved from; see `rustledger_booking`'s
/// `interpolate`.) The General Decimal Arithmetic rule it follows:
///
/// * **Exact quotient:** the exponent closest to the ideal exponent
///   `exp(a) − exp(b)` — trailing zeros are kept down to it, never past it.
///   `10 / 4` is `2.5`, `10.00 / 4` is `2.50`, `7.5 / 3` is `2.5`.
/// * **Inexact quotient:** rounded half-even to 28 SIGNIFICANT digits.
///   `10 / 3` is `3.333333333333333333333333333` (27 places), where
///   `rust_decimal`'s own division keeps 28 places and lands on a different
///   value in the last digit (#2652).
///
/// # Where a `Decimal` cannot hold Python's answer
///
/// * **A positive exponent** (`10 / 0.5` is `2E+1`): returned as the
///   same value at scale 0 (`20`). `rust_decimal` has no negative scale;
///   the value is identical and only the notation differs. `None` past
///   `Decimal::MAX`, as `checked_div` does.
/// * **An exponent below −28** (`1 / 30000000000` is
///   `3.333333333333333333333333333E-11`): Python keeps 28 significant
///   digits that need 38 places. The exact quotient is rounded ONCE,
///   half-even, to 28 places (`0.0000000000333333333333333333`) — the
///   nearest `Decimal`, which is what `checked_div` returned before this
///   helper. When that nearest `Decimal` is zero for a nonzero quotient the
///   result is `None`, not a zero nobody wrote (the underflow class of
///   #2344).
/// * **A negative zero** (`0.00 / -4` is `-0.00` in Python) comes back
///   unsigned, the crate's rule for zero (see [`negate_python`]).
///
/// `None` on division by zero.
#[must_use]
pub fn py_div(a: Decimal, b: Decimal) -> Option<Decimal> {
    py_div_by_pow10(a, b)
        .or_else(|| py_div_u128(a, b))
        .or_else(|| py_div_big(a, b))
}

/// Multiply exactly as Python's `decimal` does under beancount's context.
///
/// The exact product, rounded half-even to 28 SIGNIFICANT digits, at the
/// exponent `exp(a) + exp(b)` when nothing is rounded (Python keeps a
/// product's trailing zeros: `1.10 × 2` is `2.20`). `rust_decimal`'s own
/// `checked_mul` keeps up to 29 digits instead, so a product needing more
/// lands on a different last digit: `4.80 × 0.2666666666666666666666666667`
/// is `1.280000000000000000000000000` here and in Python, and
/// `1.2800000000000000000000000002` from `checked_mul`.
///
/// beancount's price conversions multiply like this (`convert_amount`'s
/// `amt.number * rate`, and `amt.number * rate1 * rate2` through a position's
/// cost currency), so BQL's `convert` uses it to give bean-query's digits
/// (#3453).
///
/// # Where a `Decimal` cannot hold Python's answer
///
/// * **A positive exponent** (`2E+1`): the same value at scale 0; `None` past
///   `Decimal::MAX`.
/// * **An exponent below −28** (`1E-20 × 3E-20`): the EXACT product rounded
///   once, half-even, to 28 places. When that is zero for a nonzero product
///   the result is `None`, not a zero nobody wrote (as [`py_div`]).
/// * **A negative zero** comes back unsigned (see [`negate_python`]).
#[must_use]
pub fn py_mul(a: Decimal, b: Decimal) -> Option<Decimal> {
    // The common case: an exact product of at most 28 digits at a scale a
    // `Decimal` holds is Python's answer as it stands, mantissa and scale.
    let scale = a.scale() + b.scale();
    if scale <= Decimal::MAX_SCALE
        && let Some(m) = a.mantissa().checked_mul(b.mantissa())
        && m.unsigned_abs() < 10u128.pow(PY_PREC as u32)
    {
        let d = Decimal::try_from_i128_with_scale(m, scale).ok()?;
        return Some(if d.is_zero() { d.abs() } else { d });
    }
    py_mul_big(a, b)
}

/// [`py_mul`] on `BigUint` coefficients: every case.
fn py_mul_big(a: Decimal, b: Decimal) -> Option<Decimal> {
    let (a, b) = (PyNum::from_decimal(a), PyNum::from_decimal(b));
    let exact = PyNum {
        neg: a.neg != b.neg,
        coeff: &a.coeff * &b.coeff,
        exp: a.exp + b.exp,
    };
    let q = py_fix(exact.clone());
    if q.exp > 0 {
        let value = &q.coeff * pow10(q.exp.unsigned_abs());
        return to_decimal_parts(q.neg, &value, 0);
    }
    let q_scale = u32::try_from(q.exp.unsigned_abs()).unwrap_or(u32::MAX);
    if q_scale <= Decimal::MAX_SCALE {
        return to_decimal_parts(q.neg, &q.coeff, q_scale);
    }
    if exact.is_zero() {
        return Some(Decimal::new(0, Decimal::MAX_SCALE));
    }
    // Python keeps 28 digits further down than a `Decimal` reaches: round the
    // EXACT product once to `MAX_SCALE` places, never Python's rounded one.
    let drop = u64::try_from(-exact.exp - i64::from(Decimal::MAX_SCALE)).ok()?;
    let unit = pow10(drop);
    let mut kept = &exact.coeff / &unit;
    let twice_rest = (&exact.coeff % &unit) * 2u32;
    let kept_is_odd = (&kept % 2u32) == bigdecimal::num_bigint::BigUint::from(1u32);
    if twice_rest > unit || (twice_rest == unit && kept_is_odd) {
        kept += 1u32;
    }
    if kept == bigdecimal::num_bigint::BigUint::ZERO {
        return None;
    }
    to_decimal_parts(exact.neg, &kept, Decimal::MAX_SCALE)
}

/// [`py_div`] for a divisor that is a power of ten (`1`, `10`, `1.00`,
/// `0.01`): no division at all, the dividend's digits with the exponent
/// moved.
///
/// An `@@` total over one unit is the common case (hledger's benchmark
/// journal writes one on a third of its transactions), and dividing it the
/// general way cost a scaled `u128` division and a trailing-zero strip of
/// up to 28 steps, to arrive at the dividend it started from.
///
/// For `b = 10^m × 10^-s` the quotient is exact: the coefficient of `a` at
/// exponent `exp(a) + s − m`, which is `m` below the ideal exponent
/// `exp(a) − exp(b)`. [`py_div_num`] keeps trailing zeros down to the ideal
/// exponent and no further, so it strips at most `m` of them; with at most
/// 28 digits [`py_fix`] rounds nothing. Every other shape is `None`, for
/// the general path: a zero dividend, a 29-digit one (which `py_fix` rounds),
/// and a result [`py_to_decimal`] treats specially (a positive exponent, a
/// scale past [`Decimal::MAX_SCALE`]). `test_py_div_by_pow10_matches_big`
/// holds it to [`py_div_big`], mantissa and scale.
fn py_div_by_pow10(a: Decimal, b: Decimal) -> Option<Decimal> {
    let bc = b.mantissa().unsigned_abs();
    let m = bc.checked_ilog10()?;
    if bc != 10u128.pow(m) {
        return None;
    }
    let mut coeff = a.mantissa().unsigned_abs();
    if coeff == 0 || coeff >= 10u128.pow(PY_PREC as u32) {
        return None;
    }
    let ideal_exp = i64::from(b.scale()) - i64::from(a.scale());
    let mut exp = ideal_exp - i64::from(m);
    while exp < ideal_exp && coeff.is_multiple_of(10) {
        coeff /= 10;
        exp += 1;
    }
    let scale = u32::try_from(-exp).ok()?;
    if scale > Decimal::MAX_SCALE {
        return None;
    }
    let magnitude = i128::try_from(coeff).ok()?;
    let neg = a.is_sign_negative() != b.is_sign_negative();
    Decimal::try_from_i128_with_scale(if neg { -magnitude } else { magnitude }, scale).ok()
}

/// [`py_div`] on `BigUint` coefficients: every case, including the ones
/// [`py_div_u128`] leaves to it.
fn py_div_big(a: Decimal, b: Decimal) -> Option<Decimal> {
    let (a, b) = (PyNum::from_decimal(a), PyNum::from_decimal(b));
    let q = py_div_num(&a, &b)?;
    py_to_decimal(&q, &a, &b)
}

/// Strip up to `room` trailing decimal zeros from `coeff`: as many as it has,
/// but no more than `room`. Returns the stripped coefficient and the `room`
/// left over, so `room - left` zeros were removed.
///
/// Exactly `while room > 0 && coeff % 10 == 0 { coeff /= 10; room -= 1 }`,
/// in fewer divisions: steps of 10^16, 10^8, 10^4 and 10^2 while both the
/// zeros and the room allow, then single zeros. After the 10^2 step fewer
/// than two zeros remain to strip, so the single step finishes the job
/// (`test_strip_zeros_matches_one_at_a_time` pins the two together). A
/// coefficient that fits a `u64` is stripped in `u64` arithmetic, which the
/// processor divides natively rather than through a `u128` library call.
fn strip_zeros(coeff: u128, room: u32) -> (u128, u32) {
    if let Ok(small) = u64::try_from(coeff) {
        let mut c = small;
        let mut room = room;
        for (unit, k) in [
            (10_000_000_000_000_000u64, 16),
            (100_000_000, 8),
            (10_000, 4),
            (100, 2),
            (10, 1),
        ] {
            while room >= k && c.is_multiple_of(unit) {
                c /= unit;
                room -= k;
            }
        }
        return (u128::from(c), room);
    }
    let mut c = coeff;
    let mut room = room;
    for (unit, k) in [
        (10_000_000_000_000_000u128, 16),
        (100_000_000, 8),
        (10_000, 4),
        (100, 2),
        (10, 1),
    ] {
        while room >= k && c.is_multiple_of(unit) {
            c /= unit;
            room -= k;
            // Below `u64::MAX` the rest is cheaper in native arithmetic.
            if u64::try_from(c).is_ok() {
                return strip_zeros(c, room);
            }
        }
    }
    (c, room)
}

/// [`py_div`] in `u128`, for the common case: the same steps as
/// [`py_div_num`], [`py_fix`] and [`py_to_decimal`], each written for a
/// coefficient that fits a `u128`, so a quotient costs a few hundred
/// instructions instead of the `BigUint` arithmetic's few thousand (beancount's
/// `@@` total price is divided like this for every posting that writes one).
///
/// `None` hands the division to [`py_div_big`]: a zero operand, a scaled
/// dividend past `u128` (possible once the divisor has 10 digits), and the result
/// shapes [`py_to_decimal`] treats specially (a positive exponent, a scale
/// past [`Decimal::MAX_SCALE`]). It never answers differently from
/// [`py_div_big`], which `test_py_div_u128_matches_big` checks digit for digit.
fn py_div_u128(a: Decimal, b: Decimal) -> Option<Decimal> {
    fn digits(n: u128) -> u32 {
        n.checked_ilog10().map_or(1, |d| d + 1)
    }
    let (ac, bc) = (a.mantissa().unsigned_abs(), b.mantissa().unsigned_abs());
    if ac == 0 || bc == 0 {
        return None;
    }
    let prec = PY_PREC as u32;
    let ideal_exp = i64::from(b.scale()) - i64::from(a.scale());
    // `py_div_num`'s shift. A `Decimal` coefficient has at most 29 digits and
    // a nonzero one at least 1, so the shift is at least 1.
    let shift = (digits(bc) + prec + 1).checked_sub(digits(ac))?;
    let num = ac.checked_mul(10u128.checked_pow(shift)?)?;
    let mut exp = ideal_exp - i64::from(shift);
    let mut coeff = num / bc;
    // The remainder from the quotient, not a second `u128` division.
    if num - coeff * bc == 0 {
        // Strip trailing zeros back toward the ideal exponent, at most
        // `shift` of them. One at a time this was up to 30 `u128` divisions
        // and remainders, each a library call: an exact `@@` total over one
        // unit (`10 USD` → `10`) strips 28 zeros, and on a journal where two
        // transactions in three carry a price that loop was most of `py_div`.
        // In steps of 10^16, 10^8, .., 10^1 instead, the same zeros go in a
        // handful; the last step strips one at a time, so the result is
        // exactly what the one-at-a-time loop gives.
        let (stripped, left) = strip_zeros(coeff, shift);
        coeff = stripped;
        exp = ideal_exp - i64::from(left);
    } else if coeff % 5 == 0 {
        coeff += 1;
    }
    // `py_fix`.
    let len = digits(coeff);
    if len > prec {
        let drop = len - prec;
        let unit = 10u128.pow(drop);
        let mut kept = coeff / unit;
        let rest = coeff % unit;
        let half = unit / 2;
        if rest > half || (rest == half && kept % 2 == 1) {
            kept += 1;
        }
        exp += i64::from(drop);
        if digits(kept) > prec {
            kept /= 10;
            exp += 1;
        }
        coeff = kept;
    }
    // `py_to_decimal`'s ordinary case.
    let scale = u32::try_from(-exp).ok()?;
    if scale > Decimal::MAX_SCALE {
        return None;
    }
    let magnitude = i128::try_from(coeff).ok()?;
    let neg = a.is_sign_negative() != b.is_sign_negative();
    let signed = if neg { -magnitude } else { magnitude };
    let quotient = Decimal::try_from_i128_with_scale(signed, scale).ok()?;
    Some(if quotient.is_zero() {
        quotient.abs()
    } else {
        quotient
    })
}

/// The per-unit number of a compound cost `{per # total}` over `units`, as
/// beancount computes it.
///
/// That is `(total + per × |units|) / |units|`, each step rounded to Python's
/// 28-digit context in turn (`booking_full.convert_costspec_to_cost`).
///
/// The intermediates are held as Python holds them, with an unbounded
/// exponent, so a product too small for a `Decimal` (`1e-11 × 1e-18`) is
/// carried exactly instead of rounding to zero (#2351). The final quotient
/// leaves through the same conversion as [`py_div`], with the same `None`
/// cases; zero `units` is `None`.
#[must_use]
pub fn py_compound_per_unit(per_unit: Decimal, total: Decimal, units: Decimal) -> Option<Decimal> {
    let n = PyNum::from_decimal(units.abs());
    let product = py_mul_num(&PyNum::from_decimal(per_unit), &n);
    let cost_total = py_add(&PyNum::from_decimal(total), &product);
    let q = py_div_num(&cost_total, &n)?;
    py_to_decimal(&q, &cost_total, &n)
}

/// Half a unit in the last decimal place of `number`: `0.005` for `106.67`,
/// `0.5` for `110`. At 28 decimal places the half unit cannot be written, and
/// it is one unit in the 28th place instead.
#[must_use]
pub fn half_unit_in_last_place(number: Decimal) -> Decimal {
    Decimal::try_new(5, number.scale() + 1).unwrap_or(Decimal::new(1, 28))
}

/// How far a number a spec states may be from the value its author meant.
///
/// Half a unit in the last place written, for a number typed to the places
/// its author chose. A number that fills `Decimal`'s digits was not typed:
/// it is an expression's result (`{{*, 1604500/66 USD}}`), rounded at every
/// operation, and how many operations depends on how the expression was
/// written (`r*S/N` rounds once, `r*a/N + r*b/N` three times). So its last
/// digit is noise, and it is held to one unit in the place before that: a
/// correct sum of fractions landed two units out in one of 200 generated
/// claims, and nothing an author means lives in the 28th digit.
#[must_use]
pub fn written_allowance(number: Decimal) -> Decimal {
    if fills_decimal(number) {
        // At least 28 digits, so there is a place before the last.
        Decimal::try_new(1, number.scale().saturating_sub(1)).unwrap_or(Decimal::ONE)
    } else {
        half_unit_in_last_place(number)
    }
}

/// Whether `number` uses all of `Decimal`'s precision: 28 or 29 significant
/// digits, which is what a rounded result has (106.666… is
/// `106.66666666666666666666666667`).
#[must_use]
pub fn fills_decimal(number: Decimal) -> bool {
    number
        .mantissa()
        .unsigned_abs()
        .checked_ilog10()
        .is_some_and(|l| l + 1 >= 28)
}

/// `number` as Python's `str(Decimal)` writes it: the decimal spec's
/// to-scientific-string.
///
/// Plain unless the adjusted exponent (`digits - scale - 1`, a zero
/// coefficient counting as one digit) is below -6; then the first
/// coefficient digit, the rest after a point, and the adjusted exponent.
/// Every coefficient digit is kept, trailing zeros included:
///
/// ```text
///   0.000001    ->  0.000001
///   0.0000001   ->  1E-7
///   0.00000010  ->  1.0E-7
///   -0.00000012 ->  -1.2E-7
///   0.0000000   ->  0E-7
/// ```
///
/// Python also goes exponential for a positive exponent (`1E+2`), which a
/// `rust_decimal` cannot hold, so that branch never arises here.
///
/// The one rendering of a bare number wherever bean-query calls `str()`:
/// its number column, the BQL `str()` function and a PIVOT BY header (#2053,
/// #3543). The `check_average_cost` plugin keeps its own copy (`to_str`
/// there) because it formats a `BigDecimal`, which can hold a positive
/// exponent.
#[must_use]
pub fn python_str(number: Decimal) -> String {
    let scale = i64::from(number.scale());
    let mantissa = number.mantissa().unsigned_abs();
    // The coefficient's digit count, without formatting it: nearly every
    // number takes the plain branch, which never reads the digits (#3631).
    let digits = mantissa.checked_ilog10().map_or(1, |d| i64::from(d) + 1);
    let adjusted = digits - scale - 1;
    if adjusted >= -6 {
        return number.to_string();
    }
    let coefficient = mantissa.to_string();
    let sign = if number.is_sign_negative() { "-" } else { "" };
    let (head, tail) = coefficient.split_at(1);
    let point = if tail.is_empty() { "" } else { "." };
    format!("{sign}{head}{point}{tail}E{adjusted}")
}

#[cfg(test)]
mod tests {
    /// Expected strings are bean-query 0.2.0's `str(number)` on a ledger
    /// posting each value (beancount 3.2.3).
    #[test]
    fn python_str_matches_bean_query_str() {
        for (input, want) in [
            ("0.0000001", "1E-7"),
            ("0.000001", "0.000001"),
            ("0.00000010", "1.0E-7"),
            ("100", "100"),
            ("-0.00000012", "-1.2E-7"),
            ("0.0000000", "0E-7"),
            ("0.01", "0.01"),
            ("1.0000000", "1.0000000"),
        ] {
            let value = Decimal::from_str_exact(input).expect("literal");
            assert_eq!(python_str(value), want, "input {input}");
        }
    }

    /// `python_str` counts the coefficient's digits arithmetically (#3631).
    /// Pinned against the count it replaced, the length of the formatted
    /// coefficient, on every digit-count boundary (0, 9/10, 99/100, ...,
    /// the 96-bit maximum) at every scale and both signs: the two give the
    /// same string.
    #[test]
    fn python_str_digit_count_matches_formatted_coefficient() {
        fn reference(number: Decimal) -> String {
            let scale = i64::from(number.scale());
            let coefficient = number.mantissa().unsigned_abs().to_string();
            let adjusted = coefficient.len() as i64 - scale - 1;
            if adjusted >= -6 {
                return number.to_string();
            }
            let sign = if number.is_sign_negative() { "-" } else { "" };
            let (head, tail) = coefficient.split_at(1);
            let point = if tail.is_empty() { "" } else { "." };
            format!("{sign}{head}{point}{tail}E{adjusted}")
        }
        let max = Decimal::MAX.mantissa();
        let mut mantissas = vec![0i128, 1, max];
        let mut p = 10i128;
        while p <= max {
            mantissas.extend([p - 1, p, p + 1]);
            p = p.saturating_mul(10);
        }
        for m in mantissas.into_iter().filter(|m| *m <= max) {
            for scale in 0..=Decimal::MAX_SCALE {
                for m in [m, -m] {
                    let number = Decimal::from_i128_with_scale(m, scale);
                    assert_eq!(
                        python_str(number),
                        reference(number),
                        "{m} at scale {scale}"
                    );
                }
            }
        }
    }

    /// `with_ideal_scale` must never produce a `Decimal` above
    /// `Decimal::MAX_SCALE`, however large the ideal it is asked for.
    ///
    /// `rescale` does not enforce the limit for a nonzero value: `0.5` rescaled
    /// to 36 comes back at scale 29, and `from_parts` rebuilding that value
    /// from its own parts panics. The check below is that rebuild, so a
    /// regression shows up as the panic a downstream caller would hit.
    #[test]
    fn with_ideal_scale_never_exceeds_max_scale() {
        for (value, ideal) in [("0.5", 36i64), ("0.311728394506172839", 35), ("0.05", 56)] {
            let got = with_ideal_scale(Decimal::from_str_exact(value).expect("literal"), ideal);
            assert!(
                got.scale() <= Decimal::MAX_SCALE,
                "{value} at ideal {ideal}: scale {}",
                got.scale()
            );
            let m = got.mantissa().unsigned_abs();
            #[allow(clippy::cast_possible_truncation)]
            let rebuilt = Decimal::from_parts(
                m as u32,
                (m >> 32) as u32,
                (m >> 64) as u32,
                got.is_sign_negative(),
                got.scale(),
            );
            assert_eq!(
                rebuilt, got,
                "{value} must survive a rebuild from its own parts"
            );
        }
    }

    use super::*;

    /// The `u128` fast path gives exactly the `BigUint` path's answer, digit
    /// for digit (mantissa and scale, not only the value), wherever it
    /// answers; and it answers for the divisions ledgers make.
    #[test]
    fn test_strip_zeros_matches_one_at_a_time() {
        fn one_at_a_time(mut c: u128, mut room: u32) -> (u128, u32) {
            while room > 0 && c.is_multiple_of(10) {
                c /= 10;
                room -= 1;
            }
            (c, room)
        }
        // Every count of trailing zeros a quotient can carry (up to 38), each
        // against every room (the shift is at most 58), on both sides of
        // `u64::MAX`, with zero digits inside the coefficient too.
        let bodies: [u128; 8] = [
            1,
            7,
            61,
            101,
            12_345_000_678,
            u128::from(u64::MAX),
            u128::from(u64::MAX) + 1,
            340_282_366_920_938_463_463,
        ];
        for body in bodies {
            for zeros in 0..=38u32 {
                let Some(c) = 10u128.checked_pow(zeros).and_then(|p| body.checked_mul(p)) else {
                    continue;
                };
                for room in 0..=60u32 {
                    assert_eq!(
                        strip_zeros(c, room),
                        one_at_a_time(c, room),
                        "{c} with room {room}"
                    );
                }
            }
        }
        assert_eq!(strip_zeros(0, 5), one_at_a_time(0, 5));
    }

    /// `PyDecimal` against Python's default context (outputs of `str()` on
    /// the same expressions in Python 3).
    #[test]
    fn test_py_decimal_matches_python() {
        use std::str::FromStr;
        let py = |text: &str| PyDecimal::from_decimal(Decimal::from_str_exact(text).unwrap());
        let big = |text: &str| bigdecimal::BigDecimal::from_str(text).unwrap();
        // Below a `Decimal`'s floor: `1E-29`.
        let tiny = py("0.000000000000000001").mul(&py("0.00000000001"));
        assert_eq!(tiny.to_bigdecimal(), big("1E-29"));
        // Rounded at the 28th significant digit: `1.000000000000000000000000002`.
        let a = py("1.000000000000000000000000001");
        assert_eq!(
            a.mul(&a).to_bigdecimal(),
            big("1.000000000000000000000000002")
        );
        // Sums round too: `1000 + 1E-29` is `1000.000000000000000000000000`,
        // and `- 1000` leaves `0E-24`.
        let sum = py("1000").add(&tiny);
        assert_eq!(sum.to_bigdecimal(), big("1000"));
        assert!(sum.add(&py("-1000")).is_zero());
        // `0.5 * 3 + 1E-39` is `1.500000000000000000000000000`.
        let sum = py("0.5")
            .mul(&py("3"))
            .add(&tiny.mul(&tiny).mul(&py("10000000000000000000")));
        assert_eq!(sum.to_bigdecimal(), big("1.5"));
        assert!(PyDecimal::default().is_zero());
        // A negated literal is rounded, a positive one is not (bean-check
        // 3.2.3 reads `-11.000000000000000000000000021` as
        // `-11.00000000000000000000000002`).
        let lit = |text: &str| Decimal::from_str_exact(text).unwrap();
        assert_eq!(
            PyDecimal::from_ledger_number(lit("-11.000000000000000000000000021")).to_bigdecimal(),
            big("-11.00000000000000000000000002")
        );
        assert_eq!(
            PyDecimal::from_ledger_number(lit("11.000000000000000000000000021")).to_bigdecimal(),
            big("11.000000000000000000000000021")
        );
    }

    /// `py_mul` against Python's own products (`Decimal(a) * Decimal(b)` in the
    /// default context, printed with `format(p, "f")`), mantissa and scale.
    #[test]
    fn test_py_mul_matches_python() {
        let lit = |text: &str| Decimal::from_str_exact(text).expect("literal");
        let repr = |q: Option<Decimal>| q.map(|q| (q.mantissa(), q.scale()));
        for (a, b, python) in [
            // The #3453 noise: 29 digits from `checked_mul`, 28 here.
            (
                "4.80",
                "0.2666666666666666666666666667",
                Some("1.280000000000000000000000000"),
            ),
            (
                "3",
                "0.3333333333333333333333333333",
                Some("0.9999999999999999999999999999"),
            ),
            (
                "1100",
                "0.9090909090909090909090909091",
                Some("1000.000000000000000000000000"),
            ),
            ("1.10", "2", Some("2.20")),
            ("0.00", "1.5", Some("0.000")),
            // Python's `-0.0`, unsigned.
            ("0", "-1.5", Some("0.0")),
            // `3.961408125713216879677197517E+28`.
            (
                "79228162514264337593543950335",
                "0.5",
                Some("39614081257132168796771975170"),
            ),
            (
                "123456789012345678901234567.8",
                "10",
                Some("1234567890123456789012345678"),
            ),
            // Below 28 places: the exact product rounded once to 28 places.
            (
                "-0.005",
                "1.23456789012345678901234567",
                Some("-0.0061728394506172839450617284"),
            ),
            (
                "0.000000000000015",
                "0.00000000000001",
                Some("0.0000000000000000000000000002"),
            ),
            // Nonzero products a `Decimal` can only round to zero.
            ("0.00000000000000000001", "0.00000000000000000003", None),
            ("0.0000000000000025", "0.00000000000002", None),
        ] {
            let (a, b) = (lit(a), lit(b));
            assert_eq!(repr(py_mul(a, b)), repr(python.map(lit)), "{a} × {b}");
            assert_eq!(repr(py_mul(a, b)), repr(py_mul(b, a)), "{a} × {b} commutes");
        }
        // The fast path never answers differently from the general one.
        for (a, b) in [("1.10", "2"), ("0.00", "1.5"), ("12345.678", "0.001")] {
            assert_eq!(
                repr(py_mul(lit(a), lit(b))),
                repr(py_mul_big(lit(a), lit(b)))
            );
        }
    }

    #[test]
    fn test_py_div_u128_matches_big() {
        let lit = |text: &str| Decimal::from_str_exact(text).expect("literal");
        let repr = |q: Option<Decimal>| q.map(|q| (q.mantissa(), q.scale()));
        let check = |a: Decimal, b: Decimal| -> bool {
            let fast = py_div_u128(a, b);
            if fast.is_some() {
                assert_eq!(repr(fast), repr(py_div_big(a, b)), "{a} / {b}");
            }
            assert_eq!(repr(py_div(a, b)), repr(py_div_big(a, b)), "{a} / {b}");
            fast.is_some()
        };
        // Python's own examples (see `py_div`), ties, carries, signs, zeros,
        // the extremes, and the shapes left to the `BigUint` path.
        let fixed = [
            ("10", "4"),
            ("10.00", "4"),
            ("7.5", "3"),
            ("10", "3"),
            ("2", "3"),
            ("1", "7"),
            ("-1", "7"),
            ("1", "-7"),
            ("0.72", "1"),
            ("1604500", "66"),
            ("100.00", "3"),
            ("9.999999999999999999999999999", "1"),
            ("9999999999999999999999999995", "10"),
            ("29999999999999999999999999995", "3"),
            ("1", "30000000000"),
            ("10", "0.5"),
            ("0.00", "-4"),
            ("0", "1"),
            ("1", "0"),
            ("79228162514264337593543950335", "1"),
            (
                "79228162514264337593543950335",
                "0.0000000000000000000000000001",
            ),
            (
                "0.0000000000000000000000000001",
                "79228162514264337593543950335",
            ),
            ("0.0000000000000000000000000001", "3"),
            ("123456789", "123456789"),
            ("1.5", "1.50"),
        ];
        for (a, b) in fixed {
            check(lit(a), lit(b));
        }
        // A deterministic sweep (xorshift) over coefficients of every digit
        // count, every scale and both signs, with small divisors weighted
        // in, as ledgers write them.
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut draw = |small: bool| {
            let digits = if small {
                1 + next() % 6
            } else {
                1 + next() % 29
            };
            let mantissa = u128::from(next()) << 64 | u128::from(next());
            let mantissa =
                mantissa % 10u128.pow(u32::try_from(digits).expect("small")) % (1u128 << 96);
            let scale = u32::try_from(next() % 29).expect("small");
            let neg = next() % 2 == 0;
            #[allow(clippy::cast_possible_truncation)]
            Decimal::from_parts(
                mantissa as u32,
                (mantissa >> 32) as u32,
                (mantissa >> 64) as u32,
                neg,
                scale,
            )
        };
        let mut answered = 0;
        // Shrunk under Miri (#3151), whose per-step cost made the native
        // count a share of the weekly job's 40-minute budget on its own; the
        // full count runs in the normal test suite.
        let cases = if cfg!(miri) { 60 } else { 60_000 };
        for i in 0..cases {
            if check(draw(false), draw(i % 2 == 0)) {
                answered += 1;
            }
        }
        assert!(
            answered > cases / 3,
            "the fast path answered only {answered} of {cases}"
        );
    }

    /// The power-of-ten path gives exactly the `BigUint` path's answer,
    /// mantissa and scale, wherever it answers: every divisor `10^m` at every
    /// scale (`1`, `1.00`, `10`, `0.01`, ...), both signs, against dividends
    /// of every digit count and scale (0 and 28 included), with trailing
    /// zeros weighted in so the strip stops at each possible place.
    #[test]
    fn test_py_div_by_pow10_matches_big() {
        let repr = |q: Option<Decimal>| q.map(|q| (q.mantissa(), q.scale()));
        let check = |a: Decimal, b: Decimal| -> bool {
            let fast = py_div_by_pow10(a, b);
            if fast.is_some() {
                assert_eq!(repr(fast), repr(py_div_big(a, b)), "{a} / {b}");
            }
            assert_eq!(repr(py_div(a, b)), repr(py_div_big(a, b)), "{a} / {b}");
            fast.is_some()
        };
        for (a, b) in [
            ("10", "1"),
            ("0.72", "1"),
            ("-0.72", "1"),
            ("0.72", "-1"),
            ("-0.72", "-1"),
            ("1.30", "1.00"),
            ("1.5", "1.50"),
            ("100", "10"),
            ("150", "100"),
            ("1.23", "0.01"),
            ("5", "0.1"),
            ("0", "1"),
            ("0.00", "-1"),
            ("9999999999999999999999999999", "1"),
            ("79228162514264337593543950335", "1"),
            ("0.0000000000000000000000000001", "10"),
            ("1", "10000000000000000000000000000"),
        ] {
            check(
                Decimal::from_str_exact(a).expect("literal"),
                Decimal::from_str_exact(b).expect("literal"),
            );
        }
        let mut state: u64 = 0xD1B5_4A32_D192_ED03;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        // Under Miri (#3151) every fourth exponent and scale (0, 4, ..., 28)
        // and one dividend each: 128 checks, not the 67,280 that would take
        // a large share of the weekly job's 40-minute budget on their own.
        // The full grid runs in the normal test suite.
        let (step, dividends) = if cfg!(miri) { (4, 1) } else { (1, 40) };
        let (mut answered, mut cases) = (0, 0);
        for m in (0..=28u32).step_by(step) {
            for b_scale in (0..=28u32).step_by(step) {
                for b_sign in [1i128, -1] {
                    let b = Decimal::from_i128_with_scale(b_sign * 10i128.pow(m), b_scale);
                    for _ in 0..dividends {
                        let digits = u32::try_from(1 + next() % 29).expect("small");
                        let mantissa = (u128::from(next()) << 64 | u128::from(next()))
                            % 10u128.pow(digits)
                            % (1u128 << 96);
                        // Trailing zeros, so the strip stops at every place.
                        let zeros = u32::try_from(next() % 30).expect("small");
                        let mantissa = mantissa
                            .checked_mul(10u128.pow(zeros))
                            .filter(|v| *v < 1u128 << 96)
                            .unwrap_or(mantissa);
                        let signed = i128::try_from(mantissa).expect("96 bits");
                        let scale = u32::try_from(next() % 29).expect("small");
                        let a = Decimal::from_i128_with_scale(
                            if next() % 2 == 0 { -signed } else { signed },
                            scale,
                        );
                        cases += 1;
                        if check(a, b) {
                            answered += 1;
                        }
                    }
                }
            }
        }
        assert!(
            answered > cases / 3,
            "the power-of-ten path answered only {answered} of {cases}"
        );
    }

    proptest::proptest! {
        #![proptest_config(rustledger_proptest::config!(if cfg!(miri) { 8 } else { 256 }))]

        /// [`test_py_div_by_pow10_matches_big`] over random dividends of the
        /// whole `Decimal` range and every power-of-ten divisor.
        #[test]
        fn test_py_div_by_pow10_matches_big_random(
            mantissa in -(1i128 << 96) + 1..(1i128 << 96),
            digits in 0u32..=29,
            scale in 0u32..=28,
            m in 0u32..=28,
            b_scale in 0u32..=28,
            b_neg: bool,
        ) {
            let repr = |q: Option<Decimal>| q.map(|q| (q.mantissa(), q.scale()));
            // Every digit count, zero (`digits == 0`) included.
            let mantissa = if digits > 28 { mantissa } else { mantissa % 10i128.pow(digits) };
            let a = Decimal::from_i128_with_scale(mantissa, scale);
            let b = Decimal::from_i128_with_scale(if b_neg { -1 } else { 1 } * 10i128.pow(m), b_scale);
            let fast = py_div_by_pow10(a, b);
            if fast.is_some() {
                proptest::prop_assert_eq!(repr(fast), repr(py_div_big(a, b)), "{} / {}", a, b);
            }
            proptest::prop_assert_eq!(repr(py_div(a, b)), repr(py_div_big(a, b)), "{} / {}", a, b);
        }
    }

    /// `quotient_to_decimal` returns what the expression it replaces returns,
    /// value and scale, on the quotients the AVERAGE escalation builds (sums
    /// of `units x cost` over sums of units), on exact quotients (which `/`
    /// ends early, keeping trailing zeros), on tiny and huge magnitudes, and
    /// on divisors either side of the 2^126 cut-over.
    #[test]
    fn quotient_to_decimal_matches_bigdecimal() {
        use bigdecimal::BigDecimal;
        use bigdecimal::num_bigint::BigInt;
        let reference = |num: &BigDecimal, den: &BigDecimal| {
            Decimal::from_str(&(num.clone() / den.clone()).to_plain_string()).ok()
        };
        let repr = |q: Option<Decimal>| q.map(|q| (q.mantissa(), q.scale()));
        let check = |num: &BigDecimal, den: &BigDecimal| {
            assert_eq!(
                repr(quotient_to_decimal(num, den)),
                repr(reference(num, den)),
                "{num} / {den}"
            );
        };
        let big = |text: &str| BigDecimal::from_str(text).expect("literal");
        for (num, den) in [
            ("10.00", "4"),
            ("10", "4"),
            ("1000", "8"),
            ("1", "8"),
            ("1", "16"),
            ("3", "6.4"),
            ("1.000", "8"),
            ("0.001", "0.0000064"),
            ("1", "3"),
            ("-1", "3"),
            ("1", "-3"),
            ("2", "3"),
            ("0.00", "7"),
            ("5", "1"),
            ("5", "1.000"),
            ("123", "123"),
            ("-123", "123"),
            ("1", "7000000000000000000000000000000"),
            ("1e-40", "3"),
            ("-1e-40", "3"),
            ("1e40", "3"),
            ("79228162514264337593543950335", "1.5"),
            ("79228162514264337593543950335", "0.5"),
            (
                "9999999999999999999999999999.95",
                "1.0000000000000000000000000001",
            ),
            ("6.0000000000000000000000000000", "2"),
            ("1", "85070591730234615865843651857942052864"),
            ("1", "85070591730234615865843651857942052863"),
            (
                "12345678901234567890",
                "170141183460469231731687303715884105727",
            ),
        ] {
            check(&big(num), &big(den));
        }

        let mut state: u64 = 0xD1B5_4A32_D192_ED03;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        // A `Decimal` of up to 29 digits at any scale, as `to_bigdecimal`
        // hands it over; small integers (lot sizes) weighted in.
        let draw = |next: &mut dyn FnMut() -> u64, units: bool| {
            let digits = if units && next().is_multiple_of(2) {
                1 + next() % 4
            } else {
                1 + next() % 29
            };
            let mantissa = (u128::from(next()) << 64 | u128::from(next()))
                % 10u128.pow(u32::try_from(digits).expect("small"))
                % (1u128 << 96);
            let scale = if units && next().is_multiple_of(2) {
                0
            } else {
                next() % 29
            };
            let negative = next().is_multiple_of(4);
            let mantissa =
                i128::try_from(mantissa).expect("96 bits") * if negative { -1 } else { 1 };
            BigDecimal::new(BigInt::from(mantissa), i64::try_from(scale).expect("small"))
        };
        // 40 draws under Miri, 40,000 natively. Each draw is three 100-digit
        // `BigDecimal` divisions, and Miri's cost is per executed step: the
        // full sweep alone ran past the weekly job's 40-minute budget
        // (#3151; about 3 s natively). The table above plus 40 draws still
        // takes `quotient_to_decimal`'s paths through the transitive `unsafe`
        // (bigdecimal, num-bigint) Miri is there to check, and the full sweep
        // keeps its strength in the normal test suite. Shrunk rather than
        // skipped, as miri.yml asks of a slow lib test.
        let draws = if cfg!(miri) { 40 } else { 40_000u32 };
        for i in 0..draws {
            let lots = 1 + next() % 4;
            let mut num = BigDecimal::from(0);
            let mut den = BigDecimal::from(0);
            for _ in 0..lots {
                let units = draw(&mut next, true);
                let cost = draw(&mut next, false);
                num += &units * &cost;
                den += units;
            }
            if bigdecimal::num_traits::Zero::is_zero(&den) {
                continue;
            }
            check(&num, &den);
            // Exact: a multiple of the divisor, so `/` ends early.
            let q = draw(&mut next, i % 2 == 0);
            check(&(&den * &q), &den);
            // A divisor past the cut-over, which takes the general path.
            let wide = &den * BigDecimal::new(BigInt::from(10).pow(30), 0) + BigDecimal::from(7);
            check(&num, &wide);
        }
    }

    /// Why a divisor past 2^126 must take the general path: its quotient can
    /// hold a run of 9s long enough that `/`'s rounding at the 100th
    /// significant digit carries into the digit the parse rounds on, which
    /// the fast path's truncation never sees.
    ///
    /// Here the exact quotient is `0.1234567890123456789012345677`, then `4`,
    /// then seventy-five 9s: `/` rounds that up to `…77 5`, which the parse
    /// rounds to `…78`, where the truncated digits give `…77`. The random
    /// draws in `quotient_to_decimal_matches_bigdecimal` never build such a
    /// run, so they cannot tell the cut-over from none.
    #[test]
    fn test_quotient_to_decimal_sends_a_wide_divisor_with_a_run_of_nines_to_the_general_path() {
        use bigdecimal::BigDecimal;
        use bigdecimal::num_bigint::BigInt;
        // 10^110, held as an integer (scale 0) so its digits, not its
        // exponent, are wide: 366 bits.
        let den = BigDecimal::new(BigInt::from(10).pow(110), 0);
        // `0.…775` less 10^-104, over `den`.
        let head = BigInt::from_str("12345678901234567890123456775").expect("literal");
        let num = BigDecimal::new(head * BigInt::from(10).pow(81) - BigInt::from(10).pow(6), 0);
        let expected = Decimal::from_str("0.1234567890123456789012345678").expect("literal");
        let reference = Decimal::from_str(&(num.clone() / den.clone()).to_plain_string()).ok();
        assert_eq!(reference, Some(expected), "`/` rounds the run of 9s up");
        let got = quotient_to_decimal(&num, &den).expect("fits");
        assert_eq!(
            (got.mantissa(), got.scale()),
            (expected.mantissa(), expected.scale())
        );
    }
    use rust_decimal_macros::dec;
    use std::str::FromStr;

    /// The exact shape `rust_decimal` gets wrong: a zero operand's scale is
    /// dropped. Both orders, since its zero shortcut applies to either side.
    ///
    /// Asserts on `to_string()`, NOT on `Decimal` equality. `==` compares
    /// value and ignores scale — `dec!(1) == dec!(1.00)` — so an
    /// `assert_eq!(add_python_scale(..), dec!(1.00))` here would pass against
    /// a plain `a + b` and pin nothing. That is exactly what this test looked
    /// like when Copilot caught it on #2046; the rendered form is the whole
    /// subject of the divergence, so it is what gets asserted.
    #[test]
    fn a_zero_operand_keeps_its_scale() {
        assert_eq!(add_python_scale(dec!(0.00), dec!(1)).to_string(), "1.00");
        assert_eq!(add_python_scale(dec!(1), dec!(0.00)).to_string(), "1.00");
        assert_eq!(sub_python_scale(dec!(0.00), dec!(1)).to_string(), "-1.00");
        assert_eq!(sub_python_scale(dec!(1), dec!(0.00)).to_string(), "1.00");
    }

    /// The trap the test above avoids, pinned so it cannot silently return:
    /// `Decimal`'s `==` cannot see a scale difference, and the raw operator
    /// really does drop it.
    #[test]
    fn decimal_equality_cannot_see_the_bug_but_rendering_can() {
        assert_eq!(dec!(1), dec!(1.00), "== ignores scale");
        assert_eq!((dec!(0.00) + dec!(1)).to_string(), "1", "the bug itself");
        assert_eq!(add_python_scale(dec!(0.00), dec!(1)).to_string(), "1.00");
    }

    /// Ordinary operands already behaved; the fix must not disturb them.
    #[test]
    fn non_zero_operands_are_unchanged() {
        for (a, b, want) in [
            (dec!(2.00), dec!(1), "3.00"),
            (dec!(1), dec!(2.00), "3.00"),
            (dec!(2.50), dec!(2.50), "5.00"),
            (dec!(111.11), dec!(-111.11), "0.00"),
            (dec!(1), dec!(2), "3"),
        ] {
            assert_eq!(add_python_scale(a, b).to_string(), want, "{a} + {b}");
        }
    }

    /// Padding is upward only — a result that already carries more scale than
    /// either operand (impossible for `+`, but the guard is what makes that
    /// true) keeps it, and no significant digit is ever dropped.
    #[test]
    fn never_truncates() {
        assert_eq!(add_python_scale(dec!(0.5), dec!(0.25)).to_string(), "0.75");
        assert_eq!(
            add_python_scale(dec!(0), dec!(1.2345)).to_string(),
            "1.2345"
        );
    }

    /// The running-total shape from the compat corpus: passing through zero
    /// mid-accumulation must not reset the scale for the terms that follow.
    #[test]
    fn accumulating_through_zero_keeps_the_widest_scale() {
        let terms = [
            dec!(-1),
            dec!(1),
            dec!(-111.11),
            dec!(111.11),
            dec!(-2),
            dec!(2),
        ];

        let mut python_like = Decimal::ZERO;
        let mut naive = Decimal::ZERO;
        for t in terms {
            python_like = add_python_scale(python_like, t);
            naive += t;
        }

        assert_eq!(python_like.to_string(), "0.00");
        assert_eq!(naive.to_string(), "0", "pins the pre-fix behavior");
    }

    /// Division scale, against Python `decimal`'s answers verbatim.
    ///
    /// Every expectation below was produced by running the case through
    /// `CPython`'s `decimal` (3.13) rather than reasoned out — the ideal-exponent
    /// rule is easy to state and easy to get subtly wrong, and a table of
    /// hand-derived expectations would just encode the same misreading twice.
    ///
    /// Asserts on `to_string()`: `Decimal`'s `==` ignores scale, which is the
    /// entire subject here.
    #[test]
    fn division_matches_python_decimal_scale() {
        // (dividend, divisor, python's rendering)
        let cases = [
            // Zero dividend — `rust_decimal` drops the scale (gives `0`).
            ("0.00", "4", "0.00"),
            ("0.000", "3", "0.000"),
            ("0.0", "7", "0.0"),
            ("0.00", "2.0", "0.0"),
            ("0.00", "1", "0.00"),
            ("-0.00", "3", "0.00"), // see the sign note below
            // Zero with no scale to keep.
            ("0", "4", "0"),
            // Exact quotients — `rust_decimal` OVER-pads `7 / 2` to `3.50`.
            ("7", "2", "3.5"),
            ("5", "4", "1.25"),
            ("1.0", "2.00", "0.5"),
            // Exact quotients both already agree on.
            ("1.00", "2", "0.50"),
            ("3.00", "3", "1.00"),
            ("1.000", "8", "0.125"),
            ("10.00", "4", "2.50"),
            ("2.50", "5", "0.50"),
            ("100.00", "8", "12.50"),
            ("12.345", "5", "2.469"),
            // Inexact: no trailing zeros to strip, scale far past the ideal,
            // so the rule leaves `rust_decimal`'s result alone.
            ("1", "3", "0.3333333333333333333333333333"),
        ];

        for (a, b, want) in cases {
            let a = Decimal::from_str(a).expect("dividend parses");
            let b = Decimal::from_str(b).expect("divisor parses");
            let got = checked_div_python_scale(a, b).expect("no overflow");
            assert_eq!(got.to_string(), want, "{a} / {b}");
        }
    }

    /// `from_str` drops a literal minus on zero, but the TYPE can hold a
    /// signed zero — the two are different things, and #2049 conflated them.
    ///
    /// That commit asserted "the type has no signed zero" from this same
    /// `from_str` evidence. It does: `-dec!(0.00)` renders `-0.00`, which is
    /// exactly the value the parser used to archive for a `-0.00` literal.
    /// The narrower true statement is pinned here instead, since the division
    /// table above depends on it: a `-0.00` DIVIDEND reaching
    /// `checked_div_python_scale` via `from_str` is already unsigned, so the
    /// `-0.00` Python would print is unreachable by that route.
    #[test]
    fn from_str_drops_the_sign_on_zero_though_the_type_can_carry_one() {
        let parsed = Decimal::from_str("-0.00").expect("parses");
        assert_eq!(parsed.to_string(), "0.00", "from_str drops it");
        assert!(!parsed.is_sign_negative());

        // ...but the type carries one when constructed by negation.
        assert_eq!((-Decimal::from_str("0.00").unwrap()).to_string(), "-0.00");

        assert_eq!(
            checked_div_python_scale(parsed, Decimal::from(3))
                .expect("no overflow")
                .to_string(),
            "0.00",
        );
    }

    /// Divide-by-zero is `None`, not a panic — BQL renders it NULL.
    #[test]
    fn division_by_zero_is_none() {
        assert_eq!(
            checked_div_python_scale(dec!(1.00), Decimal::ZERO),
            None,
            "div-by-zero must not panic",
        );
    }

    /// Negating a zero must yield a POSITIVE zero, as Python does.
    ///
    /// `rust_decimal`'s `Neg` flips the sign bit unconditionally, so a bare
    /// `-dec!(0.00)` renders `-0.00`. beancount loads a ledger posting written
    /// `-0.00 CNY` as `Decimal('0.00')` and bean-query prints `0.00`, so the
    /// signed zero was ours alone.
    ///
    /// Asserts on `to_string()` — `==` cannot see a sign on zero any more than
    /// it can see scale (`dec!(0.00) == -dec!(0.00)`), so a value-level
    /// assertion would pass against the bug.
    #[test]
    fn negating_a_zero_gives_an_unsigned_zero() {
        assert_eq!((-dec!(0.00)).to_string(), "-0.00", "the bug itself");
        assert_eq!(negate_python(dec!(0.00)).to_string(), "0.00");
        assert_eq!(negate_python(-dec!(0.00)).to_string(), "0.00");
        // Scale survives — `normalize()` would have flattened it to `0`.
        assert_eq!(negate_python(dec!(0.0000)).to_string(), "0.0000");
        // Non-zero negation is untouched.
        assert_eq!(negate_python(dec!(1.25)).to_string(), "-1.25");
        assert_eq!(negate_python(dec!(-1.25)).to_string(), "1.25");
    }

    /// Rounding a small negative to zero must KEEP the sign, as Python's
    /// `quantize` does — the opposite direction from the negation rule above,
    /// which is why one fix could not serve both.
    ///
    /// Expectations taken from `CPython`: `Decimal("-0.00495").quantize(
    /// Decimal("0.01"))` is `-0.00`. bean-query renders `-0.00 USD` for such a
    /// position; rledger rendered `0.00 USD`, which reads as an exactly flat
    /// balance when it is not.
    #[test]
    fn rounding_a_small_negative_to_zero_keeps_the_sign() {
        assert_eq!(dec!(-0.00495).round_dp(2).to_string(), "0.00", "the bug");

        for (value, dp, want) in [
            (dec!(-0.00495), 2, "-0.00"),
            (dec!(-0.004), 2, "-0.00"),
            (dec!(-0.0000001), 2, "-0.00"),
            (dec!(0.00495), 2, "0.00"),
            (dec!(-1.004), 2, "-1.00"),
            (dec!(-0.00495), 5, "-0.00495"),
            (dec!(1), 2, "1.00"),
        ] {
            assert_eq!(
                round_dp_python(value, dp).to_string(),
                want,
                "{value} at {dp}dp",
            );
        }
    }

    /// The checked variants exist so BQL can map a value-range overflow to
    /// NULL instead of panicking (`rust_decimal` panics on raw `+`). That
    /// path had no test — the one behavior the checked form is FOR.
    #[test]
    fn checked_variants_return_none_on_overflow() {
        assert_eq!(checked_add_python_scale(Decimal::MAX, Decimal::MAX), None);
        assert_eq!(checked_sub_python_scale(Decimal::MIN, Decimal::MAX), None);

        // And still compute the ordinary case, with the scale rule applied.
        assert_eq!(
            checked_add_python_scale(dec!(0.00), dec!(1))
                .expect("no overflow")
                .to_string(),
            "1.00"
        );
        assert_eq!(
            checked_sub_python_scale(dec!(1), dec!(0.00))
                .expect("no overflow")
                .to_string(),
            "1.00"
        );
    }

    /// The rescale step must never corrupt a value it cannot widen.
    ///
    /// A sum near `Decimal::MAX` has no room for extra fractional digits, so
    /// the requested scale is unreachable. `Decimal::rescale` is documented
    /// to leave the value alone in that case rather than truncating, and this
    /// pins that we depend on it: if it ever became saturating or truncating,
    /// the failure mode is a silently WRONG money value rather than a panic
    /// or an error, which nothing else here would catch.
    ///
    /// Verified against the real type rather than assumed — `MAX.rescale(2)`
    /// is a no-op returning `79228162514264337593543950335`.
    #[test]
    fn rescale_beyond_capacity_preserves_the_value() {
        let near_max = Decimal::MAX - Decimal::ONE;
        let sum = add_python_scale(near_max, dec!(0.00));

        assert_eq!(
            sum, near_max,
            "a value too large to carry the target scale must keep its VALUE",
        );
        assert_eq!(sum.to_string(), near_max.to_string());
    }

    /// #2404: the exact sum does not depend on the order of its operands,
    /// where a fold of `checked_add_python_scale` does.
    #[test]
    fn exact_sum_is_order_independent_where_the_fold_is_not() {
        let near_max = Decimal::MAX - dec!(10653859.85);
        let slot_order = [near_max, Decimal::MAX, -Decimal::MAX];
        let fold = |values: &[Decimal]| {
            values
                .iter()
                .try_fold(Decimal::ZERO, |acc, v| checked_add_python_scale(acc, *v))
        };
        // Precondition: the fold fails in slot order and succeeds in another,
        // so this pins the order dependence and not a total out of range.
        assert_eq!(fold(&slot_order), None, "the first partial sum overflows");
        assert_eq!(
            fold(&[Decimal::MAX, -Decimal::MAX, near_max]),
            Some(near_max),
            "the same values fold fine in another order"
        );

        assert_eq!(checked_exact_sum_python_scale(slot_order), Some(near_max));
        assert_eq!(
            checked_exact_sum_python_scale([-Decimal::MAX, near_max, Decimal::MAX]),
            Some(near_max)
        );
    }

    /// Only a TOTAL out of range is refused.
    #[test]
    fn exact_sum_refuses_only_an_out_of_range_total() {
        assert_eq!(
            checked_exact_sum_python_scale([Decimal::MAX, dec!(1)]),
            None
        );
        assert_eq!(
            checked_exact_sum_python_scale([Decimal::MIN, dec!(-1)]),
            None
        );
        assert_eq!(
            checked_exact_sum_python_scale([Decimal::MAX, dec!(1), dec!(-1)]),
            Some(Decimal::MAX),
            "a partial sum past MAX is not a total past MAX"
        );
        assert_eq!(
            checked_exact_sum_python_scale(std::iter::empty()),
            Some(Decimal::ZERO)
        );
    }

    /// A zero product carries Python's summed scale (`checked_mul` gives a
    /// bare `0`), unsigned; a nonzero one is `checked_mul`'s. Python 3 /
    /// beancount 3.2.3: `0.000 * 1.10` is `0.00000`, `0 * 1.00` is `0.00`,
    /// `1.10 * 1.10` is `1.2100`.
    #[test]
    fn test_checked_mul_python_scale() {
        let mul = |a: Decimal, b: Decimal| checked_mul_python_scale(a, b).map(|d| d.to_string());
        assert_eq!(mul(dec!(0.000), dec!(1.10)).as_deref(), Some("0.00000"));
        assert_eq!(mul(dec!(1.10), dec!(0.000)).as_deref(), Some("0.00000"));
        assert_eq!(mul(dec!(0), dec!(1.00)).as_deref(), Some("0.00"));
        assert_eq!(mul(dec!(1.10), dec!(1.10)).as_deref(), Some("1.2100"));
        assert_eq!(mul(dec!(-1.5), dec!(2)).as_deref(), Some("-3.0"));
        // Unsigned, the crate's rule for zero (Python writes `-0.00`).
        assert_eq!(mul(dec!(-0.00), dec!(1)).as_deref(), Some("0.00"));
        assert_eq!(mul(dec!(0), dec!(-1)).as_deref(), Some("0"));
        // Python's `0E-30` has no `Decimal`: capped at 28 places.
        let tiny = Decimal::new(0, 15);
        assert_eq!(
            checked_mul_python_scale(tiny, tiny).map(|d| d.scale()),
            Some(Decimal::MAX_SCALE)
        );
        assert_eq!(checked_mul_python_scale(Decimal::MAX, dec!(2)), None);
    }

    /// Padded up to the scale asked for, as far as the mantissa allows, and
    /// rounded once when the value itself needs more digits than it holds.
    #[test]
    fn test_decimal_from_big_python_scale_pads_as_far_as_it_fits() {
        let big = |s: &str| s.parse::<bigdecimal::BigDecimal>().unwrap();
        let at =
            |s: &str, scale| decimal_from_big_python_scale(&big(s), scale).map(|d| d.to_string());
        // Padded with trailing zeros, the value unchanged.
        assert_eq!(
            at("1E-26", 27).as_deref(),
            Some("0.000000000000000000000000010")
        );
        assert_eq!(at("1.50", 1).as_deref(), Some("1.50"), "never narrowed");
        // `-900.31` at 27 places needs 30 digits: the widest scale that fits.
        assert_eq!(
            at("-900.31", 27).as_deref(),
            Some("-900.3100000000000000000000000")
        );
        // 30 significant digits: rounded once, to what a `Decimal` holds.
        assert_eq!(
            at("312.966666666666666666666666663", 27).as_deref(),
            Some("312.96666666666666666666666666")
        );
        assert_eq!(at("1E+30", 0), None, "past Decimal::MAX");
        // Never past 28 places: `rescale` would pad `1E-27` to 31, a
        // `Decimal` whose `Display` panics.
        assert_eq!(
            at("1E-27", 31).as_deref(),
            Some("0.0000000000000000000000000010")
        );
    }

    /// Where the fold succeeds, the exact sum agrees with it, value AND scale,
    /// so escalating changes nothing but whether an answer exists. Scale is
    /// compared through `to_string`, since `==` ignores it.
    #[test]
    fn exact_sum_agrees_with_the_fold_value_and_scale() {
        for values in [
            vec![dec!(2.00), dec!(-2.00), dec!(1)],
            vec![dec!(1.00), dec!(-1)],
            vec![dec!(0.1), dec!(0.20), dec!(-0.3)],
            vec![dec!(123456.789), dec!(-0.000001), dec!(42)],
            vec![Decimal::MAX, -Decimal::MAX, dec!(0.5)],
        ] {
            let fold = values
                .iter()
                .try_fold(Decimal::ZERO, |acc, v| checked_add_python_scale(acc, *v))
                .expect("fixture folds");
            let exact = checked_exact_sum_python_scale(values.iter().copied()).expect("fits");
            assert_eq!(exact.to_string(), fold.to_string(), "{values:?}");
        }
    }

    #[test]
    fn half_unit_in_last_place_is_half_the_last_digit_written() {
        use super::half_unit_in_last_place as half;
        let d = |s: &str| s.parse::<Decimal>().unwrap();
        assert_eq!(half(d("106.67")), d("0.005"));
        assert_eq!(half(d("110")), d("0.5"));
        // 28 places: one unit in the 28th, not zero (#2398).
        let at_limit = d("1") / d("3");
        assert_eq!(at_limit.scale(), 28);
        assert_eq!(half(at_limit), Decimal::new(1, 28));
    }

    #[test]
    fn a_written_number_that_fills_decimal_is_held_to_the_place_before_its_last() {
        use super::written_allowance;
        let d = |s: &str| s.parse::<Decimal>().unwrap();
        // Typed: half a unit in the last place written.
        assert_eq!(written_allowance(d("106.67")), d("0.005"));
        // Computed, 29 digits at scale 26: one unit at scale 25.
        let computed = d("1600") / d("15");
        assert_eq!(computed.scale(), 26);
        assert_eq!(written_allowance(computed), Decimal::new(1, 25));
    }
}
