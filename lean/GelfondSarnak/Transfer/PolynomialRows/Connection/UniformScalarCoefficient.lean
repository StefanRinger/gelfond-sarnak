module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.RationalScalarCount

@[expose] public section

section UniformScalarCoefficientScope

/-! # The uniform multibase scalar coefficient range

The fixed positive lower bound is chosen before the scale threshold.
The actual leading coefficient may then vary throughout the exact
multibase range used in the coefficient-uniform polynomial theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Filter Parameters TestGeometry

/-- Paper: b:glob-coefficient-uniformity. The clearing reserve and
the additional leading-coefficient reserve fit inside the original
multibase scalar decay margin. -/
theorem multibase_uniform_scalar_exponent_margin {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) :
    testOmega degree lambda separation ^ 3 + testOmega degree lambda separation ^ 4 / 100 <
      testAlpha degree lambda / 2 := by
  have ho := testOmega_bounds hdegree hlambda hlambda1 hsep
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have hsmall := multibaseOmega_degree_power_bound hdegree (by omega : 1 ≤ degree) hlambda hsep
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, one_mul] at hsmall
  have hcube : testOmega degree lambda separation ^ 3 ≤ testOmega degree lambda separation := by
    have hh := pow_le_one₀ ho.1.le ho.2.2.2.2 (n := 2)
    nlinarith [mul_le_mul_of_nonneg_right hh ho.1.le]
  have hfour : testOmega degree lambda separation ^ 4 ≤ testOmega degree lambda separation := by
    have hh := pow_le_one₀ ho.1.le ho.2.2.2.2 (n := 3)
    nlinarith [mul_le_mul_of_nonneg_right hh ho.1.le]
  linarith

/-- Paper: b:glob-coefficient-uniformity, b:mb-slopeleading,
b:mb-slopedifference. One threshold works for all later leading
coefficients above a fixed positive lower bound and below the original
multibase cap `N^(omega^4/100)`. The numerator, return denominator and
positive clearing factor retain their actual values. -/
theorem eventually_uniform_multibase_rational_scalar_coefficient {degree : ℕ}
    (hdegree : 2 ≤ degree) {lambda separation leadingLower : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega degree lambda separation ^ 4 / 100) →
      ∀ (z : ℤ) (R clearing : ℕ),
      z ≠ 0 → 1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      1 ≤ clearing → (clearing : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 3) →
      |(z : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2)) →
      N ^ (-1 : ℝ) ≤ |(z : ℝ) / R * clearing * leading| ∧
      |(z : ℝ) / R * clearing * leading| ≤ N ^ (-(2 * testAlpha degree lambda)) := by
  let alpha := testAlpha degree lambda
  let omega := testOmega degree lambda separation
  have hmargin : -(5 * alpha / 2) + omega ^ 3 + omega ^ 4 / 100 < -(2 * alpha) := by
    have hh := multibase_uniform_scalar_exponent_margin hdegree hlambda hlambda1 hsep
    change omega ^ 3 + omega ^ 4 / 100 < alpha / 2 at hh
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 2 hmargin,
    eventually_multibase_rational_scalar_coefficient hdegree hlambda hlambda1 hsep hleadingLower]
      with N hN hupper hcoefficient
  intro leading hleadingBound hleadingCap z R clearing hz hR hRheight hb hbheight hnumheight
  have hleading : 0 < leading := hleadingLower.trans_le hleadingBound
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  constructor
  · have hlo := (hcoefficient z R clearing hz hR hRheight hb hbheight hnumheight).1
    apply hlo.trans
    simpa only [abs_mul, abs_of_pos hleadingLower, abs_of_pos hleading] using
      mul_le_mul_of_nonneg_left hleadingBound (abs_nonneg ((z : ℝ) / R * clearing))
  · calc
      _ = |(z : ℝ) / R| * clearing * leading := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ clearing from Nat.cast_nonneg clearing),
          abs_of_pos hleading]
      _ ≤ (2 * N ^ (-(5 * alpha / 2))) * N ^ (omega ^ 3) * N ^ (omega ^ 4 / 100) :=
        mul_le_mul
          (mul_le_mul hnumheight hbheight (Nat.cast_nonneg clearing) (by positivity))
          hleadingCap hleading.le (by positivity)
      _ = 2 * N ^ (-(5 * alpha / 2) + omega ^ 3 + omega ^ 4 / 100) := by
        rw [Real.rpow_add hNpos, Real.rpow_add hNpos]
        ring
      _ ≤ _ := hupper

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end UniformScalarCoefficientScope
