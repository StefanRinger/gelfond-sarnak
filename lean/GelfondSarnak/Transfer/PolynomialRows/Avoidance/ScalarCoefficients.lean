module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ConstantRows

@[expose] public section

/-! Rational denominators and the actual positive cleared multiplier give
both sides of the scalar monomial coefficient range. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters

/-- A nonzero rational numerator has the exact reciprocal-denominator
lower bound, without a lower bound assumed for the real coefficient. -/
theorem nonzero_rational_abs_lower {z : ℤ} (hz : z ≠ 0) {R : ℕ} (hR : 1 ≤ R) :
    (R : ℝ)⁻¹ ≤ |(z : ℝ) / R| := by
  have hzOne : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  rw [abs_div, abs_of_nonneg (show 0 ≤ (R : ℝ) by positivity)]
  simpa only [one_div] using div_le_div_of_nonneg_right hzOne (Nat.cast_nonneg R)

/-- Paper: b:sp-scalar, b:mb-slopeleading, b:mb-slopedifference.
The true rational numerator, denominator height, positive integer clearing
factor and fixed leading coefficient imply the complete monomial range.
The free exponents cover both the single-base and multibase scalar choices. -/
theorem eventually_rational_scalar_coefficient {leading denominatorPower decay clearingPower outputDecay : ℝ}
    (hleading : 0 < leading) (hdenominator : denominatorPower < 1)
    (hmargin : clearingPower - decay < -outputDecay) :
    ∀ᶠ N : ℝ in atTop, ∀ (z : ℤ) (R b : ℕ),
      z ≠ 0 → 1 ≤ R → (R : ℝ) ≤ N ^ denominatorPower →
      1 ≤ b → (b : ℝ) ≤ N ^ clearingPower →
      |(z : ℝ) / R| ≤ 2 * N ^ (-decay) →
      N ^ (-1 : ℝ) ≤ |(z : ℝ) / R * b * leading| ∧
      |(z : ℝ) / R * b * leading| ≤ N ^ (-outputDecay) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le leading⁻¹ (show (-1 : ℝ) < -denominatorPower by linarith),
    eventually_const_mul_rpow_le (2 * leading) hmargin] with N hN hlow hhigh
  intro z R b hz hR hRheight hb hbheight hsmall
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hbOne : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hleadNonneg := hleading.le
  have hlow' : N ^ (-1 : ℝ) ≤ N ^ (-denominatorPower) * leading := by
    calc
      _ = (leading⁻¹ * N ^ (-1 : ℝ)) * leading := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow hleadNonneg
  have hdenomLower : N ^ (-denominatorPower) ≤ (R : ℝ)⁻¹ := by
    rw [Real.rpow_neg hNpos.le]
    exact inv_anti₀ hRpos hRheight
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (b : ℝ) by positivity), abs_of_pos hleading]
  constructor
  · calc
      _ ≤ N ^ (-denominatorPower) * leading := hlow'
      _ ≤ ((R : ℝ)⁻¹) * leading := mul_le_mul_of_nonneg_right hdenomLower hleadNonneg
      _ ≤ |(z : ℝ) / R| * leading := mul_le_mul_of_nonneg_right
        (nonzero_rational_abs_lower hz hR) hleadNonneg
      _ ≤ |(z : ℝ) / R| * b * leading :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hbOne) hleadNonneg
  · calc
      _ ≤ (2 * N ^ (-decay)) * N ^ clearingPower * leading :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsmall hbheight (Nat.cast_nonneg b)
          (by positivity)) hleadNonneg
      _ = (2 * leading) * N ^ (clearingPower - decay) := by
        rw [show clearingPower - decay = -decay + clearingPower by ring, Real.rpow_add hNpos]
        ring
      _ ≤ _ := hhigh

/-- Paper: b:sp-scalar.
The exact powers in the single-base argument yield the advertised scalar
coefficient interval uniformly over every nonzero numerator and clearing
factor chosen after the original row selection. -/
theorem eventually_paper_scalar_coefficient {degree : ℕ} (hdegree : 1 ≤ degree)
    {leading : ℝ} (hleading : 0 < leading) :
    ∀ᶠ N : ℝ in atTop, ∀ (z : ℤ) (R b : ℕ),
      z ≠ 0 → 1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      1 ≤ b → (b : ℝ) ≤ N ^ (rowOmega degree ^ 3) →
      |(z : ℝ) / R| ≤ 2 * N ^ (-(2 / 25 : ℝ)) →
      N ^ (-1 : ℝ) ≤ |(z : ℝ) / R * b * leading| ∧
      |(z : ℝ) / R * b * leading| ≤ N ^ (-(7 / 100 : ℝ)) := by
  apply eventually_rational_scalar_coefficient hleading (by norm_num : (19 / 25 : ℝ) < 1)
  have hcube := (rowOmega_cube_le hdegree).trans (rowOmega_le_small hdegree)
  linarith

end
end GelfondSarnak.Transfer.PolynomialRows
