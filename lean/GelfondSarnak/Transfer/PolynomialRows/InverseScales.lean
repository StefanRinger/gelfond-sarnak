module

public import GelfondSarnak.Transfer.PolynomialRows.Survivors
public import GelfondSarnak.Parameters.StepScales

@[expose] public section

/-! The inverse theorem's numerical hypotheses at the polynomial row-selection scales. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-rows. The original bad-test frequency exponent. -/
def rowDensityExponent (degree B : ℕ) : ℕ := 2 * B * weightF degree B + 20 * weightG degree B

/-- Paper: b:sp-rows. The one-removal denominator and coefficient exponent. -/
def rowHeightExponent (degree B : ℕ) : ℕ :=
  inverseExponent degree * rowDensityExponent degree B + weightF degree B + 1

/-- The exact paper one-removal exponent leaves its full unit margin. -/
theorem rowHeightExponent_margin (degree B : ℕ) :
    rowDensityExponent degree B * inverseExponent degree + weightF degree B <
      rowHeightExponent degree B := by
  unfold rowHeightExponent
  rw [Nat.mul_comm (inverseExponent degree)]
  omega

/-- The original density is exactly the negative power of the local scale. -/
theorem row_density_scale {Y : ℝ} (hY : 0 ≤ Y) (zeta K : ℝ) :
    (Y ^ zeta) ^ (-K) = Y ^ (-zeta * K) := by
  rw [← Real.rpow_mul hY]
  congr 1
  ring

/-- The inverse multiplier has the exact exponent at one polynomial scale. -/
theorem row_inverse_scale {Y : ℝ} (hY : 0 < Y) (zeta K : ℝ) (degree : ℕ) :
    ((Y ^ (-zeta * K)) ^ inverseExponent degree)⁻¹ =
      Y ^ (zeta * K * inverseExponent degree) := by
  rw [rpow_nat_power hY.le]
  have he : -zeta * K * (inverseExponent degree : ℝ) =
      -(zeta * K * inverseExponent degree) := by ring
  rw [he, Real.rpow_neg hY.le, inv_inv]

/-- Paper: b:sp-rows.
The actual density, tolerance, integer cutoff, height, and fresh-error powers
satisfy every inverse hypothesis once the paper's elementary exponent margins
hold. The coefficient error exponent is exactly `-0.99 tau`. -/
theorem eventually_one_row_inverse_scale (degree : ℕ)
    {zeta tau K₁ F K : ℝ} (hzeta : 0 < zeta) (htau : 0 < tau)
    (htauSmall : tau ≤ 1) (hK₁ : 0 < K₁) (hF : 0 ≤ F)
    (hK : K₁ * inverseExponent degree + F ≤ K)
    (hsmall : zeta * K₁ * inverseExponent degree ≤ tau / 100) :
    ∀ᶠ Y : ℝ in atTop,
      0 < Y ^ (-zeta * K₁) ∧ Y ^ (-zeta * K₁) ≤ 1 / 8 ∧
      ((Y ^ (-zeta * K₁)) ^ inverseExponent degree)⁻¹ ≤ Y ∧
      0 ≤ Y ^ (-tau) ∧ Y ^ (-tau) ≤ (Y ^ (-zeta * K₁)) ^ inverseExponent degree ∧
      1 ≤ Y ^ (zeta * K) ∧ 0 ≤ Y ^ (-(99 / 100) * tau) ∧
      ((Y ^ (-zeta * K₁)) ^ inverseExponent degree)⁻¹ * (⌊Y ^ (zeta * F)⌋₊ : ℝ) ≤
        Y ^ (zeta * K) ∧
      Y ^ (-tau) * ((Y ^ (-zeta * K₁)) ^ inverseExponent degree)⁻¹ ≤
        Y ^ (-(99 / 100) * tau) := by
  have hpositive : 0 < zeta * K₁ := mul_pos hzeta hK₁
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_rpow_neg_le hpositive (by norm_num : (0 : ℝ) < 1 / 8)] with Y hY hsmallDensity
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hE : (0 : ℝ) ≤ inverseExponent degree := Nat.cast_nonneg _
  have hKnonneg : 0 ≤ K := (add_nonneg (mul_nonneg hK₁.le hE) hF).trans hK
  refine ⟨Real.rpow_pos_of_pos hYpos _, ?_, ?_, Real.rpow_nonneg hYpos.le _, ?_,
    Real.one_le_rpow hY (mul_nonneg hzeta.le hKnonneg), Real.rpow_nonneg hYpos.le _, ?_, ?_⟩
  · simpa only [neg_mul] using hsmallDensity
  · rw [row_inverse_scale hYpos]
    calc
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one Y
  · rw [rpow_nat_power hYpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hY
    nlinarith
  · rw [row_inverse_scale hYpos]
    calc
      _ ≤ Y ^ (zeta * K₁ * inverseExponent degree) * Y ^ (zeta * F) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
          (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (zeta * K₁ * inverseExponent degree + zeta * F) := (Real.rpow_add hYpos _ _).symm
      _ ≤ Y ^ (zeta * K) := Real.rpow_le_rpow_of_exponent_le hY (by nlinarith)
  · rw [row_inverse_scale hYpos, ← Real.rpow_add hYpos]
    apply Real.rpow_le_rpow_of_exponent_le hY
    linarith

end
end GelfondSarnak.Transfer.PolynomialRows
