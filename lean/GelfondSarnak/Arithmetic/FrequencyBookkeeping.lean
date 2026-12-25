import GelfondSarnak.Arithmetic.TransferInterface

/-! Uniform numerical bookkeeping of the digital defect through weight transfer. -/
set_option autoImplicit false
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The frequency-sensitive saving used before the residue frequencies are fixed. -/
def frequencySaving (X c D : ℝ) : ℝ := Real.exp (-c * D ^ 2 * Real.log X)

/-- The quadratic frequency exponent never exceeds one quarter after the stated normalization. -/
theorem frequency_exponent_le_quarter {c D : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hD : 0 ≤ D) (hDhalf : D ≤ 1 / 2) : c * D ^ 2 ≤ 1 / 4 := by
  have hsq : D ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
  exact (mul_le_mul_of_nonneg_right hc1 (sq_nonneg D)).trans (by simpa using hsq)

/-- Paper: b:glob-frequency-bookkeeping.
The normalized defect saving satisfies exactly the input range of the common
weight transfer, uniformly even as the defect tends to zero. -/
theorem frequencySaving_bounds {X c D : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hD : 0 ≤ D) (hDhalf : D ≤ 1 / 2) :
    X ^ (-1 / 4 : ℝ) ≤ frequencySaving X c D ∧ frequencySaving X c D ≤ 1 := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hquarter := frequency_exponent_le_quarter hc hc1 hD hDhalf
  constructor
  · rw [Real.rpow_def_of_pos (by linarith : 0 < X), frequencySaving]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hquarter hlog]
  · unfold frequencySaving
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg (mul_nonneg hc (sq_nonneg D)) hlog
    nlinarith

/-- The same saving can be written as a real power without introducing a defect-dependent constant.
-/
theorem frequencySaving_eq_rpow {X : ℝ} (hX : 0 < X) (c D : ℝ) :
    frequencySaving X c D = X ^ (-c * D ^ 2) := by
  rw [frequencySaving, Real.rpow_def_of_pos hX]
  congr 1
  ring

/-- Paper: b:glob-frequency-bookkeeping.
The dyadic power exponent has the uniform positive margin asserted in the paper. -/
theorem frequency_summation_exponent {c D : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hD : 0 ≤ D) (hDhalf : D ≤ 1 / 2) : 3 / 4 ≤ 1 - c * D ^ 2 := by
  have := frequency_exponent_le_quarter hc hc1 hD hDhalf
  linarith

end
end Arithmetic
end GelfondSarnak
