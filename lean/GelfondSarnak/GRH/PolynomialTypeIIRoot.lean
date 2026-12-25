import GelfondSarnak.GRH.PolynomialTypeIIBudget
import GelfondSarnak.GRH.Exponents
import GelfondSarnak.GRH.PolynomialSignedTypeII

/-!
# The printed higher Type-II root and coefficient normalization

The final differencing power is exactly `2^(2s-1)`. Taking this root
after the rational-grid square root gives twice the paper's stated
minor-arc saving, without reducing the range of either original box.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:classical-prime-minor-leading. The printed Type-II
differencing root and the preceding grid square root give exactly
twice the stated minor-arc exponent. -/
theorem higher_typeII_exponent_identity (degree : ℕ) (hdegree : 1 ≤ degree) :
    (2 * polynomialMinorExponent degree) * ((2 ^ (2 * degree - 1) : ℕ) : ℝ) =
      higherTypeIBeta degree / 2 := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast (show 0 < degree by omega)
  have hpower : (2 : ℝ) ^ (2 * degree + 1) = 4 * (2 : ℝ) ^ (2 * degree - 1) := by
    rw [show 2 * degree + 1 = (2 * degree - 1) + 2 by omega, pow_add]
    norm_num
    ring
  rw [polynomialMinorExponent_eq, hpower, Nat.cast_pow, Nat.cast_ofNat]
  unfold higherTypeIBeta
  field_simp [hd.ne', pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Paper: a:classical-prime-minor-leading. The actual `2^(2s-1)`
power of the target cutoff saving is exactly the pre-root saving. -/
theorem higher_typeII_cutoff_power (degree : ℕ) (hdegree : 1 ≤ degree)
    (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) :
    (cutoff ^ (-2 * polynomialMinorExponent degree)) ^ (2 ^ (2 * degree - 1)) =
      cutoff ^ (-higherTypeIBeta degree / 2) := by
  rw [← Real.rpow_mul_natCast hcutoff]
  congr 1
  nlinarith [higher_typeII_exponent_identity degree hdegree]

/-- Paper: a:classical-prime-minor-leading. The exact final
differencing root yields the common Type-II error with the printed
exponent and a fixed logarithmic loss. The constant is chosen before
all scales, box lengths, polynomial coefficients and arithmetic weights. -/
theorem higher_typeII_root_budget (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale cutoff constant value : ℝ) (hscale : 3 ≤ scale)
    (hcutoff : 1 ≤ cutoff) (hconstant : 1 ≤ constant) (hvalue : 0 ≤ value)
    (hpower : value ^ (2 ^ (2 * degree - 1)) ≤
      constant * Real.log (2 * scale) ^ (4 * degree ^ 2) *
        cutoff ^ (-higherTypeIBeta degree / 2)) :
    value ≤ constant * Real.log (2 * scale) ^ (4 * degree ^ 2) *
      cutoff ^ (-2 * polynomialMinorExponent degree) := by
  have hlog := linear_minor_log_one_le hscale
  have hbase : 1 ≤ constant * Real.log (2 * scale) ^ (4 * degree ^ 2) := by
    exact one_le_mul_of_one_le_of_one_le hconstant (one_le_pow₀ hlog)
  have hbasePower :
      constant * Real.log (2 * scale) ^ (4 * degree ^ 2) ≤
        (constant * Real.log (2 * scale) ^ (4 * degree ^ 2)) ^ (2 ^ (2 * degree - 1)) := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase
      (show 1 ≤ (2 : ℕ) ^ (2 * degree - 1) from one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2))
  apply (pow_le_pow_iff_left₀ hvalue (by positivity)
    (show 2 ^ (2 * degree - 1) ≠ 0 by positivity)).mp
  rw [mul_pow, higher_typeII_cutoff_power degree hdegree cutoff (by linarith)]
  exact hpower.trans (mul_le_mul_of_nonneg_right hbasePower (by positivity))

/-- Paper: a:classical-prime-minor-leading. Undoing the true
bilinear normalization keeps the arbitrary column squared norm. -/
theorem signed_bilinear_of_norm_bound (context : SignedDifferenceContext)
    (kernel : ℤ → ℤ → ℂ) (rowWeight columnWeight : ℤ → ℂ)
    (constant error : ℝ)
    (henergy : 0 < ∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2)
    (hbound : signedBilinearNorm context kernel rowWeight columnWeight ≤ constant * error) :
    ‖∑ row ∈ context.rows, ∑ column ∈ context.columns,
        rowWeight row * columnWeight column * kernel row column‖ ≤
      constant * (context.rows.card : ℝ) * Real.sqrt (context.columns.card : ℝ) * error *
        Real.sqrt (∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2) := by
  have hr : (0 : ℝ) < context.rows.card := by exact_mod_cast context.rowPositive
  have hc : (0 : ℝ) < context.columns.card := by exact_mod_cast context.columnPositive
  have hdenominator : 0 < (context.rows.card : ℝ) * Real.sqrt (context.columns.card : ℝ) *
      Real.sqrt (∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2) := by
    exact mul_pos (mul_pos hr (Real.sqrt_pos.mpr hc)) (Real.sqrt_pos.mpr henergy)
  have h := (div_le_iff₀ hdenominator).mp hbound
  convert h using 1 <;> ring

end

end GelfondSarnak.GRH
