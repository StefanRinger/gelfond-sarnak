import GelfondSarnak.GRH.PolynomialRationalWeyl
import GelfondSarnak.GRH.PolynomialWindowChoice

/-!
# Numerical scale budgets for the higher Type-II kernel

The rational kernel has four different denominator and length terms.
Each is controlled from the original box ranges and the actual reduced
denominator range. The zero displacements keep their separate union cost.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-prime-minor-leading. The common higher
splitting exponent is positive in every positive degree. -/
theorem higher_typeII_beta_pos (degree : ℕ) (hdegree : 1 ≤ degree) :
    0 < higherTypeIBeta degree := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast (show 0 < degree by omega)
  unfold higherTypeIBeta
  positivity

/-- Paper: a:classical-prime-minor-leading. The common higher
splitting exponent never exceeds one. -/
theorem higher_typeII_beta_le_one (degree : ℕ) (hdegree : 1 ≤ degree) :
    higherTypeIBeta degree ≤ 1 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  unfold higherTypeIBeta
  apply (div_le_iff₀ (by positivity : 0 < 16 * (degree : ℝ) ^ 2)).mpr
  nlinarith

/-- Paper: a:classical-prime-minor-leading. The reciprocal cutoff
is smaller than the common box saving in the complete parameter range. -/
theorem higher_typeII_cutoff_inverse (degree : ℕ) (hdegree : 1 ≤ degree)
    (cutoff : ℝ) (hcutoff : 1 ≤ cutoff) :
    cutoff⁻¹ ≤ cutoff ^ (-higherTypeIBeta degree) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hcutoff
    (by linarith [higher_typeII_beta_le_one degree hdegree])

/-- Paper: a:classical-prime-minor-leading. Each original box
length pays its own reciprocal-width cost with the same exponent. -/
theorem higher_typeII_width_inverse (degree : ℕ) (cutoff width : ℝ)
    (hcutoff : 1 ≤ cutoff)
    (hwidth : cutoff ^ higherTypeIBeta degree / 2 ≤ width) :
    width⁻¹ ≤ 2 * cutoff ^ (-higherTypeIBeta degree) := by
  have hcutoffPositive : 0 < cutoff := by linarith
  calc
    width⁻¹ ≤ (cutoff ^ higherTypeIBeta degree / 2)⁻¹ :=
      inv_anti₀ (by positivity) hwidth
    _ = _ := by
      rw [Real.rpow_neg hcutoffPositive.le]
      field_simp

/-- Paper: a:classical-product-grid. The exact Type-II divisor
range times its geometric height is the original box product to degree
`s`, with no omitted short-box loss. -/
theorem higher_typeII_product_range_identity (degree : ℕ) (hdegree : 1 ≤ degree)
    (rows columns : ℝ) :
    (rows ^ degree * columns ^ (degree - 1)) * columns = (rows * columns) ^ degree := by
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hdegree, mul_pow]

/-- Paper: a:classical-product-grid. The actual divisor range is
at least the original row length when both original lengths are at least one. -/
theorem higher_typeII_product_range_lower (degree : ℕ) (hdegree : 1 ≤ degree)
    (rows columns : ℝ) (hrows : 1 ≤ rows) (hcolumns : 1 ≤ columns) :
    rows ≤ rows ^ degree * columns ^ (degree - 1) := by
  have hpower : rows ≤ rows ^ degree := by
    simpa only [pow_one] using pow_le_pow_right₀ hrows hdegree
  exact hpower.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hcolumns))

/-- Paper: a:classical-product-grid. The fourth rational-grid
term uses the original lower product bound and retains the factor `4^s`. -/
theorem higher_typeII_last_grid_term (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale cutoff denominator rows columns : ℝ)
    (hscale : 0 < scale) (hcutoff : 1 ≤ cutoff)
    (hdenominator : 0 ≤ denominator)
    (hdenominatorUpper : denominator ≤ 2 * scale ^ degree / cutoff)
    (hrows : 0 < rows) (hcolumns : 0 < columns)
    (hproduct : scale / 4 ≤ rows * columns) :
    denominator / ((rows ^ degree * columns ^ (degree - 1)) * columns) ≤
      (2 * (4 : ℝ) ^ degree) * cutoff ^ (-higherTypeIBeta degree) := by
  have hcutoffPositive : 0 < cutoff := by linarith
  have hpower := pow_le_pow_left₀ hscale.le
    (show scale ≤ 4 * (rows * columns) by linarith) degree
  rw [mul_pow] at hpower
  have hdenominatorProduct : denominator * cutoff ≤ 2 * scale ^ degree :=
    (le_div_iff₀ hcutoffPositive).mp hdenominatorUpper
  have hraw : denominator / ((rows * columns) ^ degree) ≤
      (2 * (4 : ℝ) ^ degree) * cutoff⁻¹ := by
    apply (div_le_iff₀ (pow_pos (mul_pos hrows hcolumns) degree)).mpr
    apply (mul_le_mul_iff_left₀ hcutoffPositive).mp
    calc
      denominator * cutoff ≤ 2 * scale ^ degree := hdenominatorProduct
      _ ≤ 2 * ((4 : ℝ) ^ degree * (rows * columns) ^ degree) :=
        mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ = _ := by field_simp [hcutoffPositive.ne'] <;> ring
  rw [higher_typeII_product_range_identity degree hdegree]
  exact hraw.trans (mul_le_mul_of_nonneg_left
    (higher_typeII_cutoff_inverse degree hdegree cutoff hcutoff) (by positivity))

/-- The explicit fixed-degree constant in the four-term rational grid. -/
def higherTypeIIGridScaleConstant (degree : ℕ) : ℝ :=
  3 * (degree.factorial : ℝ) ^ 2 + 2 + 2 * (4 : ℝ) ^ degree

/-- Paper: a:classical-product-grid. Every one of the four actual
rational Type-II grid terms has the required common saving. The given
denominator and both original box sizes remain in the statement. -/
theorem higher_typeII_fourterm_budget (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale cutoff denominator rows columns : ℝ)
    (hscale : 0 < scale) (hcutoff : 1 ≤ cutoff)
    (hdenominatorLower : cutoff ≤ denominator)
    (hdenominatorUpper : denominator ≤ 2 * scale ^ degree / cutoff)
    (hrows : 1 ≤ rows) (hcolumns : 1 ≤ columns)
    (hrowCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ rows)
    (hcolumnCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ columns)
    (hproduct : scale / 4 ≤ rows * columns) :
    (degree.factorial : ℝ) ^ 2 / denominator +
        (degree.factorial : ℝ) ^ 2 / columns +
        (rows ^ degree * columns ^ (degree - 1))⁻¹ +
        denominator / ((rows ^ degree * columns ^ (degree - 1)) * columns) ≤
      higherTypeIIGridScaleConstant degree * cutoff ^ (-higherTypeIBeta degree) := by
  have hcutoffPositive : 0 < cutoff := by linarith
  have hdenominatorPositive : 0 < denominator := hcutoffPositive.trans_le hdenominatorLower
  have hrowPositive : 0 < rows := by linarith
  have hcolumnPositive : 0 < columns := by linarith
  have hdenominatorInverse : denominator⁻¹ ≤ cutoff ^ (-higherTypeIBeta degree) :=
    (inv_anti₀ hcutoffPositive hdenominatorLower).trans
      (higher_typeII_cutoff_inverse degree hdegree cutoff hcutoff)
  have hcolumnInverse := higher_typeII_width_inverse degree cutoff columns hcutoff hcolumnCutoff
  have hrowInverse := higher_typeII_width_inverse degree cutoff rows hcutoff hrowCutoff
  have hrangeInverse : (rows ^ degree * columns ^ (degree - 1))⁻¹ ≤
      2 * cutoff ^ (-higherTypeIBeta degree) :=
    (inv_anti₀ hrowPositive
      (higher_typeII_product_range_lower degree hdegree rows columns hrows hcolumns)).trans hrowInverse
  have hfirst := mul_le_mul_of_nonneg_left hdenominatorInverse
    (sq_nonneg (degree.factorial : ℝ))
  have hsecond := mul_le_mul_of_nonneg_left hcolumnInverse
    (sq_nonneg (degree.factorial : ℝ))
  have hlast := higher_typeII_last_grid_term degree hdegree scale cutoff denominator rows columns
    hscale hcutoff hdenominatorPositive.le hdenominatorUpper hrowPositive hcolumnPositive hproduct
  unfold higherTypeIIGridScaleConstant
  simp only [div_eq_mul_inv] at hlast ⊢
  nlinarith [hfirst, hsecond, hrangeInverse, hlast]

/-- Paper: a:classical-prime-minor-leading. The genuine zero
displacements have the separate common saving with an explicit degree
constant; no conditioning removes those events from the average. -/
theorem higher_typeII_zero_budget (degree : ℕ) (hdegree : 1 ≤ degree)
    (cutoff rows columns : ℝ) (hcutoff : 1 ≤ cutoff)
    (hrowCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ rows)
    (hcolumnCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ columns) :
    (degree : ℝ) / rows + ((degree - 1 : ℕ) : ℝ) / columns ≤
      (4 * (degree : ℝ)) * cutoff ^ (-higherTypeIBeta degree) := by
  have hrowInverse := higher_typeII_width_inverse degree cutoff rows hcutoff hrowCutoff
  have hcolumnInverse := higher_typeII_width_inverse degree cutoff columns hcutoff hcolumnCutoff
  have hfirst := mul_le_mul_of_nonneg_left hrowInverse (Nat.cast_nonneg degree : (0 : ℝ) ≤ degree)
  have hsecond := mul_le_mul_of_nonneg_left hcolumnInverse
    (Nat.cast_nonneg (degree - 1) : (0 : ℝ) ≤ (degree - 1 : ℕ))
  have hsub : ((degree - 1 : ℕ) : ℝ) = (degree : ℝ) - 1 := by
    rw [Nat.cast_sub hdegree, Nat.cast_one]
  rw [hsub] at hsecond ⊢
  simp only [div_eq_mul_inv]
  nlinarith [hfirst, hsecond, Real.rpow_nonneg (by linarith : 0 ≤ cutoff) (-higherTypeIBeta degree)]

/-- Paper: a:classical-product-grid. A finite parameter below a
fixed degree power of the dyadic scale has a uniform logarithmic budget. -/
theorem higher_minor_log_at_scale (degree : ℕ) (scale parameter : ℝ)
    (hscale : 3 ≤ scale) (hparameter : 0 < parameter)
    (hupper : parameter ≤ (2 * scale) ^ degree) :
    1 + Real.log parameter ≤ ((degree : ℝ) + 1) * Real.log (2 * scale) := by
  have hlog := linear_minor_log_one_le hscale
  have hmono := Real.log_le_log hparameter hupper
  rw [Real.log_pow] at hmono
  nlinarith

end

end GelfondSarnak.GRH
