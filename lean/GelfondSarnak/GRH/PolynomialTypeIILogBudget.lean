import GelfondSarnak.GRH.PolynomialTypeIIBudget

/-!
# Uniform logarithmic loss for the actual higher Type-II grid

Both logarithms are bounded at the original dyadic scale. The full
factorial multiplier and the exact four-term grid constant are retained.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-product-grid. The actual divisor range is
at most the degree power of the original upper box-product scale. -/
theorem higher_typeII_range_le_dyadic_power (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale rows columns : ℝ) (hrows : 0 ≤ rows) (hcolumns : 1 ≤ columns)
    (hproduct : rows * columns ≤ 2 * scale) :
    rows ^ degree * columns ^ (degree - 1) ≤ (2 * scale) ^ degree := by
  have hrange : 0 ≤ rows ^ degree * columns ^ (degree - 1) := by positivity
  calc
    _ ≤ (rows ^ degree * columns ^ (degree - 1)) * columns :=
      le_mul_of_one_le_right hrange hcolumns
    _ = (rows * columns) ^ degree := higher_typeII_product_range_identity degree hdegree rows columns
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hproduct degree

/-- Paper: a:classical-product-grid. The reduced denominator also
lies below the degree power of the original dyadic upper scale. -/
theorem higher_typeII_denominator_le_dyadic_power (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale cutoff denominator : ℝ) (hscale : 0 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hdenominator : denominator ≤ 2 * scale ^ degree / cutoff) :
    denominator ≤ (2 * scale) ^ degree := by
  have htwo : (2 : ℝ) ≤ 2 ^ degree := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdegree
  calc
    _ ≤ 2 * scale ^ degree / cutoff := hdenominator
    _ ≤ 2 * scale ^ degree := div_le_self (by positivity) hcutoff
    _ ≤ (2 : ℝ) ^ degree * scale ^ degree :=
      mul_le_mul_of_nonneg_right htwo (pow_nonneg hscale _)
    _ = _ := (mul_pow _ _ _).symm

/-- The complete fixed-degree rational-grid constant after both actual
logarithms have been bounded at the same original dyadic scale. -/
def higherTypeIIGridLogConstant (degree : ℕ) : ℝ :=
  24 * ((degree : ℝ) + 1) ^ ((2 * degree - 1) ^ 2) * higherTypeIIGridScaleConstant degree

/-- Paper: a:classical-product-grid. The explicit higher grid
constant is nonnegative in every degree. -/
theorem higherTypeIIGridLogConstant_nonneg (degree : ℕ) :
    0 ≤ higherTypeIIGridLogConstant degree := by
  unfold higherTypeIIGridLogConstant higherTypeIIGridScaleConstant
  positivity

/-- Paper: a:classical-product-grid. The actual Type-II rational
grid has a single dyadic logarithmic power and the required common
cutoff saving, uniformly in both original box lengths and the denominator. -/
theorem higher_typeII_rational_grid_budget (degree rowLength columnLength denominator : ℕ)
    (hdegree : 1 ≤ degree) (hrow : 1 ≤ rowLength) (hcolumn : 1 ≤ columnLength)
    (scale cutoff : ℝ) (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hdenominatorLower : cutoff ≤ (denominator : ℝ))
    (hdenominatorUpper : (denominator : ℝ) ≤ 2 * scale ^ degree / cutoff)
    (hrowCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ (rowLength : ℝ))
    (hcolumnCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ (columnLength : ℝ))
    (hproductLower : scale / 4 ≤ (rowLength : ℝ) * (columnLength : ℝ))
    (hproductUpper : (rowLength : ℝ) * (columnLength : ℝ) ≤ 2 * scale) :
    rationalProductGridBudget denominator (degree.factorial ^ 2)
        (rowLength ^ degree * columnLength ^ (degree - 1)) (2 * degree - 1) (columnLength : ℝ) ≤
      higherTypeIIGridLogConstant degree * Real.log (2 * scale) ^ ((2 * degree - 1) ^ 2) *
        cutoff ^ (-higherTypeIBeta degree) := by
  let range := rowLength ^ degree * columnLength ^ (degree - 1)
  let logarithm := Real.log (2 * scale)
  let power := (2 * degree - 1) ^ 2
  have hscalePositive : 0 < scale := by linarith
  have hcutoffPositive : 0 < cutoff := by linarith
  have hr : (1 : ℝ) ≤ rowLength := by exact_mod_cast hrow
  have hy : (1 : ℝ) ≤ columnLength := by exact_mod_cast hcolumn
  have hd : (1 : ℝ) ≤ denominator := hcutoff.trans hdenominatorLower
  have hrangeNat : 1 ≤ range := by
    exact one_le_mul (one_le_pow₀ hrow) (one_le_pow₀ hcolumn)
  have hrange : (1 : ℝ) ≤ range := by exact_mod_cast hrangeNat
  have hlog := linear_minor_log_one_le hscale
  change 1 ≤ logarithm at hlog
  have hrangeUpper : (range : ℝ) ≤ (2 * scale) ^ degree := by
    simpa only [range, Nat.cast_mul, Nat.cast_pow] using
      higher_typeII_range_le_dyadic_power degree hdegree scale
        (rowLength : ℝ) (columnLength : ℝ) (by linarith) hy hproductUpper
  have hdenominatorDyadic := higher_typeII_denominator_le_dyadic_power degree hdegree
    scale cutoff (denominator : ℝ) hscalePositive.le hcutoff hdenominatorUpper
  have hrangeLog := higher_minor_log_at_scale degree scale (range : ℝ)
    hscale (by linarith) hrangeUpper
  have hdenominatorLog := higher_minor_log_at_scale degree scale (denominator : ℝ)
    hscale (by linarith) hdenominatorDyadic
  have hrangeLogNonnegative : 0 ≤ Real.log (range : ℝ) := Real.log_nonneg hrange
  have hdenominatorLogNonnegative : 0 ≤ Real.log (denominator : ℝ) := Real.log_nonneg hd
  have hpower : 1 ≤ power := by
    dsimp only [power]
    have h : 1 ≤ 2 * degree - 1 := by omega
    exact one_le_pow₀ h
  have hlogs :
      (1 + Real.log (range : ℝ)) ^ (power - 1) * (1 + Real.log (denominator : ℝ)) ≤
        (((degree : ℝ) + 1) * logarithm) ^ power := by
    calc
      _ ≤ ((((degree : ℝ) + 1) * logarithm) ^ (power - 1)) *
          (((degree : ℝ) + 1) * logarithm) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hrangeLog _)
          hdenominatorLog (by linarith) (by positivity)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hpower]
  have hfour := higher_typeII_fourterm_budget degree hdegree scale cutoff (denominator : ℝ)
    (rowLength : ℝ) (columnLength : ℝ) hscalePositive hcutoff hdenominatorLower
    hdenominatorUpper hr hy hrowCutoff hcolumnCutoff hproductLower
  have hfour' : ((degree.factorial ^ 2 : ℕ) : ℝ) / (denominator : ℝ) +
      ((degree.factorial ^ 2 : ℕ) : ℝ) / (columnLength : ℝ) +
      (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * (columnLength : ℝ)) ≤
        higherTypeIIGridScaleConstant degree * cutoff ^ (-higherTypeIBeta degree) := by
    simpa only [range, Nat.cast_mul, Nat.cast_pow] using hfour
  change 24 * (1 + Real.log (range : ℝ)) ^ (power - 1) *
      (1 + Real.log (denominator : ℝ)) *
      (((degree.factorial ^ 2 : ℕ) : ℝ) / (denominator : ℝ) +
        ((degree.factorial ^ 2 : ℕ) : ℝ) / (columnLength : ℝ) +
        (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * (columnLength : ℝ))) ≤ _
  calc
    _ = (24 * ((1 + Real.log (range : ℝ)) ^ (power - 1) *
        (1 + Real.log (denominator : ℝ)))) *
      (((degree.factorial ^ 2 : ℕ) : ℝ) / (denominator : ℝ) +
        ((degree.factorial ^ 2 : ℕ) : ℝ) / (columnLength : ℝ) +
        (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * (columnLength : ℝ))) := by ring
    _ ≤ (24 * ((((degree : ℝ) + 1) * logarithm) ^ power)) *
        (higherTypeIIGridScaleConstant degree * cutoff ^ (-higherTypeIBeta degree)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogs (by norm_num)) hfour'
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow]
      unfold higherTypeIIGridLogConstant
      dsimp only [logarithm, power]
      ring

/-- Paper: a:classical-product-grid. Taking the square root of a
logarithmic power budget does not require a separate asymptotic lemma.
The displayed enlarged constant is fixed before the original scales. -/
theorem higher_minor_sqrt_power_budget (logarithm cutoff constant budget beta : ℝ)
    (logPower : ℕ) (hlogarithm : 1 ≤ logarithm) (hcutoff : 0 < cutoff)
    (hconstant : 0 ≤ constant)
    (hbudget : budget ≤ constant * logarithm ^ logPower * cutoff ^ (-beta)) :
    Real.sqrt budget ≤ (constant + 1) * logarithm ^ logPower * cutoff ^ (-beta / 2) := by
  let target := (constant + 1) * logarithm ^ logPower * cutoff ^ (-beta / 2)
  have htarget : 0 ≤ target := by dsimp only [target]; positivity
  have hconstantSquare : constant ≤ (constant + 1) ^ 2 := by nlinarith
  have hlogPower : 1 ≤ logarithm ^ logPower := one_le_pow₀ hlogarithm
  have hlogSquare : logarithm ^ logPower ≤ (logarithm ^ logPower) ^ 2 := by nlinarith
  have hcutoffSquare : (cutoff ^ (-beta / 2)) ^ 2 = cutoff ^ (-beta) := by
    rw [← Real.rpow_mul_natCast hcutoff.le]
    congr 1
    norm_num
  have hsquare : budget ≤ target ^ 2 := by
    apply hbudget.trans
    rw [show target ^ 2 = (constant + 1) ^ 2 *
        (logarithm ^ logPower) ^ 2 * cutoff ^ (-beta) by
      simp only [target, mul_pow, hcutoffSquare]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hconstantSquare hlogSquare (by positivity) (sq_nonneg _)) (by positivity)
  have h := Real.sqrt_le_sqrt hsquare
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg htarget] using h

end

end GelfondSarnak.GRH
