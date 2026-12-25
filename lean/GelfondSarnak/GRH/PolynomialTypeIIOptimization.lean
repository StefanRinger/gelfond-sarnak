import GelfondSarnak.GRH.PolynomialTypeIILogBudget
import GelfondSarnak.GRH.PolynomialTypeIIRoot
import GelfondSarnak.GRH.PolynomialSignedRational

/-!
# Optimizing the actual higher Type-II bound

The complete original signed cube has already been evaluated. This file
combines its zero shifts, divisor grid, both logarithms and exact final
root, preserving the printed exponent and the arbitrary column energy.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- A fixed-degree constant for the complete higher Type-II norm bound. -/
def higherTypeIINormConstant (degree : ℕ) : ℝ :=
  2 + signedExtensionConstant 2 (2 * degree - 3) *
    ((2 : ℝ) ^ (2 * degree - 2) * (4 * (degree : ℝ)) +
      (2 : ℝ) ^ (2 * degree - 1) * (higherTypeIIGridLogConstant degree + 1))

/-- Paper: a:classical-prime-minor-leading. The chosen norm
constant is fixed before every scale and is at least one. -/
theorem higherTypeIINormConstant_ge_one (degree : ℕ) :
    1 ≤ higherTypeIINormConstant degree := by
  have h := (signedExtensionConstant_pos 2 (2 * degree - 3)).le
  have hc := higherTypeIIGridLogConstant_nonneg degree
  unfold higherTypeIINormConstant
  have hproduct : 0 ≤ signedExtensionConstant 2 (2 * degree - 3) *
      ((2 : ℝ) ^ (2 * degree - 2) * (4 * (degree : ℝ)) +
        (2 : ℝ) ^ (2 * degree - 1) * (higherTypeIIGridLogConstant degree + 1)) := by positivity
  linarith

/-- Paper: a:classical-prime-minor-leading. The full rational
Type-II kernel fits the common logarithmic error with precisely twice
the paper's final minor-arc exponent. -/
theorem higher_typeII_numeric_norm_bound (degree rowLength columnLength denominator : ℕ)
    (hdegree : 2 ≤ degree) (hrow : 1 ≤ rowLength) (hcolumn : 1 ≤ columnLength)
    (scale cutoff : ℝ) (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hdenominatorLower : cutoff ≤ (denominator : ℝ))
    (hdenominatorUpper : (denominator : ℝ) ≤ 2 * scale ^ degree / cutoff)
    (hrowCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ (rowLength : ℝ))
    (hcolumnCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ (columnLength : ℝ))
    (hproductLower : scale / 4 ≤ (rowLength : ℝ) * (columnLength : ℝ))
    (hproductUpper : (rowLength : ℝ) * (columnLength : ℝ) ≤ 2 * scale)
    (value : ℝ) (hvalue : 0 ≤ value)
    (hraw : value ^ (2 ^ (2 * degree - 1)) ≤
      signedExtensionConstant 2 (2 * degree - 3) *
        ((2 : ℝ) ^ (2 * degree - 2) *
            ((degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ)) +
          (2 : ℝ) ^ (2 * degree - 1) *
            Real.sqrt (rationalProductGridBudget denominator (degree.factorial ^ 2)
              (rowLength ^ degree * columnLength ^ (degree - 1))
              (2 * degree - 1) (columnLength : ℝ)))) :
    value ≤ higherTypeIINormConstant degree * Real.log (2 * scale) ^ (4 * degree ^ 2) *
      cutoff ^ (-2 * polynomialMinorExponent degree) := by
  have hdegreeOne : 1 ≤ degree := by omega
  let logarithm := Real.log (2 * scale)
  let error := logarithm ^ (4 * degree ^ 2) * cutoff ^ (-higherTypeIBeta degree / 2)
  have hcutoffPositive : 0 < cutoff := by linarith
  have hlog := linear_minor_log_one_le hscale
  change 1 ≤ logarithm at hlog
  have herror : 0 ≤ error := by dsimp only [error]; positivity
  have hbeta := higher_typeII_beta_pos degree hdegreeOne
  have hcutoffPower : cutoff ^ (-higherTypeIBeta degree) ≤
      cutoff ^ (-higherTypeIBeta degree / 2) :=
    Real.rpow_le_rpow_of_exponent_le hcutoff (by linarith)
  have hcutoffError : cutoff ^ (-higherTypeIBeta degree / 2) ≤ error := by
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hlog)
  have hzero := higher_typeII_zero_budget degree hdegreeOne cutoff
    (rowLength : ℝ) (columnLength : ℝ) hcutoff hrowCutoff hcolumnCutoff
  have hzeroError : (degree : ℝ) / (rowLength : ℝ) +
      ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ) ≤ (4 * (degree : ℝ)) * error :=
    hzero.trans (mul_le_mul_of_nonneg_left (hcutoffPower.trans hcutoffError) (by positivity))
  have hgrid := higher_typeII_rational_grid_budget degree rowLength columnLength denominator
    hdegreeOne hrow hcolumn scale cutoff hscale hcutoff hdenominatorLower hdenominatorUpper
    hrowCutoff hcolumnCutoff hproductLower hproductUpper
  have hsqrt := higher_minor_sqrt_power_budget logarithm cutoff
    (higherTypeIIGridLogConstant degree)
    (rationalProductGridBudget denominator (degree.factorial ^ 2)
      (rowLength ^ degree * columnLength ^ (degree - 1)) (2 * degree - 1) (columnLength : ℝ))
    (higherTypeIBeta degree) ((2 * degree - 1) ^ 2)
    hlog hcutoffPositive (higherTypeIIGridLogConstant_nonneg degree) hgrid
  have hlogPower : (2 * degree - 1) ^ 2 ≤ 4 * degree ^ 2 := by
    calc
      _ ≤ (2 * degree) ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) (Nat.sub_le _ _) 2
      _ = _ := by ring
  have hsqrtError :
      Real.sqrt (rationalProductGridBudget denominator (degree.factorial ^ 2)
        (rowLength ^ degree * columnLength ^ (degree - 1))
        (2 * degree - 1) (columnLength : ℝ)) ≤
        (higherTypeIIGridLogConstant degree + 1) * error := by
    apply hsqrt.trans
    dsimp only [error]
    calc
      _ ≤ (higherTypeIIGridLogConstant degree + 1) * logarithm ^ (4 * degree ^ 2) *
          cutoff ^ (-higherTypeIBeta degree / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hlogPower)
            (by have h := higherTypeIIGridLogConstant_nonneg degree; linarith)) (by positivity)
      _ = _ := by ring
  have hpreRoot : value ^ (2 ^ (2 * degree - 1)) ≤
      higherTypeIINormConstant degree * Real.log (2 * scale) ^ (4 * degree ^ 2) *
        cutoff ^ (-higherTypeIBeta degree / 2) := by
    apply hraw.trans
    calc
      _ ≤ signedExtensionConstant 2 (2 * degree - 3) *
          ((2 : ℝ) ^ (2 * degree - 2) * ((4 * (degree : ℝ)) * error) +
            (2 : ℝ) ^ (2 * degree - 1) * ((higherTypeIIGridLogConstant degree + 1) * error)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hzeroError (by positivity))
            (mul_le_mul_of_nonneg_left hsqrtError (by positivity)))
          (signedExtensionConstant_pos _ _).le
      _ ≤ higherTypeIINormConstant degree * error := by
        unfold higherTypeIINormConstant
        nlinarith [herror]
      _ = _ := by dsimp only [error, logarithm]; ring
  exact higher_typeII_root_budget degree hdegreeOne scale cutoff
    (higherTypeIINormConstant degree) value hscale hcutoff
    (higherTypeIINormConstant_ge_one degree) hvalue hpreRoot

/-- Paper: a:classical-prime-minor-leading. The true weighted
bilinear sum, with all original product cutoffs, satisfies the printed
higher Type-II norm bound in the actual rational-denominator range. -/
theorem higher_typeII_actual_norm_bound (rowLength columnLength degree : ℕ)
    (hrow : 1 ≤ rowLength) (hcolumn : 1 ≤ columnLength) (hdegree : 2 ≤ degree)
    (hrange : 2 ≤ rowLength ^ degree * columnLength ^ (degree - 1))
    (scale cutoff : ℝ) (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (hdenominatorLower : cutoff ≤ (approximation.den : ℝ))
    (hdenominatorUpper : (approximation.den : ℝ) ≤ 2 * scale ^ degree / cutoff)
    (hrowCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ (rowLength : ℝ))
    (hcolumnCutoff : cutoff ^ higherTypeIBeta degree / 2 ≤ (columnLength : ℝ))
    (hproductLower : scale / 4 ≤ (rowLength : ℝ) * (columnLength : ℝ))
    (hproductUpper : (rowLength : ℝ) * (columnLength : ℝ) ≤ 2 * scale)
    (products : Set ℤ) (hproducts : Set.OrdConnected products)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (happroximation : |polynomial.coeff degree - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (rowWeight columnWeight : ℤ → ℂ)
    (hrowWeight : ∀ row ∈ (higherTypeIIContext rowLength columnLength
      (by omega) (by omega)).rows, ‖rowWeight row‖ ≤ 1)
    (henergy : 0 < ∑ column ∈ (higherTypeIIContext rowLength columnLength
      (by omega) (by omega)).columns, ‖columnWeight column‖ ^ 2) :
    let context := higherTypeIIContext rowLength columnLength (by omega) (by omega)
    ‖∑ row ∈ context.rows, ∑ column ∈ context.columns,
        rowWeight row * columnWeight column * signedProductKernel context products polynomial row column‖ ≤
      higherTypeIINormConstant degree * (rowLength : ℝ) * Real.sqrt (columnLength : ℝ) *
        (Real.log (2 * scale) ^ (4 * degree ^ 2) * cutoff ^ (-2 * polynomialMinorExponent degree)) *
        Real.sqrt (∑ column ∈ context.columns, ‖columnWeight column‖ ^ 2) := by
  let context := higherTypeIIContext rowLength columnLength (by omega) (by omega)
  have hraw := higher_typeII_rational_kernel rowLength columnLength degree
    (by omega) (by omega) hdegree hrange products hproducts polynomial hpolynomial
    approximation hdenominator happroximation rowWeight columnWeight hrowWeight henergy
  have hnorm := higher_typeII_numeric_norm_bound degree rowLength columnLength approximation.den
    hdegree hrow hcolumn scale cutoff hscale hcutoff hdenominatorLower hdenominatorUpper
    hrowCutoff hcolumnCutoff hproductLower hproductUpper
    (signedBilinearNorm context (signedProductKernel context products polynomial) rowWeight columnWeight)
    (signedBilinearNorm_nonneg _ _ _ _) hraw
  have h := signed_bilinear_of_norm_bound context (signedProductKernel context products polynomial)
    rowWeight columnWeight (higherTypeIINormConstant degree)
    (Real.log (2 * scale) ^ (4 * degree ^ 2) * cutoff ^ (-2 * polynomialMinorExponent degree))
    henergy (by simpa only [mul_assoc] using hnorm)
  simpa only [context, higherTypeIIContext_rows_card, higherTypeIIContext_columns_card] using h

end

end GelfondSarnak.GRH
