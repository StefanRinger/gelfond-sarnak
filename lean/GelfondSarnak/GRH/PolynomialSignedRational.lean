import GelfondSarnak.GRH.PolynomialSignedGeometric
import GelfondSarnak.GRH.PolynomialRationalWeyl

/-!
# The full higher Type-II rational kernel

The original weighted bilinear sum is connected to the reduced rational
product grid through its actual signed displacement measure. The only
remaining work for the local minor-arc estimate is the numerical scale,
logarithm and arithmetic-transfer budget.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

open scoped BigOperators

/-- Paper: a:classical-prime-minor-leading. The actual higher
Type-II normalized sum has the rational grid bound with multiplier
`(s!)^2`, original range `M^s Y^(s-1)`, and every original cutoff. -/
theorem higher_typeII_rational_kernel (rowLength columnLength degree : ℕ)
    (hrow : 0 < rowLength) (hcolumn : 0 < columnLength) (hdegree : 2 ≤ degree)
    (hrange : 2 ≤ rowLength ^ degree * columnLength ^ (degree - 1))
    (products : Set ℤ) (hproducts : Set.OrdConnected products)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (approximation : ℚ) (hdenominator : 2 ≤ approximation.den)
    (happroximation : |polynomial.coeff degree - (approximation : ℝ)| ≤
      1 / (approximation.den : ℝ) ^ 2)
    (rowWeight columnWeight : ℤ → ℂ)
    (hrowWeight : ∀ row ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).rows,
      ‖rowWeight row‖ ≤ 1)
    (henergy : 0 < ∑ column ∈ (higherTypeIIContext rowLength columnLength hrow hcolumn).columns,
      ‖columnWeight column‖ ^ 2) :
    let context := higherTypeIIContext rowLength columnLength hrow hcolumn
    let range := rowLength ^ degree * columnLength ^ (degree - 1)
    signedBilinearNorm context (signedProductKernel context products polynomial)
        rowWeight columnWeight ^ (2 ^ (2 * degree - 1)) ≤
      signedExtensionConstant 2 (2 * degree - 3) *
        ((2 : ℝ) ^ (2 * degree - 2) *
            ((degree : ℝ) / (rowLength : ℝ) + ((degree - 1 : ℕ) : ℝ) / (columnLength : ℝ)) +
          (2 : ℝ) ^ (2 * degree - 1) *
            Real.sqrt (rationalProductGridBudget approximation.den (degree.factorial ^ 2)
              range (2 * degree - 1) (columnLength : ℝ))) := by
  let context := higherTypeIIContext rowLength columnLength hrow hcolumn
  let range := rowLength ^ degree * columnLength ^ (degree - 1)
  let total : ℝ := ∑ product ∈ Finset.Icc 1 range,
    (Arithmetic.divisorCount (2 * degree - 1) product : ℝ) *
      linearMinorKernel (columnLength : ℝ)
        ((degree.factorial : ℝ) ^ 2 * polynomial.coeff degree * (product : ℝ))
  have hr : (0 : ℝ) < range := by exact_mod_cast (show 0 < range by omega)
  have hy : (0 : ℝ) < columnLength := by exact_mod_cast hcolumn
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun product _ =>
    mul_nonneg (Nat.cast_nonneg _) (linearMinorKernel_nonneg hy.le _))
  have hfactorial : 1 ≤ degree.factorial ^ 2 := by
    have h := degree.factorial_pos
    exact one_le_pow₀ (by omega : 1 ≤ degree.factorial)
  have hgrid := polynomial_product_grid_normalized approximation hdenominator
    (polynomial.coeff degree) happroximation (degree.factorial ^ 2) range
    (2 * degree - 1) hfactorial hrange (by omega : 1 ≤ 2 * degree - 1)
    (columnLength : ℝ) hy
  have hsum : (∑ index ∈ Finset.Icc 1 range,
      (Arithmetic.divisorCount (2 * degree - 1) index : ℝ) *
        linearMinorKernel (columnLength : ℝ)
          (polynomial.coeff degree * (((degree.factorial ^ 2) * index : ℕ) : ℝ))) = total := by
    apply Finset.sum_congr rfl
    intro index _
    congr 2
    push_cast
    ring
  rw [hsum] at hgrid
  have hroot : total / ((range : ℝ) * (columnLength : ℝ)) ≤
      Real.sqrt (rationalProductGridBudget approximation.den (degree.factorial ^ 2)
        range (2 * degree - 1) (columnLength : ℝ)) := by
    have h := Real.sqrt_le_sqrt hgrid
    simpa only [Real.sqrt_sq_eq_abs,
      abs_of_nonneg (div_nonneg htotal (mul_pos hr hy).le), rationalProductGridBudget] using h
  have hactual := higher_typeII_signed_divisor_bound rowLength columnLength degree
    hrow hcolumn hdegree products hproducts polynomial hpolynomial
    rowWeight columnWeight hrowWeight henergy
  apply hactual.trans
  apply mul_le_mul_of_nonneg_left _ (signedExtensionConstant_pos _ _).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hroot
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * degree - 1)))

end

end GelfondSarnak.GRH
