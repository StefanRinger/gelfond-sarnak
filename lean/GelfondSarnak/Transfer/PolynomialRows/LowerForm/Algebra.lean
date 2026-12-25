module

public import GelfondSarnak.Transfer.PolynomialRows.AllOriginalReturns

@[expose] public section

/-! Exact coefficients of the polynomial local affine difference. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual local polynomial after its constant value and prescribed affine slope are removed. -/
def lowerAffineDifference (P : ℝ[X]) (d x z : ℝ) : ℝ[X] :=
  P.comp (C d * X + C z) - C (P.eval z) - C (d * P.derivative.eval x) * X

/-- The polynomial difference evaluates to the exact local affine error. -/
theorem lowerAffineDifference_eval (P : ℝ[X]) (d x z t : ℝ) :
    (lowerAffineDifference P d x z).eval t = P.eval (z + d * t) - P.eval z - d * P.derivative.eval x * t := by
  simp only [lowerAffineDifference, eval_sub, eval_comp, eval_mul, eval_C, eval_X, eval_add]
  rw [add_comm (d * t) z]

/-- Affine substitution keeps the original degree bound, including the removed linear term. -/
theorem lowerAffineDifference_natDegree (P : ℝ[X]) {degree : ℕ} (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree) (d x z : ℝ) :
    (lowerAffineDifference P d x z).natDegree ≤ degree := by
  have hinner : (C d * X + C z : ℝ[X]).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · simp
  have hcomp : (P.comp (C d * X + C z)).natDegree ≤ degree :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hP hinner).trans (by omega))
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hcomp (by simp)))
    ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans hdegree)))

/-- Affine substitution has the exact divided-derivative coefficients. -/
theorem affine_comp_coeff (P : ℝ[X]) (d z : ℝ) (k : ℕ) :
    (P.comp (C d * X + C z)).coeff k = (hasseDeriv k P).eval z * d ^ k := by
  have he : P.comp (C d * X + C z) = (taylor z P).comp (C d * X) := by
    simp only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp]
  rw [he, comp_C_mul_X_coeff, taylor_coeff]

/-- The affine difference has zero constant coefficient exactly. -/
theorem lowerAffineDifference_coeff_zero (P : ℝ[X]) (d x z : ℝ) :
    (lowerAffineDifference P d x z).coeff 0 = 0 := by
  simp only [lowerAffineDifference, coeff_sub, affine_comp_coeff, hasseDeriv_zero,
    LinearMap.id_apply, pow_zero, mul_one, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, sub_self]

/-- Its linear coefficient is the difference of the two prescribed polynomial slopes. -/
theorem lowerAffineDifference_coeff_one (P : ℝ[X]) (d x z : ℝ) :
    (lowerAffineDifference P d x z).coeff 1 = d * (P.derivative.eval z - P.derivative.eval x) := by
  simp only [lowerAffineDifference, coeff_sub, affine_comp_coeff, hasseDeriv_one,
    pow_one, coeff_C_succ, sub_zero, coeff_C_mul, coeff_X_one, mul_one]
  ring

/-- Every higher coefficient is the actual shifted divided derivative times the step power. -/
theorem lowerAffineDifference_coeff_higher (P : ℝ[X]) (d x z : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (lowerAffineDifference P d x z).coeff k = d ^ k * (hasseDeriv k P).eval z := by
  simp only [lowerAffineDifference, coeff_sub, affine_comp_coeff, coeff_C, coeff_C_mul, coeff_X]
  simp only [show k ≠ 0 by omega, show 1 ≠ k by omega, ite_false, mul_zero, sub_zero]
  ring

/-- Divided differentiation has the actual finite coefficient expansion through the original degree.
-/
theorem hasseDeriv_eval_sum_range (P : ℝ[X]) (degree : ℕ) (hP : P.natDegree ≤ degree) (k : ℕ) (z : ℝ) :
    (hasseDeriv k P).eval z = ∑ j ∈ Finset.range (degree + 1),
      (((j.choose k : ℕ) : ℝ) * P.coeff j * z ^ (j - k)) := by
  conv_lhs => rw [P.as_sum_range' (degree + 1) (by omega)]
  rw [map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hasseDeriv_monomial, eval_monomial]

/-- The ordinary derivative difference is a finite sum of differences of integer powers. -/
theorem derivative_difference_sum (P : ℝ[X]) (degree : ℕ) (hP : P.natDegree ≤ degree) (x z : ℝ) :
    P.derivative.eval z - P.derivative.eval x = ∑ j ∈ Finset.range (degree + 1),
      ((j : ℝ) * P.coeff j * (z ^ (j - 1) - x ^ (j - 1))) := by
  rw [← hasseDeriv_one, hasseDeriv_eval_sum_range P degree hP 1 z,
    hasseDeriv_eval_sum_range P degree hP 1 x, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.choose_one_right]
  ring

/-- Differentiating a translated polynomial commutes with the translation. -/
theorem derivative_taylor_eval (P : ℝ[X]) (n x : ℝ) :
    (taylor n P).derivative.eval x = P.derivative.eval (n + x) := by
  simp only [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C]
  rw [add_comm]

end
end GelfondSarnak.Transfer.PolynomialRows
