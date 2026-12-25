module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.JointDistribution

@[expose] public section

/-! Exact top coefficients of the actual shifted polynomial slopes. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The top divided derivative is constant even when the degree bound is not sharp. -/
theorem hasseDeriv_top_of_degree_le (P : ℝ[X]) (degree : ℕ) (hP : P.natDegree ≤ degree) :
    hasseDeriv degree P = C (P.coeff degree) := by
  ext k
  by_cases hk : k = 0
  · subst k
    simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_C_zero]
  · rw [hasseDeriv_coeff, coeff_C, if_neg hk,
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + degree), mul_zero]

/-- The next-to-top divided derivative has its exact affine formula. -/
theorem hasseDeriv_pred_eval (P : ℝ[X]) {degree : ℕ} (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree) (x : ℝ) :
    (hasseDeriv (degree - 1) P).eval x =
      (degree : ℝ) * P.coeff degree * x + P.coeff (degree - 1) := by
  have hdeg : (hasseDeriv (degree - 1) P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P _).trans (by omega)
  rw [eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul]
  rw [show 1 + (degree - 1) = degree by omega,
    Nat.choose_symm hdegree, Nat.choose_one_right]

/-- The original input polynomial at an integer multiplier and position. -/
def scaledInputPolynomial (P : ℝ[X]) (m j : ℝ) : ℝ[X] := P.comp (C m * X + C j)

/-- The exact derivative slope polynomial in the local variable. -/
def inputSlopePolynomial (P : ℝ[X]) (m j n : ℝ) : ℝ[X] :=
  C m * P.derivative.comp (C m * X + C (m * n + j))

/-- The slope is exactly the derivative of the original composed input at `n+x`. -/
theorem inputSlopePolynomial_eval (P : ℝ[X]) (m j n x : ℝ) :
    (inputSlopePolynomial P m j n).eval x =
      (scaledInputPolynomial P m j).derivative.eval (n + x) := by
  simp only [inputSlopePolynomial, scaledInputPolynomial, derivative_comp, derivative_add,
    derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add, add_zero,
    eval_mul, eval_C, eval_comp, eval_add, eval_X]
  congr 1
  ring

/-- Actual slope polynomials retain the degree bound one below the original degree. -/
theorem inputSlopePolynomial_natDegree (P : ℝ[X]) {degree : ℕ}
    (hP : P.natDegree ≤ degree) (m j n : ℝ) :
    (inputSlopePolynomial P m j n).natDegree ≤ degree - 1 := by
  have hinner : (C m * X + C (m * n + j) : ℝ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by rw [natDegree_C]; norm_num)
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  have hd := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
  exact (Nat.mul_le_mul hd hinner).trans (by omega)

/-- Paper: b:sp-avoid.
The actual top derivative coefficient is independent of the original
position and local center and equals `s A m^s` exactly. -/
theorem inputSlopePolynomial_top (P : ℝ[X]) {degree : ℕ} (hdegree : 1 ≤ degree)
    (hP : P.natDegree ≤ degree) (m j n : ℝ) :
    (inputSlopePolynomial P m j n).coeff (degree - 1) =
      (degree : ℝ) * P.coeff degree * m ^ degree := by
  rw [inputSlopePolynomial, coeff_C_mul, affine_comp_coeff,
    hasseDeriv_top_of_degree_le P.derivative (degree - 1)
      ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)), eval_C,
    coeff_derivative, show degree - 1 + 1 = degree by omega]
  have hm : m ^ degree = m ^ (degree - 1) * m := by
    calc
      _ = m ^ ((degree - 1) + 1) := by congr 1; omega
      _ = _ := pow_succ _ _
  rw [hm]
  simp only [Nat.cast_sub hdegree, Nat.cast_one]
  ring

/-- The next actual slope coefficient keeps both its translated top part
and the original next coefficient. -/
theorem inputSlopePolynomial_next (P : ℝ[X]) {degree : ℕ} (hdegree : 2 ≤ degree)
    (hP : P.natDegree ≤ degree) (m j n : ℝ) :
    (inputSlopePolynomial P m j n).coeff (degree - 2) =
      ((degree - 1 : ℕ) : ℝ) *
        ((degree : ℝ) * P.coeff degree * (m * n + j) + P.coeff (degree - 1)) * m ^ (degree - 1) := by
  have hpred : 1 ≤ degree - 1 := by omega
  have hderiv := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
  have hindex : degree - 2 = (degree - 1) - 1 := by omega
  rw [inputSlopePolynomial, coeff_C_mul, affine_comp_coeff, hindex,
    hasseDeriv_pred_eval P.derivative hpred hderiv,
    coeff_derivative, coeff_derivative]
  rw [show degree - 1 + 1 = degree by omega,
    show degree - 1 - 1 + 1 = degree - 1 by omega]
  have hm : m ^ (degree - 1) = m ^ ((degree - 1) - 1) * m := by
    calc
      _ = m ^ (((degree - 1) - 1) + 1) := by congr 1; omega
      _ = _ := pow_succ _ _
  rw [hm]
  simp only [Nat.cast_sub hpred, Nat.cast_sub (show 1 ≤ degree by omega), Nat.cast_one]
  ring

/-- Paper: b:sp-avoid.
Subtracting two positions in one group cancels the local center and the
next original coefficient exactly. -/
theorem inputSlopePolynomial_next_difference (P : ℝ[X]) {degree : ℕ}
    (hdegree : 2 ≤ degree) (hP : P.natDegree ≤ degree) (m j first n : ℝ) :
    (inputSlopePolynomial P m j n).coeff (degree - 2) -
      (inputSlopePolynomial P m first n).coeff (degree - 2) =
      (degree : ℝ) * ((degree - 1 : ℕ) : ℝ) * P.coeff degree * m ^ (degree - 1) * (j - first) := by
  rw [inputSlopePolynomial_next P hdegree hP, inputSlopePolynomial_next P hdegree hP]
  ring

end
end GelfondSarnak.Transfer.PolynomialRows
