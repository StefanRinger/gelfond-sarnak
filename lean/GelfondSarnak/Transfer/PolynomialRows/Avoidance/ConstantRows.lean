module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.SparseRows

@[expose] public section

/-! The two scalar leading families occur as actual unchanged original
rows, with their exact labels and coefficients. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Composing an input with its multiplier and position keeps its original degree bound. -/
theorem scaledInputPolynomial_natDegree (P : ℝ[X]) {degree : ℕ}
    (hP : P.natDegree ≤ degree) (m j : ℝ) :
    (scaledInputPolynomial P m j).natDegree ≤ degree := by
  have hinner : (C m * X + C j : ℝ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by rw [natDegree_C]; norm_num)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul hP hinner).trans (by omega))

/-- Paper: b:sp-avoid.
The actual top input coefficient is `A m^s`, including all original positions. -/
theorem scaledInputPolynomial_top (P : ℝ[X]) {degree : ℕ}
    (hP : P.natDegree ≤ degree) (m j : ℝ) :
    (scaledInputPolynomial P m j).coeff degree = P.coeff degree * m ^ degree := by
  rw [scaledInputPolynomial, affine_comp_coeff, hasseDeriv_top_of_degree_le P degree hP, eval_C]

/-- Paper: b:sp-rows, b:sp-avoid.
The top divided derivative is a genuine constant row in the unchanged original list. -/
theorem original_leading_row_eval {Position Group : Type*} (degree : ℕ) (hdegree : 2 ≤ degree)
    (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    (hP : ∀ i, (polynomial i).natDegree ≤ degree) (i : Position) (n : ℝ) :
    (originalRows degree polynomial constant (originalDerivativeLabel degree i degree hdegree le_rfl)).eval n =
      (polynomial i).coeff degree := by
  rw [originalDerivativeLabel_eval, taylor_coeff,
    hasseDeriv_top_of_degree_le (polynomial i) degree (hP i), eval_C]

/-- The additional group constants remain exact original rows. -/
theorem original_group_constant_eval {Position Group : Type*} (degree : ℕ)
    (polynomial : Position → ℝ[X]) (constant : Group → ℝ) (i : Group) (n : ℝ) :
    (originalRows degree polynomial constant (Sum.inr i)).eval n = constant i := by
  simp only [originalRows, eval_C]

/-- Paper: b:sp-rows, b:sp-avoid. For the actual polynomial inputs, both leading
families are read from their original labels without replacement or any new row
selection. -/
theorem actual_original_constant_rows {Position Group : Type*}
    (P : ℝ[X]) {degree : ℕ} (hdegree : 2 ≤ degree) (hP : P.natDegree ≤ degree)
    (multiplier position : Position → ℝ) (groupMultiplier : Group → ℝ) (n : ℝ) :
    (∀ i : Position,
      (originalRows degree (fun a => scaledInputPolynomial P (multiplier a) (position a))
        (fun g => P.coeff degree * groupMultiplier g ^ (degree - 1))
        (originalDerivativeLabel degree i degree hdegree le_rfl)).eval n =
          P.coeff degree * multiplier i ^ degree) ∧
    (∀ g : Group,
      (originalRows degree (fun a => scaledInputPolynomial P (multiplier a) (position a))
        (fun g => P.coeff degree * groupMultiplier g ^ (degree - 1)) (Sum.inr g)).eval n =
          P.coeff degree * groupMultiplier g ^ (degree - 1)) := by
  constructor
  · intro i
    rw [original_leading_row_eval degree hdegree _ _
      (fun a => scaledInputPolynomial_natDegree P hP (multiplier a) (position a)),
      scaledInputPolynomial_top P hP]
  · intro g
    exact original_group_constant_eval degree _ _ g n

end
end GelfondSarnak.Transfer.PolynomialRows
