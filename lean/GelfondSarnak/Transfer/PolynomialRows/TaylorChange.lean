module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintPrefactors

@[expose] public section

/-! The exact original polynomial Taylor change is controlled by its actual normalized derivative
models. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual polynomial increment is exactly its finite positive-order divided Taylor sum. -/
theorem polynomial_increment (P : ℝ[X]) (degree : ℕ) (hdegree : P.natDegree ≤ degree) (n w : ℝ) :
    P.eval (n + w) - P.eval n =
      ∑ i ∈ Finset.range degree, (hasseDeriv (i + 1) P).eval n * w ^ (i + 1) := by
  have hh := eval_eq_sum_range' (p := taylor n P)
    (show (taylor n P).natDegree < degree + 1 by rw [natDegree_taylor]; omega) w
  rw [taylor_eval, Finset.sum_range_succ'] at hh
  simp only [taylor_coeff, hasseDeriv_zero, LinearMap.id_coe, id_eq, pow_zero, mul_one] at hh
  rw [add_comm w n] at hh
  linear_combination hh

/-- Paper: b:sp-move.
The circle change of an actual original polynomial is bounded by the
sum of its genuine signed Taylor monomial returns. -/
theorem polynomial_increment_circle_le (P : ℝ[X]) (degree : ℕ) (hdegree : P.natDegree ≤ degree)
    (prefactor : ℝ) (n w : ℤ) :
    circleNorm (prefactor * (P.eval ((n : ℝ) + w) - P.eval (n : ℝ))) ≤
      ∑ i ∈ Finset.range degree,
        circleNorm (prefactor * (w : ℝ) ^ (i + 1) * (hasseDeriv (i + 1) P).eval (n : ℝ)) := by
  rw [polynomial_increment P degree hdegree, Finset.mul_sum]
  have he : (∑ i ∈ Finset.range degree, prefactor * ((hasseDeriv (i + 1) P).eval (n : ℝ) * (w : ℝ) ^ (i + 1))) =
      ∑ i ∈ Finset.range degree, prefactor * (w : ℝ) ^ (i + 1) * (hasseDeriv (i + 1) P).eval (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  exact circleNorm_sum_le _ _

/-- Paper: b:sp-move.
The full actual normalized-row change follows from its finite triangular
derivative models, retaining the original coefficient, support, and error
budgets. The numerical scale estimates are applied only after this step. -/
theorem normalized_row_change_bound {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
    (degree denominator : ℕ) (hdenominator : 1 ≤ denominator) (v : κ)
    (hdegree : (rows v).natDegree ≤ degree)
    (model : (i : Fin degree) → DerivativeExpansion rows order active degree denominator v (i.val + 1))
    {prefactor : ℕ} (hdiv : constraintDenominator degree denominator ∣ prefactor) (n w : ℤ)
    (delta : ℕ → ℝ) {C E W P : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hW : 1 ≤ W) (hP : 0 ≤ P)
    (hdelta : ∀ i < degree, 0 ≤ delta (i + 1))
    (hprefactor : (prefactor : ℝ) ≤ P) (hw : |(w : ℝ)| ≤ W)
    (hcoefficient : ∀ i a, |((model i).coefficient a : ℝ)| ≤ C)
    (herror : ∀ i, |(model i).error.eval (n : ℝ)| ≤ E)
    (hreturns : ∀ (i : Fin degree) a, a ∈ active → order v + (i.val + 1) ≤ order a →
      circleNorm ((prefactor : ℝ) * (w : ℝ) ^ (i.val + 1) *
        (normalizedRow rows order denominator a).eval (n : ℝ)) ≤ delta (i.val + 1)) :
    circleNorm ((prefactor : ℝ) *
      ((normalizedRow rows order denominator v).eval ((n : ℝ) + w) -
        (normalizedRow rows order denominator v).eval (n : ℝ))) ≤
      (Fintype.card κ : ℝ) * C * (∑ i ∈ Finset.range degree, delta (i + 1)) +
        (degree : ℝ) * P * W ^ degree * E := by
  apply (polynomial_increment_circle_le _ degree
    ((natDegree_C_mul_le _ _).trans hdegree) (prefactor : ℝ) n w).trans
  calc
    _ ≤ ∑ i ∈ Finset.range degree, ((Fintype.card κ : ℝ) * C * delta (i + 1) + P * W ^ degree * E) := by
      apply Finset.sum_le_sum
      intro i hi
      let j : Fin degree := ⟨i, Finset.mem_range.mp hi⟩
      have hh := (model j).shifted_circle_bound hdenominator hdiv n w hC (hdelta i j.isLt)
        (hcoefficient j) (hreturns j)
      apply hh.trans
      apply add_le_add le_rfl
      have hwPow : |(w : ℝ)| ^ (i + 1) ≤ W ^ degree :=
        (pow_le_pow_left₀ (abs_nonneg _) hw _).trans (pow_le_pow_right₀ hW (by have := Finset.mem_range.mp hi; omega))
      exact mul_le_mul (mul_le_mul hprefactor hwPow (by positivity) hP)
        (herror j) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring

end
end GelfondSarnak.Transfer.PolynomialRows
