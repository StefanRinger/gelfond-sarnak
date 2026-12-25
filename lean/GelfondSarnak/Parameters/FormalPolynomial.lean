module

public import GelfondSarnak.Parameters.FormalExponents
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.SMul

@[expose] public section

/-! # The actual divided-derivative polynomial in the still formal inputs -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical
open scoped BigOperators

/-- The divided derivative `P^(k)/k!` used throughout the local Taylor argument. -/
def dividedDerivative (P : Polynomial ℝ) (k : ℕ) : Polynomial ℝ :=
  ((k.factorial : ℝ)⁻¹) • (Polynomial.derivative^[k] P)

/-- Paper: `b:sp-formal`, the divided derivative has degree at most `s-k`. -/
theorem dividedDerivative_degree (P : Polynomial ℝ) {s : ℕ} (hP : P.natDegree ≤ s) (k : ℕ) :
    (dividedDerivative P k).natDegree ≤ s - k :=
  (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_iterate_derivative P k).trans (Nat.sub_le_sub_right hP k))

/-- Paper: `b:sp-formal`, this polynomial evaluates to the literal divided derivative. -/
theorem dividedDerivative_eval (P : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    (dividedDerivative P k).eval x = (Polynomial.derivative^[k] P).eval x / (k.factorial : ℝ) := by
  simp only [dividedDerivative, Polynomial.eval_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The processed fixedShift is constant; only the outer and pending inputs remain indeterminates.
-/
def affineFormalInput {vars : ℕ} (fixedShift : ℝ) (steps : Fin vars → ℝ) :
    MvPolynomial (Fin vars) ℝ :=
  MvPolynomial.C fixedShift + ∑ i, MvPolynomial.C (steps i) * MvPolynomial.X i

/-- Paper: `b:sp-formal`, the formal substitution has total degree at most one. -/
theorem affineFormalInput_degree {vars : ℕ} (fixedShift : ℝ) (steps : Fin vars → ℝ) :
    (affineFormalInput fixedShift steps).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- Paper: `b:sp-formal`, the formal substitution evaluates to the exact original affine input. -/
theorem affineFormalInput_eval {vars : ℕ} (fixedShift : ℝ) (steps inputs : Fin vars → ℝ) :
    MvPolynomial.eval inputs (affineFormalInput fixedShift steps) = fixedShift + ∑ i, steps i * inputs i := by
  simp [affineFormalInput]

/-- Paper: `b:sp-formal`, substituting any affine multivariate expression preserves the univariate
degree bound. -/
theorem affine_eval₂_totalDegree_le {vars : ℕ} (P : Polynomial ℝ)
    (input : MvPolynomial (Fin vars) ℝ) (hinput : input.totalDegree ≤ 1) :
    (P.eval₂ MvPolynomial.C input).totalDegree ≤ P.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have hi' : i ≤ P.natDegree := by have := Finset.mem_range.1 hi; omega
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow input i).trans
    ((Nat.mul_le_mul_left i hinput).trans (by simpa only [mul_one] using hi'))

/-- The exact formal polynomial `A^k Φ_k(fixedShift + sum steps_i Z_i)`. -/
def formalDerivativePolynomial {vars : ℕ} (P : Polynomial ℝ) (k : ℕ)
    (A fixedShift : ℝ) (steps : Fin vars → ℝ) : MvPolynomial (Fin vars) ℝ :=
  MvPolynomial.C (A ^ k) * (dividedDerivative P k).eval₂ MvPolynomial.C (affineFormalInput fixedShift steps)

/-- Paper: `b:sp-formal`, every actual formal polynomial has exactly the degree bound underlying
`b_u`. -/
theorem formalDerivativePolynomial_degree {vars s : ℕ} (P : Polynomial ℝ) (hP : P.natDegree ≤ s)
    (k : ℕ) (A fixedShift : ℝ) (steps : Fin vars → ℝ) :
    (formalDerivativePolynomial P k A fixedShift steps).totalDegree ≤ s - k := by
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact (affine_eval₂_totalDegree_le _ _ (affineFormalInput_degree fixedShift steps)).trans
    (dividedDerivative_degree P hP k)

/-- Paper: `b:sp-formal`, the multivariate polynomial evaluates to the literal expression in the
paper. -/
theorem formalDerivativePolynomial_eval {vars : ℕ} (P : Polynomial ℝ) (k : ℕ)
    (A fixedShift : ℝ) (steps inputs : Fin vars → ℝ) :
    MvPolynomial.eval inputs (formalDerivativePolynomial P k A fixedShift steps) =
      A ^ k * (dividedDerivative P k).eval (fixedShift + ∑ i, steps i * inputs i) := by
  unfold formalDerivativePolynomial
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  congr 1
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, affineFormalInput_eval]

/-- Paper: `b:sp-formal`, fixedShift equality makes the whole formal coefficient polynomial
identical. -/
theorem formalDerivativePolynomial_prefix_congr {vars : ℕ} (P : Polynomial ℝ) (k : ℕ) (A : ℝ)
    {fixedShift fixedShift' : ℝ} {steps steps' : Fin vars → ℝ}
    (hprefix : fixedShift = fixedShift') (hsteps : ∀ i, steps i = steps' i) :
    formalDerivativePolynomial P k A fixedShift steps = formalDerivativePolynomial P k A fixedShift' steps' := by
  rw [hprefix, funext hsteps]

end GelfondSarnak.Parameters
