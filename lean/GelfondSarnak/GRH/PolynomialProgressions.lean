import GelfondSarnak.GRH.Targets
import GelfondSarnak.Arithmetic.ProgressionTransfer
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Progression uniformity for polynomial twists

The progression is inserted only after proving the unprogressed estimate
at the same degree. The exact coefficient mass one preserves the bound.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. Adding a real linear phase preserves
every positive degree upper bound, including when coefficients vanish. -/
theorem natDegree_add_linear_le {degree : ℕ} (hdegree : 1 ≤ degree)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (frequency : ℝ) :
    (polynomial + C frequency * X).natDegree ≤ degree := by
  have hlinear : (C frequency * X : Polynomial ℝ).natDegree ≤ 1 :=
    (natDegree_mul_le (p := C frequency) (q := X)).trans (by simp)
  exact (natDegree_add_le _ _).trans (max_le hpolynomial (hlinear.trans hdegree))

/-- Paper: a:polynomial-twist. Finite Fourier inversion inserts an
arbitrary progression with no dependence on its modulus or residue. -/
theorem polynomial_sum_progression_bound (indices : Finset ℕ)
    (coefficients : ℕ → ℂ) {degree : ℕ} (hdegree : 1 ≤ degree)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (estimate : ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
      ‖∑ n ∈ indices, coefficients n * e (polynomial.eval (n : ℝ))‖ ≤ bound)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ degree)
    (modulus : ℕ) [NeZero modulus] (residue : ZMod modulus) :
    ‖∑ n ∈ indices.filter (fun n : ℕ => (n : ZMod modulus) = residue),
      coefficients n * e (polynomial.eval (n : ℝ))‖ ≤ bound := by
  apply Arithmetic.progression_sum_bound indices
    (fun n => coefficients n * e (polynomial.eval (n : ℝ))) bound hbound _ modulus residue
  intro frequency
  have h := estimate (polynomial + C frequency * X)
    (natDegree_add_linear_le hdegree polynomial hpolynomial frequency)
  simpa only [eval_add, eval_mul, eval_C, eval_X, e_add, mul_assoc] using h

/-- The unprogressed statement used by the degree induction. All real
coefficients remain after the uniform constant in the quantifier order. -/
def UnprogressedPolynomialTwistEstimate (degree : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
      ∀ lower upper : ℕ, 1 ≤ lower → upper ≤ N →
        ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
          ‖∑ n ∈ Finset.Icc lower upper,
            (weight.value n : ℂ) * e (polynomial.eval (n : ℝ))‖ ≤
              C * (N : ℝ) ^ (1 - polynomialExponent degree)

/-- Paper: a:polynomial-twist. The full progression-uniform target
follows from the unprogressed target at the same positive degree, without
any loss in its constant or exponent. -/
theorem polynomialTwistEstimate_of_unprogressed {degree : ℕ} (hdegree : 1 ≤ degree)
    (estimate : UnprogressedPolynomialTwistEstimate degree) :
    PolynomialTwistEstimate degree := by
  obtain ⟨C, hC, hestimate⟩ := estimate
  refine ⟨C, hC, ?_⟩
  intro N hN polynomial hpolynomial modulus hmodulus residue lower upper hlower hupper weight hweight
  letI : NeZero modulus := ⟨by omega⟩
  exact polynomial_sum_progression_bound (Finset.Icc lower upper)
    (fun n => (weight.value n : ℂ)) hdegree (by positivity)
    (fun Q hQ => hestimate N hN Q hQ lower upper hlower hupper weight hweight)
    polynomial hpolynomial modulus residue

end

end GelfondSarnak.GRH
