import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform leading-term approximation for high resets

All lower coefficients are kept in an explicit finite constant. The
approximation is uniform throughout the full input interval `[0,N]`.
No differentiability or asymptotic notation is needed for this step.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

open Polynomial
open scoped BigOperators

/-- The sum of the absolute values of the coefficients below the leading term. -/
def lowerCoefficientMass (polynomial : Polynomial ℝ) : ℝ :=
  ∑ degree ∈ Finset.range polynomial.natDegree, |polynomial.coeff degree|

/-- Paper: thm:automatic-orbit. The explicit lower-coefficient constant
is nonnegative. -/
theorem lowerCoefficientMass_nonneg (polynomial : Polynomial ℝ) :
    0 ≤ lowerCoefficientMass polynomial :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Paper: thm:automatic-orbit. Subtracting the leading term leaves
exactly the sum of the lower monomials. -/
theorem polynomial_sub_leading_eq_sum (polynomial : Polynomial ℝ) (x : ℝ) :
    polynomial.eval x - polynomial.leadingCoeff * x ^ polynomial.natDegree =
      ∑ degree ∈ Finset.range polynomial.natDegree, polynomial.coeff degree * x ^ degree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]
  ring

/-- Paper: thm:automatic-orbit. The lower terms are uniformly bounded
by the coefficient mass times `N^(d-1)` on the full input interval. -/
theorem polynomial_sub_leading_bound (polynomial : Polynomial ℝ)
    (N x : ℝ) (hN : 1 ≤ N) (hx : 0 ≤ x) (hxN : x ≤ N) :
    |polynomial.eval x - polynomial.leadingCoeff * x ^ polynomial.natDegree| ≤
      lowerCoefficientMass polynomial * N ^ (polynomial.natDegree - 1) := by
  rw [polynomial_sub_leading_eq_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [lowerCoefficientMass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro degree hdegree
  have hsmall : degree ≤ polynomial.natDegree - 1 := by
    have hlt := Finset.mem_range.mp hdegree
    omega
  rw [abs_mul, abs_pow, abs_of_nonneg hx]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ hx hxN degree).trans (pow_le_pow_right₀ hN hsmall)

/-- Paper: thm:automatic-orbit. The normalized polynomial differs
from its leading monomial by at most the explicit coefficient mass
per unit ambient scale, uniformly including `x=0`. -/
theorem polynomial_leading_normalized_bound (polynomial : Polynomial ℝ)
    (hdegree : 1 ≤ polynomial.natDegree) (N x : ℝ)
    (hN : 1 ≤ N) (hx : 0 ≤ x) (hxN : x ≤ N) :
    |polynomial.eval x / N ^ polynomial.natDegree -
        polynomial.leadingCoeff * (x / N) ^ polynomial.natDegree| ≤
      lowerCoefficientMass polynomial / N := by
  have hNpositive : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hNzero : N ≠ 0 := hNpositive.ne'
  have hNpower : 0 < N ^ polynomial.natDegree := pow_pos hNpositive _
  have hidentity : polynomial.eval x / N ^ polynomial.natDegree -
      polynomial.leadingCoeff * (x / N) ^ polynomial.natDegree =
      (polynomial.eval x - polynomial.leadingCoeff * x ^ polynomial.natDegree) /
        N ^ polynomial.natDegree := by rw [div_pow]; ring
  have hpower : N ^ polynomial.natDegree = N ^ (polynomial.natDegree - 1) * N := by
    conv_lhs => rw [← Nat.sub_add_cancel hdegree]
    rw [pow_succ]
  rw [hidentity, abs_div, abs_of_pos hNpower]
  calc
    _ ≤ (lowerCoefficientMass polynomial * N ^ (polynomial.natDegree - 1)) /
        N ^ polynomial.natDegree :=
      div_le_div_of_nonneg_right (polynomial_sub_leading_bound polynomial N x hN hx hxN)
        hNpower.le
    _ = _ := by
      rw [hpower]
      field_simp [hNzero, pow_ne_zero (polynomial.natDegree - 1) hNzero] <;> ring

/-- Paper: thm:automatic-orbit. A single positive constant works for
every ambient scale and every input in the entire initial interval. -/
theorem polynomial_leading_approximation (polynomial : Polynomial ℝ)
    (hdegree : 1 ≤ polynomial.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ N x : ℝ, 1 ≤ N → 0 ≤ x → x ≤ N →
      |polynomial.eval x / N ^ polynomial.natDegree -
          polynomial.leadingCoeff * (x / N) ^ polynomial.natDegree| ≤ C / N := by
  refine ⟨lowerCoefficientMass polynomial + 1,
    add_pos_of_nonneg_of_pos (lowerCoefficientMass_nonneg polynomial) zero_lt_one, ?_⟩
  intro N x hN hx hxN
  apply (polynomial_leading_normalized_bound polynomial hdegree N x hN hx hxN).trans
  exact div_le_div_of_nonneg_right (by linarith) (le_trans zero_le_one hN)

/-- Paper: thm:automatic-orbit. The approximation holds for the actual
integer polynomial values and its original integer leading coefficient
and degree, with one constant independent of all input and scale choices. -/
theorem integer_polynomial_leading_approximation (polynomial : Polynomial ℤ)
    (hdegree : 1 ≤ polynomial.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (input : ℤ), 1 ≤ N → 0 ≤ input → (input : ℝ) ≤ N →
      |(↑(polynomial.eval input) : ℝ) / N ^ polynomial.natDegree -
          (polynomial.leadingCoeff : ℝ) * ((input : ℝ) / N) ^ polynomial.natDegree| ≤ C / N := by
  let realPolynomial := polynomial.map (Int.castRingHom ℝ)
  have hcast : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdegreeMap : realPolynomial.natDegree = polynomial.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hcast polynomial
  have hleadingMap : realPolynomial.leadingCoeff = (polynomial.leadingCoeff : ℝ) :=
    Polynomial.leadingCoeff_map_of_injective hcast polynomial
  obtain ⟨C, hC, hbound⟩ := polynomial_leading_approximation realPolynomial
    (hdegreeMap.symm ▸ hdegree)
  refine ⟨C, hC, ?_⟩
  intro N input hN hinput hinputN
  have h := hbound N (input : ℝ) hN (by exact_mod_cast hinput) hinputN
  change |(polynomial.map (Int.castRingHom ℝ)).eval ((Int.castRingHom ℝ) input) /
      N ^ realPolynomial.natDegree -
      realPolynomial.leadingCoeff * ((input : ℝ) / N) ^ realPolynomial.natDegree| ≤ C / N at h
  rw [Polynomial.eval_map_apply, Int.coe_castRingHom, hdegreeMap, hleadingMap] at h
  exact h

end

end GelfondSarnak.Automata
