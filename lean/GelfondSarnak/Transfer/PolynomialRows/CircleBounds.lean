module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintSupport

@[expose] public section

/-! Integer row identities transfer original circle returns while retaining exact rational clearing
and error costs. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-avoid, b:sp-move. An actual integer-polynomial row identity
transfers circle returns with its exact coefficient sum and original error. The
rational part is killed by divisibility at the original integer argument. -/
theorem integer_polynomial_combination_circle_bound {κ : Type*} [Fintype κ]
    (P : ℝ[X]) (rows : κ → ℝ[X]) (coefficient : κ → ℤ) (J : ℤ[X]) (E : ℝ[X])
    {denominator multiplier : ℕ} (hdenominator : 1 ≤ denominator) (hdiv : denominator ∣ multiplier)
    (hidentity : P = (∑ a, C (coefficient a : ℝ) * rows a) +
      C ((denominator : ℝ)⁻¹) * J.map (Int.castRingHom ℝ) + E) (n : ℤ) :
    circleNorm ((multiplier : ℝ) * P.eval (n : ℝ)) ≤
      (∑ a, |(coefficient a : ℝ)| * circleNorm ((multiplier : ℝ) * (rows a).eval (n : ℝ))) +
        (multiplier : ℝ) * |E.eval (n : ℝ)| := by
  have hrational := rational_integerPart_circleNorm_zero J hdenominator hdiv n
  have he : (multiplier : ℝ) * P.eval (n : ℝ) =
      (∑ a, (coefficient a : ℝ) * ((multiplier : ℝ) * (rows a).eval (n : ℝ))) +
      (multiplier : ℝ) * (C ((denominator : ℝ)⁻¹) * J.map (Int.castRingHom ℝ)).eval (n : ℝ) +
      (multiplier : ℝ) * E.eval (n : ℝ) := by
    rw [hidentity]
    simp only [eval_add, eval_finsetSum, eval_mul, eval_C]
    rw [mul_add, mul_add, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  apply (circleNorm_add_le _ _).trans
  apply add_le_add
  · apply (circleNorm_add_le _ _).trans
    rw [hrational, add_zero]
    apply (circleNorm_sum_le Finset.univ _).trans
    apply Finset.sum_le_sum
    intro a _
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      GelfondSarnak.circleNorm_int_mul_le (coefficient a) ((multiplier : ℝ) * (rows a).eval (n : ℝ))
  · simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg multiplier : (0 : ℝ) ≤ _)] using
      circleNorm_le_abs ((multiplier : ℝ) * E.eval (n : ℝ))

/-- A triangular integer expansion pays only the original finite row
count and its actual common coefficient bound. -/
theorem integer_polynomial_combination_uniform_bound {κ : Type*} [Fintype κ]
    (P : ℝ[X]) (rows : κ → ℝ[X]) (coefficient : κ → ℤ) (J : ℤ[X]) (E : ℝ[X])
    {denominator multiplier : ℕ} (hdenominator : 1 ≤ denominator) (hdiv : denominator ∣ multiplier)
    (hidentity : P = (∑ a, C (coefficient a : ℝ) * rows a) +
      C ((denominator : ℝ)⁻¹) * J.map (Int.castRingHom ℝ) + E) (n : ℤ)
    {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 ≤ delta)
    (hcoefficient : ∀ a, |(coefficient a : ℝ)| ≤ C)
    (hreturns : ∀ a, coefficient a ≠ 0 → circleNorm ((multiplier : ℝ) * (rows a).eval (n : ℝ)) ≤ delta) :
    circleNorm ((multiplier : ℝ) * P.eval (n : ℝ)) ≤
      (Fintype.card κ : ℝ) * C * delta + (multiplier : ℝ) * |E.eval (n : ℝ)| := by
  apply (integer_polynomial_combination_circle_bound P rows coefficient J E hdenominator hdiv hidentity n).trans
  apply add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _a : κ, C * delta := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : coefficient a = 0
      · simp only [ha, Int.cast_zero, abs_zero, zero_mul]
        exact mul_nonneg hC hdelta
      · exact mul_le_mul (hcoefficient a) (hreturns a ha) (circleNorm_nonneg _) hC
    _ = _ := by simp; ring

/-- Paper: b:sp-avoid, b:sp-move.
Every actual normalized derivative model transfers only higher-order
surviving returns; the original row order and support are retained. -/
theorem DerivativeExpansion.circle_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    {degree denominator : ℕ} {v : κ} {l : ℕ}
    (expansion : DerivativeExpansion rows order active degree denominator v l)
    (hdenominator : 1 ≤ denominator) {multiplier : ℕ}
    (hdiv : constraintDenominator degree denominator ∣ multiplier) (n : ℤ)
    {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 ≤ delta)
    (hcoefficient : ∀ a, |(expansion.coefficient a : ℝ)| ≤ C)
    (hreturns : ∀ a ∈ active, order v + l ≤ order a →
      circleNorm ((multiplier : ℝ) * (normalizedRow rows order denominator a).eval (n : ℝ)) ≤ delta) :
    circleNorm ((multiplier : ℝ) * (hasseDeriv l (normalizedRow rows order denominator v)).eval (n : ℝ)) ≤
      (Fintype.card κ : ℝ) * C * delta + (multiplier : ℝ) * |expansion.error.eval (n : ℝ)| := by
  apply integer_polynomial_combination_uniform_bound _ _ _ _ _
    (by unfold constraintDenominator; exact Nat.one_le_pow _ _ (by omega)) hdiv expansion.identity n hC hdelta hcoefficient
  intro a ha
  have hactive : a ∈ active := by
    by_contra hn
    exact ha (expansion.coefficient_supported a hn)
  have horder : order v + l ≤ order a := by
    by_contra hn
    exact ha (expansion.coefficient_ordered a (by omega))
  exact hreturns a hactive horder

end
end GelfondSarnak.Transfer.PolynomialRows
