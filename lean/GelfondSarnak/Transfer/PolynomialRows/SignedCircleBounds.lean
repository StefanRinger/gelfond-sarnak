module

public import GelfondSarnak.Transfer.PolynomialRows.ShiftedReturns

@[expose] public section

/-! Signed Taylor monomials preserve the exact integer-denominator circle bounds. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The original integer-polynomial circle bound also holds for signed
integer prefactors, with their actual absolute-value error cost. -/
theorem signed_integer_polynomial_combination_bound {κ : Type*} [Fintype κ]
    (P : ℝ[X]) (rows : κ → ℝ[X]) (coefficient : κ → ℤ) (J : ℤ[X]) (E : ℝ[X])
    {denominator : ℕ} (hdenominator : 1 ≤ denominator) (multiplier : ℤ)
    (hdiv : (denominator : ℤ) ∣ multiplier)
    (hidentity : P = (∑ a, C (coefficient a : ℝ) * rows a) +
      C ((denominator : ℝ)⁻¹) * J.map (Int.castRingHom ℝ) + E) (n : ℤ)
    {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 ≤ delta)
    (hcoefficient : ∀ a, |(coefficient a : ℝ)| ≤ C)
    (hreturns : ∀ a, coefficient a ≠ 0 → circleNorm ((multiplier : ℝ) * (rows a).eval (n : ℝ)) ≤ delta) :
    circleNorm ((multiplier : ℝ) * P.eval (n : ℝ)) ≤
      (Fintype.card κ : ℝ) * C * delta + |(multiplier : ℝ)| * |E.eval (n : ℝ)| := by
  have hdivNat : denominator ∣ multiplier.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  have hh := integer_polynomial_combination_uniform_bound P rows coefficient J E hdenominator hdivNat hidentity n
    hC hdelta hcoefficient (fun a ha => by simpa only [circleNorm_natAbs_mul] using hreturns a ha)
  rw [circleNorm_natAbs_mul] at hh
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hh

/-- Paper: b:sp-move.
An actual normalized derivative expansion may be multiplied by the
signed Taylor monomial `prefactor * w^l`; the rational part still vanishes
on the original integer argument. -/
theorem DerivativeExpansion.shifted_circle_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    {degree denominator : ℕ} {v : κ} {l : ℕ}
    (expansion : DerivativeExpansion rows order active degree denominator v l)
    (hdenominator : 1 ≤ denominator) {prefactor : ℕ}
    (hdiv : constraintDenominator degree denominator ∣ prefactor) (n w : ℤ)
    {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 ≤ delta)
    (hcoefficient : ∀ a, |(expansion.coefficient a : ℝ)| ≤ C)
    (hreturns : ∀ a ∈ active, order v + l ≤ order a →
      circleNorm ((prefactor : ℝ) * (w : ℝ) ^ l *
        (normalizedRow rows order denominator a).eval (n : ℝ)) ≤ delta) :
    circleNorm ((prefactor : ℝ) * (w : ℝ) ^ l *
      (hasseDeriv l (normalizedRow rows order denominator v)).eval (n : ℝ)) ≤
      (Fintype.card κ : ℝ) * C * delta +
        (prefactor : ℝ) * |(w : ℝ)| ^ l * |expansion.error.eval (n : ℝ)| := by
  have hdivInt : (constraintDenominator degree denominator : ℤ) ∣ (prefactor : ℤ) * w ^ l :=
    dvd_mul_of_dvd_left (by exact_mod_cast hdiv) _
  have hh := signed_integer_polynomial_combination_bound _ _ _ _ _
    (by unfold constraintDenominator; exact Nat.one_le_pow _ _ (by omega)) ((prefactor : ℤ) * w ^ l)
    hdivInt expansion.identity n hC hdelta hcoefficient (fun a ha => ?_)
  · simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg prefactor : (0 : ℝ) ≤ _)] using hh
  · have hactive : a ∈ active := by
      by_contra hn
      exact ha (expansion.coefficient_supported a hn)
    have horder : order v + l ≤ order a := by
      by_contra hn
      exact ha (expansion.coefficient_ordered a (by omega))
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow] using hreturns a hactive horder

end
end GelfondSarnak.Transfer.PolynomialRows
