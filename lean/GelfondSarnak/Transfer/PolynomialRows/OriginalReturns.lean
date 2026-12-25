module

public import GelfondSarnak.Transfer.PolynomialRows.WeightMovement

@[expose] public section

/-! The selected exact identities transfer every surviving return back to all original rows. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The selected original identities transfer returns to an original row,
with the actual finite coefficient cost and unamplified original error. -/
theorem RowRepresentation.original_circle_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (a : κ) (ha : 1 ≤ order a)
    {multiplier : ℕ} (hdiv : representation.denominator ∣ multiplier) (n : ℤ)
    {C delta : ℝ} (hC : 0 ≤ C) (hdelta : 0 ≤ delta)
    (hcoefficient : ∀ v, |(rescaledCoefficient representation.denominator 0 (order v)
      (representation.coefficient a v) : ℝ)| ≤ C)
    (hreturns : ∀ v ∈ active, order a ≤ order v →
      circleNorm ((multiplier : ℝ) * (normalizedRow rows order representation.denominator v).eval (n : ℝ)) ≤ delta) :
    circleNorm ((multiplier : ℝ) * (rows a).eval (n : ℝ)) ≤
      (Fintype.card κ : ℝ) * C * delta + (multiplier : ℝ) * |(representation.error a).eval (n : ℝ)| := by
  have hid := representation.normalized_identity a 0 ha
  simp only [pow_zero, inv_one, C_1, one_mul, Nat.zero_add, pow_one] at hid
  have hh := integer_polynomial_combination_uniform_bound (rows a)
    (normalizedRow rows order representation.denominator)
    (fun v => rescaledCoefficient representation.denominator 0 (order v) (representation.coefficient a v))
    (representation.integerPart a) (Polynomial.C ((representation.denominator : ℝ)⁻¹) * representation.error a)
    representation.denominator_pos hdiv hid n hC hdelta hcoefficient (fun v hv => ?_)
  · apply hh.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg multiplier)
    simpa only [pow_one] using normalized_error_eval_le (representation.error a) representation.denominator_pos 1 (n : ℝ)
  · have hactive : v ∈ active := by
      by_contra hn
      exact hv (by simp [rescaledCoefficient, representation.coefficient_supported a v hn])
    have horder : order a ≤ order v := by
      by_contra hn
      exact hv (by simp [rescaledCoefficient, representation.coefficient_ordered a v (by omega)])
    exact hreturns v hactive horder

/-- Each cleared integer prefactor uses exactly one of the original
first-order or higher-order constraint returns. -/
theorem ConstraintReturns.prefactor_return {κ : Type*} {order : κ → ℕ}
    {linear d M : ℕ} {value radius : κ → ℝ}
    (returns : ConstraintReturns order linear d M value radius)
    (hM : 1 ≤ M) (hMD : M ∣ d ^ 2) (a : κ) {k : ℕ} (hk : 1 ≤ k) (hka : k ≤ order a) :
    circleNorm ((constraintPrefactor linear d M k : ℝ) * value a) ≤ radius a := by
  rw [constraintPrefactor_cast hM hMD hk]
  split_ifs with hk1
  · exact returns.1 a
  · have hh := returns.2 a k (by omega) hka
    convert hh using 1 <;> congr 1 <;> ring

/-- Paper: b:sp-move.
The original triangular identities recover each original-row constraint
from the genuine surviving-row constraints. Its radius remains the one
assigned to the original row, including rows removed earlier. -/
theorem original_return_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (a : κ)
    (ha : 1 ≤ order a) {linear d M k : ℕ} (hk : 1 ≤ k) (hka : k ≤ order a)
    (hM : 1 ≤ M) (hlinear : constraintDenominator degree representation.denominator ∣ linear)
    (hsquare : M * constraintDenominator degree representation.denominator ∣ d ^ 2)
    (n : ℤ) {N C : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hcoefficient : ∀ v, |(rescaledCoefficient representation.denominator 0 (order v)
      (representation.coefficient a v) : ℝ)| ≤ C)
    (returns : ConstraintReturns (fun v : active => order v) linear d M
      (fun v : active => (normalizedRow rows order representation.denominator v).eval (n : ℝ))
      (fun v : active => N ^ (-((weightH degree * order v : ℕ) : ℝ)))) :
    circleNorm ((constraintPrefactor linear d M k : ℝ) * (rows a).eval (n : ℝ)) ≤
      (Fintype.card κ : ℝ) * C * N ^ (-((weightH degree * order a : ℕ) : ℝ)) +
        (constraintPrefactor linear d M k : ℝ) * |(representation.error a).eval (n : ℝ)| := by
  have hdenominator : representation.denominator ∣ constraintDenominator degree representation.denominator := by
    simpa only [pow_one, constraintDenominator] using pow_dvd_pow representation.denominator (show 1 ≤ degree + 2 by omega)
  apply representation.original_circle_bound a ha
    (hdenominator.trans (constraintPrefactor_dvd hlinear hsquare hk)) n hC
    (Real.rpow_nonneg (zero_le_one.trans hN) _) hcoefficient
  intro v hv horder
  have hh := returns.prefactor_return hM ((dvd_mul_right M _).trans hsquare) ⟨v, hv⟩ hk (hka.trans horder)
  exact hh.trans (assigned_radius_mono degree horder hN)

end
end GelfondSarnak.Transfer.PolynomialRows
