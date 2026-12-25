module

public import GelfondSarnak.Transfer.PolynomialRows.DerivativeBounds

@[expose] public section

/-! Support of the genuine product weight yields every required original normalized-row return. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The two original constraint families, with all assigned higher orders present. -/
def ConstraintReturns {κ : Type*} (order : κ → ℕ) (linear d M : ℕ)
    (value radius : κ → ℝ) : Prop :=
  (∀ a, circleNorm ((linear : ℝ) * value a) ≤ radius a) ∧
    ∀ a k, 2 ≤ k → k ≤ order a → circleNorm ((d : ℝ) ^ k * value a / M) ≤ radius a

/-- Every nonzero product weight lies in the support of each actual coordinate. -/
theorem row_weight_support {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (radius : ι → ℝ) (hradius : ∀ i, 0 < radius i)
    (value : κ → ℝ) (target : ι → ℝ) (u : ℤ)
    (hsupport : data.weight radius value target u ≠ 0) (i : ι) :
    ‖data.coordinate value target u i‖ ≤ radius i :=
  (Drawing.norm_lt_of_circleTent_ne_zero (hradius i) _
    (tent_ne_zero_of_productTentWeight_ne_zero radius _ hsupport i)).le

/-- Paper: b:sp-avoid.
The actual polynomial-transfer weight support supplies all first-order
and higher-order normalized returns with the original assigned radius. -/
theorem constraint_weight_support {κ : Type*} [Fintype κ]
    (order : κ → ℕ) (degree denominator D M : ℕ)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2)
    {N : ℝ} (hN : 0 < N) (value : κ → ℝ) (u : ℕ)
    (hsupport : (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).weight
      (constraintRadius order degree N) value (fun _ => 0) u ≠ 0) :
    ConstraintReturns order (constraintDenominator degree denominator * u)
      (constraintDenominator degree denominator * D * u) M
      (fun a => value a / (denominator : ℝ) ^ order a)
      (fun a => N ^ (-((weightH degree * order a : ℕ) : ℝ))) := by
  let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
  have hnorm (i : ConstraintLabel order) := row_weight_support data _
    (constraintRadius_pos order degree hN) value (fun _ => 0) (u : ℤ) hsupport i
  constructor
  · intro a
    let i : ConstraintLabel order := ⟨a, ⟨0, by have := horderPos a; omega⟩⟩
    have hh := hnorm i
    rw [constraintCoordinates_coordinate] at hh
    simp only [i, Nat.cast_mul, Int.cast_natCast, ite_true, Nat.cast_zero,
      constraintRadius, data] at hh ⊢
    exact hh
  · intro a k hk hka
    let i : ConstraintLabel order := ⟨a, ⟨k - 1, by omega⟩⟩
    have hh := hnorm i
    rw [constraintCoordinates_coordinate] at hh
    have hne : ¬ k - 1 = 0 := by omega
    have he : k - 1 + 1 = k := by omega
    simp only [i, hne, ite_false, he, Nat.cast_mul, Int.cast_natCast, constraintRadius, data] at hh ⊢
    exact hh

end
end GelfondSarnak.Transfer.PolynomialRows
