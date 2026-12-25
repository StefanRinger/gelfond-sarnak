module

public import GelfondSarnak.Transfer.PolynomialRows.ActualMovement

@[expose] public section

/-! Concrete polynomial evaluations identify the product support and circle-coordinate movement. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The actual weight at an original polynomial argument supplies precisely
the normalized polynomial returns used in the Taylor movement estimate. -/
theorem constraint_polynomial_weight_support {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (degree denominator D M : ℕ)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2)
    {N : ℝ} (hN : 0 < N) (n : ℤ) (u : ℕ)
    (hsupport : (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).weight
      (constraintRadius order degree N) (fun a => (rows a).eval (n : ℝ)) (fun _ => 0) u ≠ 0) :
    ConstraintReturns order (constraintDenominator degree denominator * u)
      (constraintDenominator degree denominator * D * u) M
      (fun a => (normalizedRow rows order denominator a).eval (n : ℝ))
      (fun a => N ^ (-((weightH degree * order a : ℕ) : ℝ))) := by
  simpa only [normalizedRow_eval] using constraint_weight_support order degree denominator D M hdenominator hD hM
    horderPos horder hMD hN (fun a => (rows a).eval (n : ℝ)) u hsupport

/-- The actual coordinate difference is exactly the normalized polynomial
difference with the cleared integer prefactor. -/
theorem constraint_polynomial_coordinate_change {κ : Type*}
    (rows : κ → ℝ[X]) (order : κ → ℕ) (degree denominator D M : ℕ)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2)
    (n w : ℤ) (u : ℕ) (a : ConstraintLabel order) :
    let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
    ‖data.coordinate (fun v => (rows v).eval ((n + w : ℤ) : ℝ)) (fun _ => 0) u a -
      data.coordinate (fun v => (rows v).eval (n : ℝ)) (fun _ => 0) u a‖ =
      circleNorm ((constraintPrefactor (constraintDenominator degree denominator * u)
        (constraintDenominator degree denominator * D * u) M (a.2.val + 1) : ℝ) *
          ((normalizedRow rows order denominator a.1).eval ((n : ℝ) + (w : ℝ)) -
            (normalizedRow rows order denominator a.1).eval (n : ℝ))) := by
  dsimp only
  rw [constraint_coordinate_prefactor, constraint_coordinate_prefactor]
  simp only [normalizedRow_eval, Int.cast_add]
  change ‖(((_ : ℝ) : UnitAddCircle) - ((_ : ℝ) : UnitAddCircle))‖ = ‖((_ : ℝ) : UnitAddCircle)‖
  congr 1
  rw [← AddCircle.coe_sub]
  congr 1
  ring

end
end GelfondSarnak.Transfer.PolynomialRows
