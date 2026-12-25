module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintMultipliers

@[expose] public section

/-! The exact independent-row interface for all original polynomial-transfer constraints. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- One row contributes each coordinate order from one through its assigned order. -/
abbrev ConstraintLabel {κ : Type*} (order : κ → ℕ) := Σ a : κ, Fin (order a)

/-- Paper: b:sp-avoid.
The actual two constraint families form independent row/order coordinates
with the positive integer multipliers proved above. -/
def constraintCoordinates {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2) : RowCoordinates (ConstraintLabel order) κ where
  row := fun a => a.1
  order := fun a => a.2.val + 1
  order_pos := by intro a; omega
  distinct := by
    rintro ⟨a, k⟩ ⟨b, l⟩ h
    have hab : a = b := congrArg Prod.fst h
    subst b
    have hkl := congrArg Prod.snd h
    have he : k = l := Fin.ext (by simpa only [Nat.add_right_cancel_iff] using hkl)
    subst l
    rfl
  multiplier := fun a => if a.2.val = 0 then linearConstraintMultiplier degree denominator (order a.1)
    else higherConstraintMultiplier degree denominator D M (order a.1) (a.2.val + 1)
  multiplier_pos := by
    intro a
    split_ifs with ha
    · exact linearConstraintMultiplier_pos degree denominator _ hdenominator (horder a.1)
    · exact higherConstraintMultiplier_pos degree denominator D M _ _ hdenominator hD hM
        (horder a.1) (by omega) hMD

/-- The coordinate count is exactly the sum of original row orders. -/
theorem constraintLabel_card {κ : Type*} [Fintype κ] (order : κ → ℕ) :
    Fintype.card (ConstraintLabel order) = ∑ a, order a := by
  simp [ConstraintLabel, Fintype.card_sigma]

/-- Every constraint order lies below the original local degree. -/
theorem constraintCoordinates_order {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2) (a : ConstraintLabel order) :
    (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).order a ≤ degree := by
  have ha := a.2.isLt
  have hh := horder a.1
  change a.2.val + 1 ≤ degree
  omega

/-- All actual multipliers share the paper's common highest-order bound. -/
theorem constraintCoordinates_multiplier_le {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdegree : 1 ≤ degree)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2) (a : ConstraintLabel order) :
    (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).multiplier a ≤
      (constraintDenominator degree denominator * D) ^ degree := by
  change (if a.2.val = 0 then _ else _) ≤ _
  split_ifs
  · exact linearConstraintMultiplier_le degree denominator D _ hdegree hdenominator hD
  · exact higherConstraintMultiplier_le degree denominator D M _ _ hdenominator hD
      (by have := a.2.isLt; have := horder a.1; omega)

/-- The first coordinate is exactly `b' u L_v`. -/
theorem linearConstraint_coordinate (degree denominator order : ℕ)
    (hdenominator : 1 ≤ denominator) (horder : order ≤ degree) (value u : ℝ) :
    (linearConstraintMultiplier degree denominator order : ℝ) * value * u =
      (constraintDenominator degree denominator : ℝ) * u * (value / (denominator : ℝ) ^ order) := by
  rw [linearConstraintMultiplier_cast degree denominator order hdenominator horder]
  ring

/-- The higher coordinate is exactly `d^k L_v/M_b`, where `d=b'D₀u`. -/
theorem higherConstraint_coordinate (degree denominator D M order k : ℕ)
    (hdenominator : 1 ≤ denominator) (hM : 1 ≤ M)
    (horder : order ≤ degree) (hk : 2 ≤ k) (hMD : M ∣ D ^ 2) (value u : ℝ) :
    (higherConstraintMultiplier degree denominator D M order k : ℝ) * value * u ^ k =
      ((constraintDenominator degree denominator : ℝ) * D * u) ^ k *
        (value / (denominator : ℝ) ^ order) / M := by
  rw [higherConstraintMultiplier_cast degree denominator D M order k hdenominator hM horder hk hMD]
  rw [mul_pow]
  ring

/-- Paper: b:sp-avoid.
The common weight's actual circle coordinates agree exactly with the
paper's first and higher constraint families on the original rows. -/
theorem constraintCoordinates_coordinate {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2)
    (value : κ → ℝ) (u : ℤ) (a : ConstraintLabel order) :
    (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).coordinate value (fun _ => 0) u a =
      ((if a.2.val = 0 then
        (constraintDenominator degree denominator : ℝ) * u * (value a.1 / (denominator : ℝ) ^ order a.1)
      else ((constraintDenominator degree denominator : ℝ) * D * u) ^ (a.2.val + 1) *
        (value a.1 / (denominator : ℝ) ^ order a.1) / M : ℝ) : UnitAddCircle) := by
  unfold RowCoordinates.coordinate constraintCoordinates
  simp only [sub_zero]
  split_ifs with ha
  · rw [ha]
    simp only [zero_add, pow_one]
    congr 1
    exact linearConstraint_coordinate degree denominator _ hdenominator (horder a.1) _ _
  · congr 1
    exact higherConstraint_coordinate degree denominator D M _ _ hdenominator hM (horder a.1) (by omega) hMD _ _

end
end GelfondSarnak.Transfer.PolynomialRows
