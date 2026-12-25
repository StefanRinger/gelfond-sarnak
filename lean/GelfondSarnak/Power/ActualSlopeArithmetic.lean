import GelfondSarnak.Power.Separation
import GelfondSarnak.Power.SameBaseSlopeSeparation
import GelfondSarnak.Drawing.Lower.LocalTests

/-! # Exact arithmetic of the original power lower-slope tests

The denominators are the actual local radix powers. The selected target
height is the prescribed prime-factor separation height. Every position
in the selected group and base is retained, so its far tests have the
original strict eight-height gap.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer
open Targets

/-- Paper: b:sp-marg, b:sp-mix. Every actual local denominator
is positive, and its full original lower-height range divides the same
common modulus. This uses the actual LocalGrid divisibility clause. -/
theorem actual_lower_denominator_properties {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (label : LocalLabel shape) (height : ℕ) :
    0 < localBaseRadix fixed epsilon N label.2.1 ^ height ∧
      (height ≤ grid.lowerHeight label.2.1 →
        localBaseRadix fixed epsilon N label.2.1 ^ height ∣ grid.commonModulus) := by
  have hradix : 0 < localBaseRadix fixed epsilon N label.2.1 := by
    unfold localBaseRadix
    exact pow_pos (by have := shape.base_ge_two label.2.1; omega) _
  refine ⟨pow_pos hradix height, ?_⟩
  intro hheight
  exact (pow_dvd_pow _ hheight).trans (grid.lowerModulus_dvd label.2.1)

/-- Paper: b:sp-marg, b:sp-mix. The actual selected target
modulus is positive and divides the unchanged common modulus, including
when the selected height is smaller than the original lower height. -/
theorem actual_target_modulus_properties {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) :
    0 < grid.targetModulus ∧ grid.targetModulus ∣ grid.commonModulus := by
  have h := actual_lower_denominator_properties grid fixed.reference grid.retainedHeight
  rw [Drawing.localBaseRadix_reference fixed epsilon N] at h
  exact ⟨h.1, h.2 grid.retainedHeight_le⟩

/-- Paper: b:mb-powerseparation, b:sp-mix. The actual same-group
mixed rational form cannot cancel. A foreign representative uses the
common logarithmic prime-factor separation; the selected representative
uses the original far-height condition and the full retained position
fiber. Both signed eighth-power frequency ranges are unchanged. -/
theorem actual_power_mixed_noncancellation {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hQ : 2 ≤ localRadix fixed epsilon N)
    (hindependent : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hretained : ∀ label : LocalLabel shape, label.1 = fixed.reference.1 →
      label.2.1 = fixed.reference.2.1 → label ∈ fixed.retained)
    (htarget : grid.retainedHeight =
      powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1))
    (label : LocalLabel shape) (height : ℕ)
    (hgroup : label.1 = fixed.reference.1) (hfar : ¬ LocalNear grid label height)
    {k l : ℤ} (hl : l ≠ 0)
    (hkBound : |(k : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ (8 : ℕ))
    (hlBound : |(l : ℝ)| ≤ (localRadix fixed epsilon N : ℝ) ^ (8 : ℕ)) :
    (k : ℝ) / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height +
      (l : ℝ) / (grid.targetModulus : ℝ) ≠ 0 := by
  by_cases hbase : label.2.1 = fixed.reference.2.1
  · have hselected : localBaseRadix fixed epsilon N label.2.1 =
        localRadix fixed epsilon N := by
      rw [hbase]
      exact Drawing.localBaseRadix_reference fixed epsilon N
    have hheight : 8 < |(height : ℤ) - (grid.retainedHeight : ℤ)| :=
      lt_of_not_ge (fun hnear => hfar ⟨hretained label hgroup hbase, hnear⟩)
    simpa only [hselected, LocalGrid.targetModulus, Nat.cast_pow] using
      same_base_power_mixed_nonzero hQ height grid.retainedHeight hheight hl hkBound hlBound
  · let selectedExponent : ℕ :=
      (Int.floor (epsilon * (Real.log N /
        Real.log (shape.base fixed.reference.2.1 : ℝ)))).toNat
    let baseExponent : ℕ := (Int.floor
      (Real.log (localRadix fixed epsilon N : ℝ) / Real.log (shape.base label.2.1 : ℝ))).toNat
    have hradix : localRadix fixed epsilon N =
        shape.base fixed.reference.2.1 ^ selectedExponent := rfl
    have hselectedPositive : 0 < selectedExponent := by
      by_contra hnot
      have hzero : selectedExponent = 0 := by omega
      rw [hradix, hzero, pow_zero] at hQ
      omega
    have hdenominator : localBaseRadix fixed epsilon N label.2.1 ^ height =
        shape.base label.2.1 ^ (baseExponent * height) := by
      change (shape.base label.2.1 ^ baseExponent) ^ height = _
      exact (pow_mul _ _ _).symm
    have hnonzero := foreign_power_mixed_nonzero shape.base shape.base_ge_two
      fixed.reference.2.1 hindependent label.2.1 hbase (baseExponent * height)
      selectedExponent hselectedPositive hl
      (by simpa only [← hradix] using hkBound)
      (by simpa only [← hradix] using hlBound)
    simpa only [← hdenominator, ← hradix, ← htarget,
      LocalGrid.targetModulus, Nat.cast_pow] using hnonzero

end GelfondSarnak.PowerTransfer
