import GelfondSarnak.Power.ActualLowerSlopeChoice
import GelfondSarnak.Transfer.PolynomialFixedSelection

/-! # A common threshold for actual power lower slopes

The finite height cap and the small-ball size budget are discharged by the literal rounded-grid
estimates at any fixed positive epsilon. The threshold precedes the actual LocalGrid, its modulus,
all data and the eventual slope choice. This does not supply the remaining root, affine-form or
retained-offset tests of the power preparation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter

namespace GelfondSarnak.PowerTransfer
open Targets Parameters TestGeometry Transfer

/-- Paper: b:sp-marg, b:sp-mix. For every fixed positive local
epsilon, the complete original lower-slope family has a common eventual
choice on every actual rounded grid. The threshold is chosen before its
modulus and before every original data measure. -/
theorem eventually_actual_power_local_slopes {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hindependent : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hretained : ∀ label : LocalLabel shape, label.1 = fixed.reference.1 →
      label.2.1 = fixed.reference.2.1 → label ∈ fixed.retained) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a =
        ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      grid.retainedHeight =
        powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1) →
      ∃ slope : Fin shape.groups → ℝ,
        (∀ group, slope group ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
        (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
        ∀ (count : ℕ) (data : LocalData shape count),
          LocalSlopeTests grid data (fun _ _ label => slope label.1) := by
  let H := retainedHeightCap epsilon fixed.windowLength
  let budget : ℝ := 24 * (Fintype.card (LocalLabel shape) : ℝ) * H
  filter_upwards [eventual_family_radix_bounds shape.base shape.base_ge_two
      fixed.reference.2.1 hepsilon,
    eventually_constant_le_rpow (by positivity : 0 < epsilon / 2) (budget + 1),
    eventually_polynomial_lowerHeight_cap fixed hepsilon] with N hradix hgrowth hheight
  have hselected := hradix fixed.reference.2.1
  rw [repeatedRadix_selected (shape.base_ge_two fixed.reference.2.1),
    ← localRadix_eq_selected] at hselected
  have hQ : 2 ≤ localRadix fixed epsilon N := by have := hselected.2.2.1; omega
  have hQr : (1 : ℝ) ≤ localRadix fixed epsilon N := by exact_mod_cast (by omega : 1 ≤ localRadix fixed epsilon N)
  have hQpower : (localRadix fixed epsilon N : ℝ) ≤
      (localRadix fixed epsilon N : ℝ) ^ (10 : ℕ) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ hQr (by decide : 1 ≤ (10 : ℕ))
  have hbudget : budget < (localRadix fixed epsilon N : ℝ) ^ (10 : ℕ) := by
    have hlarge := hgrowth.trans hselected.1
    linarith
  intro grid hlower htarget
  exact exists_actual_power_local_slopes grid hQ (hheight grid hlower)
    hindependent hretained htarget hbudget

end GelfondSarnak.PowerTransfer
