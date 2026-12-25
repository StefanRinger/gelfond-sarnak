import GelfondSarnak.Power.ActualSlopeArithmetic
import GelfondSarnak.Power.OriginalLowerSlopeChoice
import GelfondSarnak.Transfer.PolynomialRows.Slopes.LocalTests

/-! # Simultaneous lower slopes on the actual original local grid

All finite-test denominators are now the actual radix powers, and every
same-group rational noncancellation is proved from the actual selected
height and base independence. The chosen slopes are constant on each
original group and satisfy the literal LocalSlopeTests with empty bad
event for every original nonnegative data measure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical

namespace GelfondSarnak.PowerTransfer
open Targets Transfer.PolynomialRows

/-- Paper: b:sp-marg, b:sp-mix. The original valid finite
lower-test family has no same-group rational cancellation at the actual
power grid. Marginal and mixed tests use their full original signed
ranges, and the actual near predicate is retained verbatim. -/
theorem actual_lower_test_noncancellation {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {H : ℕ} (hQ : 2 ≤ localRadix fixed epsilon N)
    (hindependent : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hretained : ∀ label : LocalLabel shape, label.1 = fixed.reference.1 →
      label.2.1 = fixed.reference.2.1 → label ∈ fixed.retained)
    (htarget : grid.retainedHeight =
      powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1))
    (test : ↥(lowerTestFamily H (localRadix fixed epsilon N)
      (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid)))
    (hgroup : test.val.label.1 = fixed.reference.1) :
    (test.val.frequency : ℝ) /
        ((localBaseRadix fixed epsilon N test.val.label.2.1 ^ test.val.height : ℕ) : ℝ) +
      (test.val.targetFrequency : ℝ) / (grid.targetModulus : ℝ) ≠ 0 := by
  obtain ⟨test, htest⟩ := test
  have hvalid := (Finset.mem_filter.mp htest).2
  cases test with
  | inl index =>
      have hpositive : 1 ≤ |signedTestFrequency index.2.2| := hvalid.2.1
      have hfrequency : signedTestFrequency index.2.2 ≠ 0 := by
        intro hzero
        simp only [hzero, abs_zero] at hpositive
        omega
      have hdenominator :=
        (actual_lower_denominator_properties grid index.1 (index.2.1.val + 1)).1
      have hn : (signedTestFrequency index.2.2 : ℝ) /
          ((localBaseRadix fixed epsilon N index.1.2.1 ^ (index.2.1.val + 1) : ℕ) : ℝ) ≠ 0 :=
        div_ne_zero (by exact_mod_cast hfrequency) (by exact_mod_cast hdenominator.ne')
      simpa only [LowerTestIndex.frequency, LowerTestIndex.targetFrequency,
        LowerTestIndex.label, LowerTestIndex.height, Int.cast_zero, zero_div, add_zero] using hn
  | inr index =>
      have hfar : ¬ LocalNear grid index.1 (index.2.1.val + 1) := hvalid.2.2.1
      have hpositive : 1 ≤ |signedTestFrequency index.2.2.2| := hvalid.2.2.2
      have hfrequency : signedTestFrequency index.2.2.2 ≠ 0 := by
        intro hzero
        simp only [hzero, abs_zero] at hpositive
        omega
      have hkBound : |(signedTestFrequency index.2.2.1 : ℝ)| ≤
          (localRadix fixed epsilon N : ℝ) ^ (8 : ℕ) := by
        exact_mod_cast signedTestFrequency_bound index.2.2.1
      have hlBound : |(signedTestFrequency index.2.2.2 : ℝ)| ≤
          (localRadix fixed epsilon N : ℝ) ^ (8 : ℕ) := by
        exact_mod_cast signedTestFrequency_bound index.2.2.2
      simpa only [LowerTestIndex.frequency, LowerTestIndex.targetFrequency,
        LowerTestIndex.label, LowerTestIndex.height, Nat.cast_pow] using
        actual_power_mixed_noncancellation grid hQ hindependent hretained htarget
          index.1 (index.2.1.val + 1) hgroup hfar hfrequency hkBound hlBound

/-- Paper: b:sp-marg, b:sp-mix. One actual slope per original
group supplies every lower test on the unchanged local grid. The exact
finite original cardinality budget is the only size restriction. The
conclusion holds for every original data measure with empty bad event;
no root, affine-form or offset assertion is included in this lemma. -/
theorem exists_actual_power_local_slopes {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    {H : ℕ} (hQ : 2 ≤ localRadix fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ H)
    (hindependent : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    (hretained : ∀ label : LocalLabel shape, label.1 = fixed.reference.1 →
      label.2.1 = fixed.reference.2.1 → label ∈ fixed.retained)
    (htarget : grid.retainedHeight =
      powerTargetHeight (powerBaseSeparation shape.base fixed.reference.2.1))
    (hbudget : 24 * (Fintype.card (LocalLabel shape) : ℝ) * H <
      (localRadix fixed epsilon N : ℝ) ^ 10) :
    ∃ slope : Fin shape.groups → ℝ,
      (∀ group, slope group ∈ Set.Ico 0 (grid.commonModulus : ℝ)) ∧
      (∀ label ∈ fixed.retained, slope label.1 = slope fixed.reference.1) ∧
      ∀ (count : ℕ) (data : LocalData shape count),
        LocalSlopeTests grid data (fun _ _ label => slope label.1) := by
  have htargetProperties := actual_target_modulus_properties grid
  obtain ⟨slope, hbox, htests⟩ := exists_original_lower_slopes
    (by omega : 1 ≤ localRadix fixed epsilon N)
    (by have := grid.commonModulus_pos; omega : 0 < grid.commonModulus)
    htargetProperties.1 htargetProperties.2
    (fun label : LocalLabel shape => grid.lowerHeight label.2.1) (LocalNear grid)
    (fun label => hheight label.2.1) (fun label : LocalLabel shape => label.1)
    fixed.reference (fun label height => localBaseRadix fixed epsilon N label.2.1 ^ height)
    (fun label height => (actual_lower_denominator_properties grid label height).1)
    (fun label height => (actual_lower_denominator_properties grid label height).2)
    (fun test => actual_lower_test_noncancellation grid hQ hindependent hretained htarget test)
    hbudget
  refine ⟨slope, hbox, ?_, ?_⟩
  · intro label hlabel
    rw [(fixed.retained_group_base label hlabel).1]
  · intro count data
    apply localSlopeTests_of_original_event grid data (fun _ _ label => slope label.1) ∅
    · have hnonneg : 0 ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) :=
        div_nonneg fixed.badBound_pos.le (Nat.cast_nonneg _)
      simpa only [localEventMass, Finset.notMem_empty, if_false,
        Finset.sum_const_zero, zero_div, mul_zero] using hnonneg
    · intro index hindex x hx
      simpa only [Nat.cast_pow] using htests

end GelfondSarnak.PowerTransfer
