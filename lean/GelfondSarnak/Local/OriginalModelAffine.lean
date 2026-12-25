module

public import GelfondSarnak.Local.AssignedUpperAffine
public import GelfondSarnak.Local.OriginalModelLeafShifts
public import GelfondSarnak.Local.UpperFrozenSamples
public import GelfondSarnak.Local.OriginalPoolFubini

@[expose] public section

/-! # The complete original prefix model satisfies its actual upper affine hypotheses -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Probability Filter
open scoped BigOperators

/-- Paper: b:sp-aff, b:sp-iteration. At one uniform threshold, every assigned factor of
every actual original model history satisfies the complete affine identity at its exact
present-coordinate-deleted original origin. -/
theorem eventually_originalUpperModel_affine {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (n : ℕ), n < leafCount fixed →
      let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
      ∀ (d : History.{0,0} model.DrawPool n) (u : History.{0,0} model.UniformPool n),
      ∀ pair ∈ model.assigned n, ∀ z : model.UniformPool,
        UpperPolynomialAffineAt (model.polynomial pair.2) (model.modulus pair.2)
          (((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) + (model.copies n d pair.1).offset)
          ((model.state n u).coefficient (model.current n)) model.degree
          (model.length (model.current n)) model.radix := by
  filter_upwards [eventually_assigned_originalSample_affine_form fixed hs,
    eventually_originalHistoryLeafShifts_admissible fixed, eventually_original_lower_le_upper fixed] with N haff hadmissible hheight
  intro grid weights datum hroot v hQ n hn
  dsimp only
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  intro d u pair hp z
  let e : Fin (leafCount fixed) := ⟨n, hn⟩
  have hfresh : ∀ i, i < n → model.current i ≠ model.current n :=
    originalUpperCurrent_fresh fixed hn
  have hfreshPrefix : ∀ i j, i < j → j < n → model.current i ≠ model.current j := by
    intro i j hij hj
    exact originalUpperCurrent_fresh fixed (hj.trans hn) i hij
  have hcur : model.current n = e.succ := originalUpperCurrent_eq fixed n hn
  let frozen : UpperUniformPool (originalUpperPoolLength fixed N) := model.deletedFrozenSample n u z
  let v' := originalReplaceLeaves fixed N v frozen
  let x' := originalSampleInput fixed N v'
  let shift := originalHistoryLeafShifts fixed N n d pair.1
  let t : ℤ := upperPoolInput (originalUpperPoolLength fixed N) frozen 0
  have hshift : AdmissibleLeafShift fixed N shift := hadmissible n hn.le d pair.1
  have hshiftCurrent : shift ((originalLeafNodeIndex fixed e).val + 1) = 0 :=
    originalHistoryLeafShifts_current fixed N e d pair.1
  have hsteps (length : ℕ) : actualTreeSteps fixed hs grid datum x' length =
      actualTreeSteps fixed hs grid datum (originalSampleInput fixed N v) length := by
    dsimp only [x', v']
    with_unfolding_all rw [originalReplaceLeaves_reader fixed N v frozen, actualTreeSteps_pool]
  have hcurrent : x' ((originalLeafNodeIndex fixed e).val + 1) = 0 := by
    dsimp only [x', v']
    with_unfolding_all rw [originalReplaceLeaves_reader fixed N v frozen]
    change originalPoolInput fixed (originalSampleInput fixed N v)
      (upperPoolInput (originalUpperPoolLength fixed N) frozen)
      ((parameterTree fixed).processed.length + e.val + 1) = 0
    rw [originalPoolInput_leaf]
    have hz := model.deletedFrozenSample_current n u z hfresh
    change (frozen (model.current n)).val = 0 at hz
    rw [hcur] at hz
    change ((frozen e.succ).val : ℤ) = 0
    exact_mod_cast hz
  have ht : |(t : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) := by
    have hlen : (frozen 0).val ≤ localInnerLength fixed (localEpsilon fixed) N := (frozen 0).isLt.le
    have hlenR : ((frozen 0).val : ℝ) ≤ localInnerLength fixed (localEpsilon fixed) N := by exact_mod_cast hlen
    dsimp only [t, upperPoolInput]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [show (0 : ℝ) ≤ localInnerLength fixed (localEpsilon fixed) N from Nat.cast_nonneg _]
  have hstate : ((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) =
      actualTreeTranslation fixed hs grid datum x' + (datum.step : ℤ) * t := by
    rw [model.deletedFrozenSample_eval n u z hfreshPrefix]
    change (originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
      (upperPoolInput (originalUpperPoolLength fixed N) frozen) = _
    rw [originalUpperState_eval]
    with_unfolding_all rw [← originalReplaceLeaves_reader fixed N v frozen]
  have hpoint : shiftedTreePoint fixed hs grid datum x' shift =
      actualTreeTranslation fixed hs grid datum x' + (model.copies n d pair.1).offset := by
    apply upperHistoryLeafShift_point fixed hs grid datum x' (originalUpperDirections fixed) model.step model.readDraw
      _ n hn.le d pair.1
    intro e'
    rw [hsteps]
    exact originalUpperModel_step fixed hs grid weights datum (originalSampleInput fixed N v) hQ e'
  have horigin : assignedUpperOrigin fixed hs grid datum x' shift t e =
      ((((model.state n u).fix (model.current n) 0).eval (upperPoolInput model.length z) +
        (model.copies n d pair.1).offset : ℤ) : ℝ) := by
    unfold assignedUpperOrigin
    rw [← shiftedTreePoint_eq_translation fixed hs grid datum x' shift hshift.1, hpoint, hcurrent, hstate]
    simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  have hstep : (assignedUpperStep fixed hs grid datum x' e : ℝ) =
      (((model.state n u).coefficient (model.current n) : ℤ) : ℝ) := by
    rw [model.state_current_coefficient n u hfresh]
    change (actualTreeSteps fixed hs grid datum x' (parameterTree fixed).created.length
      ((originalLeafNodeIndex fixed e).val + 1) : ℝ) = ((model.step n : ℤ) : ℝ)
    rw [hsteps, originalUpperModel_step fixed hs grid weights datum (originalSampleInput fixed N v) hQ e]
    simp only [Int.cast_natCast]
  have hcount : originalUpperStageCount fixed = leafCount fixed := by
    rw [originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)]
  have hj : pair.2 ∈ assignedUpperWindows (originalUpperWindows grid) (originalWindowOwner grid) e.val := by
    have hh := (Finset.mem_product.1 hp).2
    change pair.2 ∈ assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N) (originalScheduledOwner grid) n at hh
    rw [originalScheduledOwner_assigned grid (hheight grid) n (by simpa only [hcount] using hn)] at hh
    exact hh
  have ha := haff grid datum hroot v' shift hshift t ht e hshiftCurrent pair.2 hj
  change AssignedUpperAffine fixed hs grid datum x' shift t e pair.2 at ha
  obtain ⟨g, hg, heq, hsmall⟩ := ha
  have hlength : model.length (model.current n) = actualUpperLeafLength fixed N n := by
    rw [hcur]
    rfl
  refine ⟨g, hg, ?_, ?_⟩
  · intro y _
    obtain ⟨m, hm⟩ := heq y
    refine ⟨m, ?_⟩
    with_unfolding_all simpa only [horigin, hstep, Int.cast_add, Int.cast_mul, model, originalUpperModel] using hm
  · intro y hy
    rw [hlength] at hy
    with_unfolding_all simpa only [one_div, originalUpperModel] using hsmall y hy

end GelfondSarnak.Local
