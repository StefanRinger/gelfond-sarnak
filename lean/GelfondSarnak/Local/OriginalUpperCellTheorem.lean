import GelfondSarnak.Local.OriginalCellMeanSubstitution
import GelfondSarnak.Local.OriginalUpperTheorem
import GelfondSarnak.Local.OriginalUpperTerminal
import GelfondSarnak.Local.UpperCellIteration

/-! # The original nonlinear upper model instantiated by actual cell tables

The original model supplies all geometry and laws. Only values are read from the actual cell tables.
The former digit weights remain a freely chosen argument of that existing model and enter no cell
value.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-iteration and b:thm-window-transfer. The model cell factor is the literal
original table at its unchanged polynomial phase, radix, and height. -/
theorem originalUpperModel_cellWindow {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (j : OriginalWindowIndex shape) (z : ℤ) :
    (originalUpperModel fixed hs grid weights datum x hQ).cellWindow table j z =
      originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z := rfl

/-- Paper: b:sp-iteration and b:thm-window-transfer. The actual model starts at the unchanged
twisted full cell product under its original uniform pool. -/
theorem originalUpperModel_cellInitial {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) :
    (originalUpperModel fixed hs grid weights datum x hQ).cellValue table
        0 (PUnit.unit, PUnit.unit) =
      ‖(upperUniformLaw (originalUpperPoolLength fixed N)
        (originalUpperPoolLength_pos fixed N)).complex (fun z =>
          originalCellIntegerFunction fixed (localEpsilon fixed) N table datum
            ((originalUpperState fixed hs grid datum x).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))‖ := by
  rw [UpperIterationModel.cellValue_initial]
  rfl

/-- Paper: b:sp-iteration and b:thm-window-transfer. The actual terminal cell value is exactly
the original inner interval of the surviving signed lower copies. -/
theorem originalUpperModel_cellTerminal_interval {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hK : 0 < leafCount fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (d : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).DrawPool (leafCount fixed))
    (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool (leafCount fixed)) :
    let model := originalUpperModel fixed hs grid weights datum x hQ
    model.cellValue table (leafCount fixed) (d,u) =
      ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
        (fun t => upperCopyProduct (model.copies (leafCount fixed) d)
          (fun z => ∏ j ∈ originalLowerWindows grid,
            originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z)
          ((model.state (leafCount fixed) u).origin + (datum.step : ℤ) * t))‖ := by
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have hz (j : OriginalUpperPoolIndex fixed) (hj : j ≠ 0) :
      (model.state (leafCount fixed) u).coefficient j = 0 := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ e => exact originalUpperModel_terminal_leaf_coefficient fixed hs grid weights datum x hQ u e
  have ht := model.cellValue_terminal table hK (originalLowerWindows grid)
    (originalUpperModel_terminal_windows fixed hs grid weights datum x hQ hheight) (d,u)
  have hh := upperUniformLaw_single_variable (originalUpperPoolLength fixed N)
    (originalUpperPoolLength_pos fixed N) (model.state (leafCount fixed) u)
    (0 : OriginalUpperPoolIndex fixed) hz
    (fun z => upperCopyProduct (model.copies (leafCount fixed) d)
      (fun z => ∏ j ∈ originalLowerWindows grid, model.cellWindow table j z) z)
  rw [originalUpperModel_terminal_inner_coefficient fixed hs grid weights datum x hQ u] at hh
  exact ht.trans (congrArg (fun z : ℂ => ‖z‖) hh)

/-- Paper: b:sp-iteration and b:thm-window-transfer. The genuine original upper model has the
cell moment estimate under its actual geometry, using the same fixed
total error. Only original upper windows being removed must be unit. -/
theorem originalUpperModel_cellIteration {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hcap : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ localHeightCap fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
    (hunit : ∀ j ∈ originalUpperWindows grid,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1)
    (hregular : ∀ n, n < leafCount fixed →
      ∀ (d : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).DrawPool n)
        (u : History.{0,0} (originalUpperModel fixed hs grid weights datum x hQ).UniformPool n),
      (originalUpperModel fixed hs grid weights datum x hQ).StageRegular n d u) :
    let model := originalUpperModel fixed hs grid weights datum x hQ
    model.cellValue.{0,0,0} table 0 (PUnit.unit, PUnit.unit) ^
        (2 ^ upperDirectionTotal (originalUpperDirections fixed) (leafCount fixed)) ≤
      (causalJointLaw.{0,0,0,0} model.uniforms model.kernel (leafCount fixed)).real
        (model.cellValue table (leafCount fixed)) +
          originalUpperTotalError fixed / localRadix fixed (localEpsilon fixed) N := by
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have hstageCount : originalUpperStageCount fixed = leafCount fixed := by
    rw [originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)]
  have hunitStage (n : ℕ) (hn : n < model.stages)
      (j : OriginalWindowIndex shape) (hj : j ∈ assignedUpperWindows model.windows model.owner n) :
      ∀ v, v < model.windowRadix j → ‖table j v‖ = 1 := by
    have hn' : n < originalUpperStageCount fixed := by rw [hstageCount]; exact hn
    change j ∈ assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N)
      (originalScheduledOwner grid) n at hj
    rw [originalScheduledOwner_assigned grid hheight n hn'] at hj
    exact hunit j (Finset.mem_filter.1 hj).1
  have h := model.original_causal_upper_cell_iteration table
    (fun j _ => localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1)
    hbound hunitStage hregular
  have herror := upperIterationError_mono (originalUpperDirections fixed)
    (originalUpperModel_errorConstant_le fixed hs grid weights datum x hQ hcap) (leafCount fixed)
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right herror
    (show (0 : ℝ) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) from Nat.cast_nonneg _)))

/-- Paper: b:sp-iteration and b:thm-window-transfer. One threshold before every cell table and
original datum yields the full original upper cell moment estimate from
the literal root tests. All local regularity and affine estimates are
discharged by the original-model theorem. -/
theorem eventually_original_upper_cell_iteration {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
      ∀ datum : LocalDatum shape, LocalRootTests grid datum →
      ∀ (v : OriginalTreeSample fixed N) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N),
      let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
      model.cellValue.{0,0,0} table 0 (PUnit.unit, PUnit.unit) ^
          (2 ^ upperDirectionTotal (originalUpperDirections fixed) (leafCount fixed)) ≤
        (causalJointLaw.{0,0,0,0} model.uniforms model.kernel (leafCount fixed)).real
          (model.cellValue table (leafCount fixed)) +
            originalUpperTotalError fixed / localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_originalUpperModel_regular fixed hs,
    eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed]
    with N hreg hcap hheight
  intro grid weights table hbound hunit datum hroot v hQ
  exact originalUpperModel_cellIteration fixed hs grid weights table datum
    (originalSampleInput fixed N v) hQ (fun a => (hcap grid a).2) (hheight grid)
    hbound hunit (fun n hn d u => hreg grid weights datum hroot v hQ n hn d u)

end GelfondSarnak.Local
