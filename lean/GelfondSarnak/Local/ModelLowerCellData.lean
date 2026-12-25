import GelfondSarnak.Local.PopulationLowerCellData
import GelfondSarnak.Local.ModelLowerData
import GelfondSarnak.Local.OriginalUpperCellJoint

/-! # Exact lower cell data at the genuine original terminal history

The original upper model, terminal sample, original joint law, leaf shifts
and lower datum are reused. The terminal observable alone reads cells.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer.
The terminal cell norm is the exact lower-copy interval at the original
replaced finite sample, with untouched internal coordinates and law. -/
theorem originalUpperModel_cellTerminal_original_sample {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hK : 0 < leafCount fixed)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (draw : History.{0,0}
      (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).DrawPool
      (leafCount fixed))
    (uniform : History.{0,0}
      (originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).UniformPool
      (leafCount fixed)) :
    let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
    model.cellValue table (leafCount fixed) (draw, uniform) =
      ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N)
        (fun t => upperCopyProduct (model.copies (leafCount fixed) draw)
          (fun z => ∏ j ∈ originalLowerWindows grid,
            originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z)
          (actualTreeTranslation fixed hs grid datum
            (originalSampleInput fixed N (originalReplaceLeaves fixed N v
              (originalUpperTerminalSample fixed N uniform))) + (datum.step : ℤ) * t))‖ := by
  dsimp only
  with_unfolding_all rw [originalUpperModel_cellTerminal_interval fixed hs grid weights table
    datum (originalSampleInput fixed N v) hQ hK hheight draw uniform]
  with_unfolding_all rw [originalUpperModel_terminal_origin fixed hs grid weights datum
    (originalSampleInput fixed N v) hQ uniform, originalReplaceLeaves_reader]

/-- Paper: b:sp-lowform, b:sp-iteration, b:thm-window-transfer. Outside the same original bad event,
every genuine terminal history has the same valid lower datum and exactly
its original cell terminal value. All copied cell tables depend solely
on the original fixed pattern, before the history is integrated. -/
theorem eventually_originalTerminal_lowerCellData {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count)
      (slopes : LocalSlopes shape count N),
      LocalAffineForm grid data slopes → LocalSlopeTests grid data slopes →
      (∀ i, 0 < data.mass i →
        (data.datum i).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧ LocalRootTests grid (data.datum i)) →
      ∀ hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N,
      ∃ (event : Finset (Fin count × Fin (localOuterLength N)))
        (hadmissible : ∀ history : OriginalUpperHistory fixed N,
          ∀ copy : OriginalTerminalCopy fixed,
          AdmissibleLeafShift fixed N
            (originalHistoryLeafShifts fixed N (leafCount fixed) history.1 copy)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ point : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N),
          0 < data.mass point.1 → (point.1, point.2.1 0) ∉ event →
          ∃ (rg : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) →
              Polynomial ℝ)
            (dg : Fin (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)) →
              Polynomial ℝ),
            let actual := originalTerminalLowerDatum hs grid data slopes hadmissible point rg dg
            actual.Valid (localRadix fixed (localEpsilon fixed) N)
              (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
            ∀ table : OriginalWindowIndex shape → ℕ → ℂ,
              originalUpperCellTerminalValue fixed hs grid weights table data hQ
                point.1 point.2.1 point.2.2 =
                lowerCellAffineQuantity (localRadix fixed (localEpsilon fixed) N)
                  (localInnerLength fixed (localEpsilon fixed) N)
                  (retainedPopulationCellTables grid
                    (upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)) table)
                  (fun j => localBaseRadix fixed (localEpsilon fixed) N
                    (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val.1.2.1)
                  (discardedPopulationCellTables grid
                    (upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)) table)
                  actual := by
  filter_upwards [eventually_originalPopulation_lowerCellData fixed hs,
    eventually_originalHistoryLeafShifts_admissible fixed,
    eventually_original_lower_le_upper fixed] with N hdata hadm hheight
  intro grid weights count data slopes hform htests hroot hQ
  obtain ⟨event, hmass, hvalid⟩ := hdata grid count data slopes hform htests hroot
  let hadmissible := fun history : OriginalUpperHistory fixed N =>
    hadm (leafCount fixed) le_rfl history.1
  refine ⟨event, hadmissible, hmass, ?_⟩
  intro point hpoint hgood
  let v' := originalTerminalInput fixed N point.2.1 point.2.2
  let model := originalUpperModel fixed hs grid weights (data.datum point.1)
    (originalSampleInput fixed N point.2.1) hQ
  have hv : (point.1, v' 0) ∉ event := by
    simpa only [v', originalTerminalInput_root] using hgood
  obtain ⟨rg, dg, hreg, heq⟩ := hvalid point.1 hpoint v' hv (OriginalTerminalCopy fixed)
    (model.copies (leafCount fixed) point.2.2.1)
    (originalHistoryLeafShifts fixed N (leafCount fixed) point.2.2.1)
    (hadmissible point.2.2)
    (originalUpperModel_terminal_copy_offsets fixed hs grid weights (data.datum point.1)
      point.2.1 hQ point.2.2)
  refine ⟨rg, dg, ?_, ?_⟩
  · simpa only [originalTerminalLowerDatum, v', originalTerminalInput_root] using hreg
  · intro table
    apply (originalUpperModel_cellTerminal_original_sample fixed hs grid weights table
      (data.datum point.1) point.2.1 hQ (parameterTree_leaf_count_pos fixed)
      (hheight grid) point.2.2.1 point.2.2.2).trans
    have hh := heq table
    change _ = lowerCellAffineQuantity _ _
      (retainedPopulationCellTables grid (upperHistoryCopies _ _ _ _ _) table) _
      (discardedPopulationCellTables grid (upperHistoryCopies _ _ _ _ _) table) _ at hh
    rw [retainedPopulationCellTables_history, discardedPopulationCellTables_history] at hh
    simp only [v', originalTerminalInput_root] at hh
    simpa only [originalTerminalLowerDatum, originalTerminalInput,
      discardedPopulationWindows, model, originalUpperModel] using hh

end GelfondSarnak.Local
