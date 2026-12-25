module

public import GelfondSarnak.Local.PopulationLowerData
public import GelfondSarnak.Local.OriginalModelLeafShifts
public import GelfondSarnak.Local.OriginalUpperTerminalInputs
public import GelfondSarnak.Local.OriginalUpperJoint
public import GelfondSarnak.Local.HistorySigns

@[expose] public section

/-! # Exact lower data for every terminal original nonlinear history -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GelfondSarnak.Local
open Classical Parameters Targets Probability Filter
open scoped BigOperators

/-- The fixed complete original cube population. -/
abbrev OriginalTerminalCopy {shape : LocalShape} (fixed : LocalFixed shape) :=
  UpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)

/-- The actual terminal original finite sample, including unchanged root and internal coordinates.
-/
def originalTerminalInput {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (h : OriginalUpperHistory fixed N) : OriginalTreeSample fixed N :=
  originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N h.2)

/-- Paper: b:sp-iteration, b:sp-lowform. The terminal replacement preserves the original outer
sample and hence the exact original bad event and slope choice. -/
theorem originalTerminalInput_root {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (h : OriginalUpperHistory fixed N) :
    originalTerminalInput fixed N v h 0 = v 0 :=
  originalReplaceLeaves_internal fixed N v _ 0 (Nat.zero_le _)

/-- Paper: b:sp-iteration, b:sp-lowform. Actual terminal copies have precisely their original
coordinate offsets also after all uniform leaf replacements. -/
theorem originalUpperModel_terminal_copy_offsets {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (v : OriginalTreeSample fixed N)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (h : OriginalUpperHistory fixed N) :
    OriginalCopyLeafOffsets fixed hs grid datum (originalTerminalInput fixed N v h)
      ((originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ).copies (leafCount fixed) h.1)
      (originalHistoryLeafShifts fixed N (leafCount fixed) h.1) := by
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  apply upperHistoryLeafShift_offsets fixed hs grid datum (originalTerminalInput fixed N v h)
    (originalUpperDirections fixed) model.step model.readDraw _ (leafCount fixed) le_rfl h.1
  intro e
  dsimp only [originalTerminalInput]
  with_unfolding_all rw [originalReplaceLeaves_reader, actualTreeSteps_pool]
  exact originalUpperModel_step fixed hs grid weights datum (originalSampleInput fixed N v) hQ e

/-- The actual original lower datum at a complete extended state, for any chosen remainder
polynomials. -/
def originalTerminalLowerDatum {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hadmissible : ∀ h : OriginalUpperHistory fixed N, ∀ copy : OriginalTerminalCopy fixed,
      AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N (leafCount fixed) h.1 copy))
    (p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N))
    (rg : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ) :=
  originalPopulationLowerDatum hs grid (data.datum p.1) (originalTerminalInput fixed N p.2.1 p.2.2)
    (slopes p.1 (p.2.1 0)) (originalHistoryLeafShifts fixed N (leafCount fixed) p.2.2.1)
    (hadmissible p.2.2) rg dg

/-- Paper: b:sp-lowform. Every terminal datum, including its values on the original bad event, has
exactly zero distinguished reference offset. -/
theorem originalTerminalLowerDatum_reference {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hadmissible : ∀ h : OriginalUpperHistory fixed N, ∀ copy : OriginalTerminalCopy fixed,
      AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N (leafCount fixed) h.1 copy))
    (p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N))
    (rg : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ) :
    (originalTerminalLowerDatum hs grid data slopes hadmissible p rg dg).retainedOffsets
      (referencePopulationIndex grid (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed))) = 0 :=
  originalPopulationLowerDatum_reference_offset hs grid _ _ _ _ _ rg dg _
    (originalHistoryLeafShifts_zero fixed N (leafCount fixed) p.2.2.1)

/-- Paper: b:sp-lowform, b:sp-iteration. Outside one unchanged original bad event, every genuine
terminal history has valid lower data and exactly its original terminal value, with digit weights
fixed solely by the original finite cube patterns. -/
theorem eventually_originalTerminal_lowerData {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (count : ℕ) (data : LocalData shape count)
      (slopes : LocalSlopes shape count N), LocalAffineForm grid data slopes → LocalSlopeTests grid data slopes →
      (∀ i, 0 < data.mass i → (data.datum i).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧ LocalRootTests grid (data.datum i)) →
      ∀ hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N,
      ∃ (event : Finset (Fin count × Fin (localOuterLength N)))
        (hadmissible : ∀ h : OriginalUpperHistory fixed N, ∀ copy : OriginalTerminalCopy fixed,
          AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N (leafCount fixed) h.1 copy)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ p : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N),
          0 < data.mass p.1 → (p.1, p.2.1 0) ∉ event →
          ∃ (rg : Fin (Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ)
            (dg : Fin (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)) → Polynomial ℝ),
            let actual := originalTerminalLowerDatum hs grid data slopes hadmissible p rg dg
            actual.Valid (localRadix fixed (localEpsilon fixed) N) (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
            originalUpperTerminalValue fixed hs grid weights data hQ p.1 p.2.1 p.2.2 =
              lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed (localEpsilon fixed) N)
                (localInnerLength fixed (localEpsilon fixed) N)
                (retainedPopulationWeights grid (upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)) weights)
                (fun j => shape.base (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val.1.2.1)
                (fun j => localBaseRadix fixed (localEpsilon fixed) N (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val.1.2.1)
                (discardedPopulationWeights grid (upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)) weights) actual := by
  filter_upwards [eventually_originalPopulation_lowerData fixed hs,
    eventually_originalHistoryLeafShifts_admissible fixed, eventually_original_lower_le_upper fixed] with N hdata hadm hheight
  intro grid weights count data slopes hform htests hroot hQ
  obtain ⟨event, hmass, hvalid⟩ := hdata grid count data slopes hform htests hroot
  let hadmissible := fun h : OriginalUpperHistory fixed N => hadm (leafCount fixed) le_rfl h.1
  refine ⟨event, hadmissible, hmass, ?_⟩
  intro p hp hgood
  let v' := originalTerminalInput fixed N p.2.1 p.2.2
  let model := originalUpperModel fixed hs grid weights (data.datum p.1) (originalSampleInput fixed N p.2.1) hQ
  have hv : (p.1, v' 0) ∉ event := by simpa only [v', originalTerminalInput_root] using hgood
  obtain ⟨rg, dg, hreg, heq⟩ := hvalid p.1 hp v' hv (OriginalTerminalCopy fixed)
    (model.copies (leafCount fixed) p.2.2.1)
    (originalHistoryLeafShifts fixed N (leafCount fixed) p.2.2.1) (hadmissible p.2.2)
    (originalUpperModel_terminal_copy_offsets fixed hs grid weights (data.datum p.1) p.2.1 hQ p.2.2)
  refine ⟨rg, dg, ?_, ?_⟩
  · simpa only [originalTerminalLowerDatum, v', originalTerminalInput_root] using hreg
  · apply (originalUpperModel_terminal_original_sample fixed hs grid weights
      (data.datum p.1) p.2.1 hQ (parameterTree_leaf_count_pos fixed) (hheight grid) p.2.2.1 p.2.2.2).trans
    have hh := heq weights
    change _ = lowerAffineQuantity _ _ _
      (retainedPopulationWeights grid (upperHistoryCopies _ _ _ _ _) weights) _ _
      (discardedPopulationWeights grid (upperHistoryCopies _ _ _ _ _) weights) _ at hh
    rw [retainedPopulationWeights_history, discardedPopulationWeights_history] at hh
    simp only [v', originalTerminalInput_root] at hh
    simpa only [originalTerminalLowerDatum, originalTerminalInput,
      discardedPopulationWindows, model, originalUpperModel] using hh

end GelfondSarnak.Local
