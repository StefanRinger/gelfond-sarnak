import GelfondSarnak.Local.CellMomentBudget
import GelfondSarnak.Local.OriginalTerminalCellMoment
import GelfondSarnak.Local.OriginalUpperCellClosing

/-! # The actual original cell contraction from the retained Haar test

The fixed smoothing exponent and both final roots are discharged before
the scale, tables, data, and data-only amplitude. The upper and lower
ordinary factors have unit norm; all actual retained cells may be bounded.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: lower elimination and b:thm-window-transfer. A fixed positive retained Haar exponent
gives a fixed positive terminal saving under the unchanged original
extended measure. The smoothing, actual population counts, exceptional
mass, and lower Jensen root are proved, without a carry-defect assumption. -/
theorem exists_original_terminal_cell_contraction {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta)
    (hretainedConstant : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
        (∀ j ∈ originalDiscardedWindows grid,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
        WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
        ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
          (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
          (_ : MeasurableSpace (OriginalUpperHistory fixed N))
          (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
          (∫ point, originalUpperCellTerminalValue fixed hs grid weights table data hQ
            point.1 point.2.1 point.2.2
            ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
            constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  let A := Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed + 1
  obtain ⟨gain, constant, hgain, hconstant, hbudget⟩ :=
    exists_uniform_cell_moment_contraction A A shape.degree
      (localBaseCap shape) fixed.massBound fixed.badBound zeta retainedConstant
      (Nat.cast_nonneg _) fixed.massBound_pos.le fixed.badBound_pos.le hzeta hretainedConstant
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [eventually_original_terminal_cell_moment fixed hs,
    eventually_local_height_cap fixed] with N hmoment hheight
  intro grid weights table hbound hunit hretained count data hh hpos hQ _ _
  obtain ⟨event, hmassEvent, hmomentEvent⟩ :=
    hmoment grid weights table hbound hunit zeta retainedConstant hretained
      count data hh hpos hQ inferInstance inferInstance
  let Omega := OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)
  let measure := originalExtendedMeasure data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ)
  let good : Set Omega := originalExtendedGood data event
  let f : Omega → ℝ := fun point =>
    originalUpperCellTerminalValue fixed hs grid weights table data hQ
      point.1 point.2.1 point.2.2
  have hf (point : Omega) : 0 ≤ f point ∧ f point ≤ 1 :=
    originalUpperCellTerminalValue_bounds fixed hs grid weights table hbound data hQ
      point.1 point.2.1 point.2.2
  have hmass : measure.real univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hh.1
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hbad : measure.real goodᶜ ≤
      fixed.badBound / localRadix fixed (localEpsilon fixed) N := by
    rw [originalExtendedGood_complement_mass]
    exact hmassEvent
  have hcounts := original_lower_population_cards_le (κ := OriginalTerminalCopy fixed) grid
    (fun b => (hheight grid b).1)
  have ha : windowLowerCubeSize grid ≤ A := by
    simpa only [A, windowLowerCubeSize, WindowTerminalCopy, OriginalTerminalCopy,
      originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)] using
      Nat.add_le_add_right hcounts.2 1
  have hr : Fintype.card (WindowRetainedIndex grid) ≤ A := by
    simpa only [A, WindowRetainedIndex, Fintype.card_fin, WindowTerminalCopy,
      OriginalTerminalCopy, originalUpperStageCount,
      if_neg (by omega : shape.degree ≠ 1)] using
      hcounts.1.trans (Nat.le_succ (Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed))
  exact hbudget Omega measure hmass f (measurable_of_countable f)
    (fun point => (hf point).1) (fun point => (hf point).2) good hgood
    (localRadix fixed (localEpsilon fixed) N : ℝ)
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (windowLowerCubeSize grid) (Fintype.card (WindowRetainedIndex grid)) ha hr hbad hmomentEvent

/-- Paper: b:thm-window-transfer, b:sp-iteration. The exact original weighted cell means
have a uniform positive power saving from the retained Haar test. All
thresholds and constants precede every table, original data set, and
data-only amplitude. Unit norm is needed only for the actual upper and
discarded ordinary windows; the actual retained cells need only be bounded. -/
theorem exists_original_cell_contraction_unit_ordinary {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta)
    (hretainedConstant : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (table : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
        (∀ j ∈ originalUpperWindows grid,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
        (∀ j ∈ originalDiscardedWindows grid,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
        WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
        ∀ (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
          originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
            constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  obtain ⟨c, K, hc, hK, hterminal⟩ :=
    exists_original_terminal_cell_contraction fixed hs zeta retainedConstant hzeta hretainedConstant
  refine ⟨finalMomentGain c (originalUpperMomentExponent fixed),
    originalUpperClosingConstant fixed K 0,
    finalMomentGain_pos hc (originalUpperMomentExponent_pos fixed),
    originalUpperClosingConstant_pos fixed K 0, ?_⟩
  filter_upwards [hterminal, eventually_original_cell_local_from_terminal fixed hs,
    eventually_originalInputLength_pos fixed, eventually_originalUpper_radix fixed]
    with N hterm hclose hpos hQ
  intro grid table hbound hupper hdiscarded hretained count data hh amplitude hamp
  let weights : LocalWeights shape := fun _ _ _ => 0
  letI : MeasurableSpace (OriginalUpperHistory fixed N) := ⊤
  letI : MeasurableSingletonClass (OriginalUpperHistory fixed N) := ⟨fun _ => trivial⟩
  apply hclose grid weights table hbound hupper count data hh amplitude hamp hpos hQ
    inferInstance inferInstance c K 0 hc hK.le (le_refl 0)
  simpa only [zero_div, add_zero] using
    hterm grid weights table hbound hdiscarded hretained count data hh hpos hQ
      inferInstance inferInstance

end GelfondSarnak.Local
