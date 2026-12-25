import GelfondSarnak.AutomaticOrbits.TwoReadoutOriginalUpper
import GelfondSarnak.AutomaticOrbits.TwoReadoutLower
import GelfondSarnak.AutomaticOrbits.TwoReadoutRetained
import GelfondSarnak.Local.OriginalTerminalCellMoment

/-!
# The terminal two-readout value as a lower quantity

Paper, `integer-fixed.tex`: at the end of the upper iteration every surviving lower
window copy of the model `U` is an exact affine phase (zero residual, `DilTwoExactAffineForm`),
and both readouts `cU`, `dU` of a copy are read from the same affine phase. This file proves that
the terminal two-readout value of the original model equals the two-readout lower quantity
`twoLowerQuantity` of the unchanged original lower datum (`Local.originalTerminalLowerDatum` with
zero residuals), at every point of positive mass. The geometry (copies, signs, starts, offsets,
slopes) is the original one; only the readouts are doubled.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Parameters Targets Probability Filter Local Drawing

/-! ## Exact readouts of one lower window -/

/-- Paper, `integer-fixed.tex`: the exact affine form of the model (zero residual) gives
the readout of `e·U/Q_a^h + s` along the inner interval exactly as the affine readout, for every
multiplier `e`. -/
theorem two_exact_readout {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) {count : ℕ} (data : LocalData shape count)
    (slopes : LocalSlopes shape count N) (hexact : DilTwoExactAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index) (x : Fin (localOuterLength N))
    (label : LocalLabel shape) (height : ℕ) (hheight : height ≤ grid.lowerHeight label.2.1)
    (start : ℤ) (hstart : |(start : ℝ)| ≤ 2 * N ^ 2)
    (hmod : Int.ModEq ((data.datum index).returnModulus : ℤ) start (x.val : ℤ))
    (e : ℕ) (s : ℝ) (table : ℕ → ℂ) (t : ℤ)
    (ht : |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ)) :
    table (windowReadout (localBaseRadix fixed epsilon N label.2.1)
      ((e : ℝ) * (((data.datum index).polynomial label).eval
          ((start : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) /
        (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) + s)) =
    table (windowReadout (localBaseRadix fixed epsilon N label.2.1)
      ((e : ℝ) * (((data.datum index).polynomial label).eval (start : ℝ) /
          (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height +
        (slopes index x label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) *
          (t : ℝ)) + s)) := by
  obtain ⟨multiple, hm⟩ := (hexact index hindex x).2 start hstart hmod label t ht
  obtain ⟨k, hk⟩ := lower_window_modulus_dvd grid label hheight
  have hrad : 0 < localBaseRadix fixed epsilon N label.2.1 :=
    localBaseRadix_pos_for_cells fixed epsilon N label.2.1
  have hM : ((localBaseRadix fixed epsilon N label.2.1 : ℕ) : ℝ) ^ height ≠ 0 := by positivity
  apply congrArg table
  have heq : (e : ℝ) * (((data.datum index).polynomial label).eval
        ((start : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) /
          (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) + s =
      ((e : ℝ) * (((data.datum index).polynomial label).eval (start : ℝ) /
          (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height +
        (slopes index x label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) *
          (t : ℝ)) + s) + (((e : ℤ) * multiple * (k : ℤ) : ℤ) : ℝ) := by
    rw [hm, hk]
    push_cast
    field_simp
    ring
  rw [heq, windowReadout_add_int]

/-- One signed two-readout window at an exact affine start. -/
theorem conj_twoReadoutWindowFunction_exact {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hexact : DilTwoExactAffineForm grid data slopes)
    (index : Fin count) (hindex : 0 < data.mass index) (x : Fin (localOuterLength N))
    (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    (shiftC shiftD : LocalLabel shape → ℝ)
    (j : OriginalWindowIndex shape) (hj : j.2 ≤ grid.lowerHeight j.1.2.1)
    (start : ℤ) (hstart : |(start : ℝ)| ≤ 2 * N ^ 2)
    (hmod : Int.ModEq ((data.datum index).returnModulus : ℤ) start (x.val : ℤ))
    (parity : ℕ) (t : ℤ)
    (ht : |(t : ℝ)| ≤ 3 * (localInnerLength fixed epsilon N : ℝ)) :
    conjugatePow parity (twoReadoutWindowFunction fixed epsilon N c d tableC tableD
        (data.datum index) shiftC shiftD j (start + ((data.datum index).step : ℤ) * t)) =
      conjugatePow parity (tableC j (windowReadout
        (localBaseRadix fixed epsilon N j.1.2.1)
        ((c : ℝ) * (((data.datum index).polynomial j.1).eval (start : ℝ) /
            (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2 +
          (slopes index x j.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2) *
            (t : ℝ)) +
          shiftC j.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2))) *
      conjugatePow parity (tableD j (windowReadout
        (localBaseRadix fixed epsilon N j.1.2.1)
        ((d : ℝ) * (((data.datum index).polynomial j.1).eval (start : ℝ) /
            (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2 +
          (slopes index x j.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2) *
            (t : ℝ)) +
          shiftD j.1 / (localBaseRadix fixed epsilon N j.1.2.1 : ℝ) ^ j.2))) := by
  simp only [twoReadoutWindowFunction, twoReadoutWindow]
  rw [conjugatePow_mul]
  have hcast : (((start + ((data.datum index).step : ℤ) * t : ℤ) : ℝ)) =
      (start : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ) := by push_cast; ring
  rw [hcast, two_exact_readout grid data slopes hexact index hindex x j.1 j.2 hj start hstart hmod
      c _ (tableC j) t ht,
    two_exact_readout grid data slopes hexact index hindex x j.1 j.2 hj start hstart hmod
      d _ (tableD j) t ht]

/-! ## The terminal population -/

/-- The terminal sign pattern (the signs of the copies do not depend on the draws). -/
abbrev twoTerminalCopies {shape : LocalShape} (fixed : LocalFixed shape) :
    OriginalTerminalCopy fixed → UpperCopy :=
  upperPatternCopies (originalUpperDirections fixed) (leafCount fixed)

/-- The constants of the retained windows of the population. -/
def retainedTwoShifts {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (shift : LocalLabel shape → ℝ) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → ℝ := fun p =>
  originalTwoShift fixed epsilon N shift (retainedPopulationEnum κ grid p).2.val

/-- The constants of the discarded windows of the population. -/
def discardedTwoShifts {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (shift : LocalLabel shape → ℝ) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → ℝ := fun p =>
  originalTwoShift fixed epsilon N shift (discardedPopulationEnum κ grid p).2.val

/-- The radices of the discarded windows of the population. -/
def discardedRadices {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → ℕ := fun p =>
  localBaseRadix fixed epsilon N (discardedPopulationEnum κ grid p).2.val.1.2.1

/-- Paper, `integer-fixed.tex`: at a point of positive mass, the terminal two-readout
value of the original model is the two-readout lower quantity of the original lower datum with
zero residuals; tables and signs depend only on the fixed pattern (adapted copy of
`Local.eventually_originalTerminal_lowerCellData`, exact affine data). -/
theorem originalTwoTerminalValue_eq_twoLower {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (c d : ℕ) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hexact : DilTwoExactAffineForm grid data slopes)
    (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (hadmissible : ∀ h : OriginalUpperHistory fixed N, ∀ copy : OriginalTerminalCopy fixed,
      AdmissibleLeafShift fixed N (originalHistoryLeafShifts fixed N (leafCount fixed) h.1 copy))
    (point : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N))
    (hpoint : 0 < data.mass point.1)
    (hbound : ∀ shift : ℕ → ℤ, AdmissibleLeafShift fixed N shift →
      |(shiftedTreePoint fixed hs grid (data.datum point.1)
        (originalSampleInput fixed N (originalTerminalInput fixed N point.2.1 point.2.2))
          shift : ℝ)| ≤ 2 * N ^ (2 : ℕ)) :
    originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
        point.1 point.2.1 point.2.2 =
      twoLowerQuantity (localRadix fixed (localEpsilon fixed) N)
        (localInnerLength fixed (localEpsilon fixed) N) c d
        (retainedPopulationCellTables grid (twoTerminalCopies fixed) tableC)
        (retainedPopulationCellTables grid (twoTerminalCopies fixed) tableD)
        (retainedTwoShifts grid (shiftC point.1)) (retainedTwoShifts grid (shiftD point.1))
        (discardedRadices grid)
        (discardedPopulationCellTables grid (twoTerminalCopies fixed) tableC)
        (discardedPopulationCellTables grid (twoTerminalCopies fixed) tableD)
        (discardedTwoShifts grid (shiftC point.1)) (discardedTwoShifts grid (shiftD point.1))
        (originalTerminalLowerDatum hs grid data slopes hadmissible point 0 0) := by
  obtain ⟨i, v, draw, uniform⟩ := point
  dsimp only at hpoint hbound ⊢
  let datum := data.datum i
  let v' := originalTerminalInput fixed N v (draw, uniform)
  let model := originalUpperModel fixed hs grid weights datum (originalSampleInput fixed N v) hQ
  let copies : OriginalTerminalCopy fixed → UpperCopy := model.copies (leafCount fixed) draw
  let shifts := originalHistoryLeafShifts fixed N (leafCount fixed) draw
  have hcopies : OriginalCopyLeafOffsets fixed hs grid datum v' copies shifts :=
    originalUpperModel_terminal_copy_offsets fixed hs grid weights datum v hQ (draw, uniform)
  have hT := originalUpperModel_twoTerminal_original_sample fixed hs grid weights c d tableC
    tableD datum (shiftC i) (shiftD i) v hQ (parameterTree_leaf_count_pos fixed) hheight
    draw uniform
  have hroot : v' 0 = v 0 := originalTerminalInput_root fixed N v (draw, uniform)
  unfold originalTwoTerminalValue
  refine hT.trans ?_
  unfold twoLowerQuantity
  apply congrArg (fun z : ℂ => ‖z‖)
  unfold intervalMean intervalSum
  apply congrArg (fun z : ℂ => ((localInnerLength fixed (localEpsilon fixed) N : ℕ) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro n hn
  have hnlt := Finset.mem_range.mp hn
  have ht : |((0 + (n : ℤ) : ℤ) : ℝ)| ≤ 3 * (localInnerLength fixed (localEpsilon fixed) N : ℝ) := by
    simp only [zero_add, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (show n ≤ 3 * localInnerLength fixed (localEpsilon fixed) N by omega)
  have hstartEq (copy : OriginalTerminalCopy fixed) :
      actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v') +
          (datum.step : ℤ) * (0 + (n : ℤ)) + (copies copy).offset =
        shiftedTreePoint fixed hs grid datum (originalSampleInput fixed N v') (shifts copy) +
          (datum.step : ℤ) * (0 + (n : ℤ)) := by
    rw [originalCopyLeafOffsets_start fixed hs grid datum v' copies shifts hcopies copy]
    ring
  have hpar (copy : OriginalTerminalCopy fixed) :
      (copies copy).parity = (twoTerminalCopies fixed copy).parity :=
    upperHistoryCopies_parity _ _ _ _ _ _
  change upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      twoReadoutWindowFunction fixed (localEpsilon fixed) N c d tableC tableD datum
        (shiftC i) (shiftD i) j z)
      (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v') +
        (datum.step : ℤ) * (0 + (n : ℤ))) = _
  rw [original_lower_population_factorization grid copies]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p _
    let pair := retainedPopulationEnum (OriginalTerminalCopy fixed) grid p
    have hmem := Finset.mem_filter.1 pair.2.property
    have hlow := hmem.1
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hlow
    have hmod : Int.ModEq (datum.returnModulus : ℤ)
        (shiftedTreePoint fixed hs grid datum (originalSampleInput fixed N v') (shifts pair.1))
        ((v' 0).val : ℤ) :=
      ((retainedPopulationWindows grid shifts (hadmissible (draw, uniform)) p).toLowerCopy
        hs datum v' (hbound _ (hadmissible (draw, uniform) pair.1))).start_mod
    rw [hroot] at hmod
    have hrad : localBaseRadix fixed (localEpsilon fixed) N pair.2.val.1.2.1 =
        localRadix fixed (localEpsilon fixed) N := by
      rw [(fixed.retained_group_base pair.2.val.1 hmem.2.1).2, localBaseRadix_reference]
    have hslope := (hexact i hpoint (v 0)).1 pair.2.val.1 hmem.2.1
    have htarget : ((grid.targetModulus : ℕ) : ℝ) =
        (localBaseRadix fixed (localEpsilon fixed) N pair.2.val.1.2.1 : ℝ) ^ pair.2.val.2 := by
      rw [hrad, hmem.2.2, LocalGrid.targetModulus, Nat.cast_pow]
    dsimp only
    rw [hstartEq pair.1, hpar pair.1]
    rw [conj_twoReadoutWindowFunction_exact grid data slopes hexact i hpoint (v 0) c d tableC
      tableD (shiftC i) (shiftD i) pair.2.val hlow.2 _
      (hbound _ (hadmissible (draw, uniform) pair.1)) hmod _ _ ht]
    simp only [retainedPopulationCellTables, retainedTwoShifts, originalTwoShift,
      originalTerminalLowerDatum, originalPopulationLowerDatum, cubeLowerDatum,
      retainedPopulationWindows, CubeLowerWindow.start]
    rw [htarget, hslope, hrad]
    apply congrArg₂ (· * ·) <;> congr 3 <;> ring
  · apply Finset.prod_congr rfl
    intro p _
    let pair := discardedPopulationEnum (OriginalTerminalCopy fixed) grid p
    have hmem := Finset.mem_filter.1 pair.2.property
    have hlow := hmem
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hlow
    have hmod : Int.ModEq (datum.returnModulus : ℤ)
        (shiftedTreePoint fixed hs grid datum (originalSampleInput fixed N v') (shifts pair.1))
        ((v' 0).val : ℤ) :=
      ((discardedPopulationWindows grid shifts (hadmissible (draw, uniform)) p).toLowerCopy
        hs datum v' (hbound _ (hadmissible (draw, uniform) pair.1))).start_mod
    rw [hroot] at hmod
    dsimp only
    rw [hstartEq pair.1, hpar pair.1]
    rw [conj_twoReadoutWindowFunction_exact grid data slopes hexact i hpoint (v 0) c d tableC
      tableD (shiftC i) (shiftD i) pair.2.val hlow.1.2 _
      (hbound _ (hadmissible (draw, uniform) pair.1)) hmod _ _ ht]
    simp only [discardedPopulationCellTables, discardedTwoShifts, discardedRadices, originalTwoShift,
      originalTerminalLowerDatum, originalPopulationLowerDatum, cubeLowerDatum,
      discardedPopulationWindows, CubeLowerWindow.start, CubeLowerWindow.modulus, Nat.cast_pow]
    rfl

/-! ## The terminal moment -/

/-- The exact affine form (zero residual) is an affine form in the sense of `b:local-window`
(copy of the corresponding step of `DilTwoHypotheses.toLocalHypotheses`). -/
theorem dilTwoExactAffineForm_toLocal {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} {grid : LocalGrid fixed epsilon N} {count : ℕ} {data : LocalData shape count}
    {slopes : LocalSlopes shape count N} (h : DilTwoExactAffineForm grid data slopes) :
    LocalAffineForm grid data slopes := by
  intro index hpositive x
  obtain ⟨hretained, hexact⟩ := h index hpositive x
  refine ⟨hretained, ?_⟩
  intro z hz hmod label
  refine ⟨0, by simp, ?_, ?_⟩
  · intro t ht
    obtain ⟨multiple, hmultiple⟩ := hexact z hz hmod label t ht
    exact ⟨multiple, by rw [hmultiple]; simp⟩
  · intro u _
    simp only [Polynomial.eval_zero, abs_zero]
    positivity

/-- The cap on the cube dimension `n + 1` of the retained test (fixed by the model). -/
def twoCubeCap {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed + 1

/-- The cap on the number of retained copies of each slope (fixed by the model). -/
def twoCopyCap {shape : LocalShape} (fixed : LocalFixed shape) : ℕ :=
  Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed

/-- The constant of the retained Haar term after normalization of the data measure: the marginal
constant of the `c`-offsets is `c` times the original one. -/
def twoRetainedConstant {shape : LocalShape} (fixed : LocalFixed shape) (c : ℕ) (K : ℝ) : ℝ :=
  max fixed.massBound ((c : ℝ) * (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) * K

theorem twoRetainedConstant_nonneg {shape : LocalShape} (fixed : LocalFixed shape) (c : ℕ)
    {K : ℝ} (hK : 0 ≤ K) : 0 ≤ twoRetainedConstant fixed c K :=
  mul_nonneg ((fixed.massBound_pos.le).trans (le_max_left _ _)) hK

/-- Paper, `integer-fixed.tex`: under the unchanged original extended measure, the
terminal two-readout moment is bounded by the retained test `DilTwoRetainedTest` (Lemma
`b:two-slopes`) and the numerical lower error, on the original good event. Adapted copy of
`Local.eventually_original_terminal_cell_moment`: exact affine data, two readouts per window,
the retained window being the reference label at the retained height. -/
theorem eventually_original_terminal_two_moment {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hretained : fixed.retained = {fixed.reference}) (c d : ℕ) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (tableC tableD : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ ≤ 1 ∧ ‖tableD j v‖ ≤ 1) →
      (∀ j ∈ originalDiscardedWindows grid, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 →
          ‖tableC j v‖ = 1 ∧ ‖tableD j v‖ = 1) →
      ∀ (zeta retainedConstant : ℝ), 0 ≤ retainedConstant →
      DilTwoRetainedTest (shape.base fixed.reference.2.1)
        (dilTwoRadixExponent fixed (localEpsilon fixed) N) c d
        (shape.base_ge_two fixed.reference.2.1)
        (tableC ⟨fixed.reference, grid.retainedHeight⟩)
        (tableD ⟨fixed.reference, grid.retainedHeight⟩) (twoCubeCap fixed) (twoCopyCap fixed)
        zeta retainedConstant →
      ∀ (count : ℕ) (data : LocalData shape count), DilTwoHypotheses grid data →
      ∀ (shiftC shiftD : Fin count → LocalLabel shape → ℝ)
        (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤
          fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ sigma : ℝ, (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-1 / 10 : ℝ) ≤ sigma →
          sigma ≤ 1 →
          (∫ point in originalExtendedGood data event,
            originalTwoTerminalValue fixed hs grid weights c d tableC tableD data shiftC shiftD hQ
              point.1 point.2.1 point.2.2 ^
              (2 ^ (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid) + 1))
            ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
            (24 / sigma) ^
                (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid) + 1) *
              (twoRetainedConstant fixed c retainedConstant *
                (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-zeta)) +
            lowerErrorConstant
                (Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid) + 1)
                (2 * c * d *
                  Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)) 1
                (2 * c * localBaseCap shape) * sigma * fixed.massBound := by
  let A := Fintype.card (OriginalTerminalCopy fixed) * localWindowCap fixed
  filter_upwards [eventually_shiftedTreePoint_bound fixed hs,
    eventually_originalTerminal_marginals fixed hs,
    eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed,
    eventual_local_radix_bounds fixed, eventually_original_lower_lengths fixed A,
    eventually_originalHistoryLeafShifts_admissible fixed]
    with N hbound hmarg hheight hfullHeight hradix hlength hadm
  intro grid weights tableC tableD hboundT hunit zeta retainedConstant hK hretTest
    count data hh shiftC shiftD hpos hQ _ _
  have hloc : LocalHypotheses grid data := hh.toLocalHypotheses
  obtain ⟨_, hmassData, hroot, ⟨slopes, hexact, htests⟩, _⟩ := hh
  have hQ1 : 1 ≤ localRadix fixed (localEpsilon fixed) N := by omega
  obtain ⟨event, hmassEvent, hslope⟩ :=
    localSlopeTests_to_lowerDraw grid data slopes (dilTwoExactAffineForm_toLocal hexact) htests hQ1
  let hadmissible := fun history : OriginalUpperHistory fixed N =>
    hadm (leafCount fixed) le_rfl history.1
  refine ⟨event, hmassEvent, ?_⟩
  intro sigma hsigma hsigmaone
  let Omega := OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)
  let measure := originalExtendedMeasure data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ)
  let good : Set Omega := originalExtendedGood data event
  let Q := localRadix fixed (localEpsilon fixed) N
  let L := localInnerLength fixed (localEpsilon fixed) N
  let a := Fintype.card (OriginalDiscardedPopulation (OriginalTerminalCopy fixed) grid)
  let r := Fintype.card (OriginalRetainedPopulation (OriginalTerminalCopy fixed) grid)
  let copies := twoTerminalCopies fixed
  let TC := retainedPopulationCellTables grid copies tableC
  let TD := retainedPopulationCellTables grid copies tableD
  let UC := discardedPopulationCellTables grid copies tableC
  let UD := discardedPopulationCellTables grid copies tableD
  let radices : Fin a → ℕ := discardedRadices grid
  let actual : Omega → LowerAffineDatum a r := fun point =>
    originalTerminalLowerDatum hs grid data slopes hadmissible point 0 0
  let sC : Omega → Fin r → ℝ := fun point => retainedTwoShifts grid (shiftC point.1)
  let sD : Omega → Fin r → ℝ := fun point => retainedTwoShifts grid (shiftD point.1)
  let uC : Omega → Fin a → ℝ := fun point => discardedTwoShifts grid (shiftC point.1)
  let uD : Omega → Fin a → ℝ := fun point => discardedTwoShifts grid (shiftD point.1)
  let f : Omega → ℝ := fun point => originalTwoTerminalValue fixed hs grid weights c d tableC
    tableD data shiftC shiftD hQ point.1 point.2.1 point.2.2
  have hmeasure : measure.real Set.univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hmassData
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hcounts := original_lower_population_cards_le (κ := OriginalTerminalCopy fixed) grid
    (fun b => (hheight grid b).1)
  have ha : a ≤ A := hcounts.2
  have hr : r ≤ A := hcounts.1
  have hQpos : 0 < Q := by dsimp only [Q]; omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hsigmaPos : 0 < sigma := (Real.rpow_pos_of_pos hQr _).trans_le hsigma
  have hC : (1 : ℝ) ≤ 2 * c * localBaseCap shape := by
    have h1 : (1 : ℝ) ≤ localBaseCap shape := by exact_mod_cast localBaseCap_ge_one shape
    have h2 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    nlinarith
  have hC1 : (1 : ℝ) ≤ localBaseCap shape := by exact_mod_cast localBaseCap_ge_one shape
  have hfull (j : OriginalWindowIndex shape) (hj : j ∈ originalLowerWindows grid) :
      j ∈ originalFullWindows fixed (localEpsilon fixed) N := by
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Icc] at hj
    simp only [originalFullWindows, Finset.mem_sigma, Finset.mem_univ,
      true_and, Finset.mem_Icc]
    exact ⟨hj.1, hj.2.trans (hfullHeight grid j.1.2.1)⟩
  have hretTable (T : OriginalWindowIndex shape → ℕ → ℂ)
      (hT : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖T j v‖ ≤ 1) :
      ∀ j v, v < Q → ‖retainedPopulationCellTables grid copies T j v‖ ≤ 1 := by
    intro j v hv
    let pair := retainedPopulationEnum (OriginalTerminalCopy fixed) grid j
    have hmem := Finset.mem_filter.mp pair.2.property
    have hbase := (fixed.retained_group_base pair.2.val.1 hmem.2.1).2
    have hradixEq : localBaseRadix fixed (localEpsilon fixed) N pair.2.val.1.2.1 = Q := by
      rw [hbase, localBaseRadix_reference]
    change ‖conjugatePow _ (T pair.2.val v)‖ ≤ 1
    rw [norm_conjugatePow]
    exact hT pair.2.val (hfull pair.2.val hmem.1) v (by simpa only [hradixEq] using hv)
  have hTC := hretTable tableC (fun j hj v hv => (hboundT j hj v hv).1)
  have hTD := hretTable tableD (fun j hj v hv => (hboundT j hj v hv).2)
  have hdisTable (T : OriginalWindowIndex shape → ℕ → ℂ)
      (hT : ∀ j ∈ originalDiscardedWindows grid, ∀ v,
        v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖T j v‖ = 1) :
      ∀ j v, v < radices j → ‖discardedPopulationCellTables grid copies T j v‖ = 1 := by
    intro j v hv
    change ‖conjugatePow _ (T (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val v)‖ = 1
    rw [norm_conjugatePow]
    exact hT _ (discardedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.property v hv
  have hUC := hdisTable tableC (fun j hj v hv => (hunit j hj v hv).1)
  have hUD := hdisTable tableD (fun j hj v hv => (hunit j hj v hv).2)
  have hradices : ∀ j, 4 ≤ radices j ∧ radices j ≤ Q := fun j =>
    ⟨(hradix.2 _).2.2, localBaseRadix_le_selected fixed (localEpsilon fixed) N _⟩
  have hcompare : ∀ j, (Q : ℝ) ≤ (localBaseCap shape : ℝ) * radices j := fun j =>
    localBaseRadix_comparison fixed (localEpsilon fixed) N _
  have hpadRadices : ∀ j : Fin (a + 1),
      4 ≤ (Fin.cons (α := fun _ => ℕ) Q radices) j ∧
        (Fin.cons (α := fun _ => ℕ) Q radices) j ≤ Q := by
    intro j
    exact Fin.cases ⟨hQ, le_rfl⟩ hradices j
  have hpadCompare : ∀ j : Fin (a + 1),
      (Q : ℝ) ≤ (localBaseCap shape : ℝ) * (Fin.cons (α := fun _ => ℕ) Q radices) j := by
    intro j
    refine Fin.cases ?_ hcompare j
    exact le_mul_of_one_le_left (Nat.cast_nonneg Q) hC1
  have hpadUnit (U : Fin a → ℕ → ℂ) (hU : ∀ j v, v < radices j → ‖U j v‖ = 1) :
      ∀ j : Fin (a + 1), ∀ v,
        v < (Fin.cons (α := fun _ => ℕ) Q radices) j →
          ‖(Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) U) j v‖ = 1 := by
    intro j
    refine Fin.cases ?_ hU j
    intro v _
    simp
  have htestsPad : ∀ point ∈ good,
      SlopeNonresonance Q 50 (actual point).pad.retainedSlope 30 ∧
        ∀ j, LowerSlopeAlternative Q 50 ((actual point).pad.discardedSlopes j)
          (actual point).pad.retainedSlope := by
    intro point hpoint
    have ht := hslope point.1 hpoint.1 (point.2.1 0) hpoint.2
    refine ⟨ht.1, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact zero_lower_slope_alternative hQ1 ht.1
    · let window := discardedPopulationWindows grid
        (originalHistoryLeafShifts fixed N (leafCount fixed) point.2.2.1)
        (hadmissible point.2.2) i
      have hh := ht.2 window.label window.height window.height_pos window.height_le
        (discardedPopulationWindows_isDiscarded grid _ _ i)
      simpa only [LowerAffineDatum.pad, Fin.cons_succ, actual, originalTerminalLowerDatum,
        originalPopulationLowerDatum, cubeLowerDatum, CubeLowerWindow.modulus,
        Nat.cast_pow] using hh
  have hlower := integrated_twoLowerQuantity_power_le measure good hgood
    (by omega : 0 < a + 1) hQ hlength.1 hlength.2.1 (hlength.2.2 a ha) hd hdc
    TC TD hTC hTD sC sD (Fin.cons (α := fun _ => ℕ) Q radices) hpadRadices
    (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UC)
    (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UD) (hpadUnit UC hUC) (hpadUnit UD hUD)
    (fun point => Fin.cons 0 (uC point)) (fun point => Fin.cons 0 (uD point))
    hC1 hpadCompare hsigma hsigmaone (fun point => (actual point).pad) htestsPad
  have heq : (∫ point in good, f point ^ (2 ^ (a + 1)) ∂measure) =
      ∫ point in good, twoLowerQuantity Q L c d TC TD (sC point) (sD point)
        (Fin.cons (α := fun _ => ℕ) Q radices)
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UC)
        (Fin.cons (α := fun _ => ℕ → ℂ) (fun _ => 1) UD)
        (Fin.cons 0 (uC point)) (Fin.cons 0 (uD point)) (actual point).pad ^ (2 ^ (a + 1))
        ∂measure := by
    apply setIntegral_congr_fun hgood
    intro point hpoint
    apply congrArg (fun z : ℝ => z ^ (2 ^ (a + 1)))
    rw [twoLowerQuantity_pad]
    exact originalTwoTerminalValue_eq_twoLower fixed hs grid weights c d tableC tableD data
      slopes hexact shiftC shiftD hQ (hfullHeight grid) hadmissible point hpoint.1
      (fun shift hshift => hbound grid (data.datum point.1) (hroot point.1 hpoint.1).2
        (hroot point.1 hpoint.1).1 _ shift hshift)
  rw [heq]
  have hwin (j : Fin r) : (retainedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.val =
      ⟨fixed.reference, grid.retainedHeight⟩ := by
    have hmem := (Finset.mem_filter.mp
      (retainedPopulationEnum (OriginalTerminalCopy fixed) grid j).2.property).2
    obtain ⟨hl, hht⟩ := hmem
    rw [hretained, Finset.mem_singleton] at hl
    exact Sigma.ext hl (heq_of_eq hht)
  let cellC := tableC ⟨fixed.reference, grid.retainedHeight⟩
  let cellD := tableD ⟨fixed.reference, grid.retainedHeight⟩
  let par : Fin r → ℕ := fun j =>
    (copies (retainedPopulationEnum (OriginalTerminalCopy fixed) grid j).1).parity
  have hTCeq : TC = fun j v => conjugatePow (par j) (cellC v) := by
    funext j v
    simp only [TC, retainedPopulationCellTables, par, cellC]
    rw [hwin j]
  have hTDeq : TD = fun j v => conjugatePow (par j) (cellD v) := by
    funext j v
    simp only [TD, retainedPopulationCellTables, par, cellD]
    rw [hwin j]
  let sref : Omega → ℝ := fun point => originalTwoShift fixed (localEpsilon fixed) N
    (shiftC point.1) ⟨fixed.reference, grid.retainedHeight⟩
  have hsC (point : Omega) (j : Fin r) : sC point j = sref point := by
    simp only [sC, retainedTwoShifts, sref]
    rw [hwin j]
  let ρ : Omega → Fin r → ℝ := fun point => (actual point).retainedOffsets
  let β : Omega → Fin r → ℝ := fun point j => (c : ℝ) * ρ point j
  let β' : Omega → Fin r → ℝ := fun point j =>
    (d : ℝ) * ρ point j + sD point j + (d : ℝ) * Int.fract (-sref point / c)
  have hc : 0 < c := by omega
  have hpt (point : Omega) :
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
          (fun j => (c : ℝ) * (actual point).pad.retainedOffsets j + sC point j)
          (fun j => (d : ℝ) * (actual point).pad.retainedOffsets j + sD point j)) (a + 1) =
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d
          (fun j v => conjugatePow (par j) (cellC v)) (fun j v => conjugatePow (par j) (cellD v))
          (β point) (β' point)) (a + 1) := by
    rw [hTCeq, hTDeq]
    have hfun : (fun j => (c : ℝ) * (actual point).pad.retainedOffsets j + sC point j) =
        fun j => β point j + sref point := by
      funext j
      rw [hsC point j]
      rfl
    rw [hfun, twoSlope_correlation_shift Q c d hc _ _ (β point) _ (sref point) (a + 1)]
    rfl
  have hsel (point : Omega) :
      β point (referencePopulationIndex grid
        (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed))) = 0 := by
    simp only [β, ρ, actual]
    rw [originalTerminalLowerDatum_reference hs grid data slopes hadmissible point 0 0, mul_zero]
  have hmargβ : ∀ j, j ≠ referencePopulationIndex grid
        (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed)) →
      OriginalMarginalBound measure good
        (fun ω => windowOffsetResidues (pow_pos (by
          have := shape.base_ge_two fixed.reference.2.1; omega : 0 < shape.base fixed.reference.2.1)
          (dilTwoRadixExponent fixed (localEpsilon fixed) N)) (β ω) j)
        ((c : ℝ) * (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)) := by
    intro j hj
    exact originalMarginalBound_mul measure good (localRadix_positive fixed (localEpsilon fixed) N)
      c hc ρ j (hmarg grid weights count data hloc slopes hQ hpos inferInstance inferInstance
        good hadmissible (fun _ => 0) (fun _ => 0) j hj)
  have hra : a + 1 ≤ twoCubeCap fixed := Nat.add_le_add_right ha 1
  have hrr : r ≤ twoCopyCap fixed := hr
  have htest := hretTest (a + 1) hra r r hrr hrr
    (referencePopulationIndex grid
      (zeroUpperCopyIndex (originalUpperDirections fixed) (leafCount fixed))) par par
  have hbridge := setIntegral_le_of_twoSlopesTableBound measure good (a + 1)
    (shape.base fixed.reference.2.1) (dilTwoRadixExponent fixed (localEpsilon fixed) N) c d
    (shape.base_ge_two fixed.reference.2.1) _ _ _ hK htest β β' hsel hmargβ hmeasure
  have hQcast : ((shape.base fixed.reference.2.1 : ℝ) ^
      dilTwoRadixExponent fixed (localEpsilon fixed) N) = (Q : ℝ) := by
    simp only [Q, localRadix, dilTwoRadixExponent, Nat.cast_pow]
  rw [hQcast] at hbridge
  have hretainedIntegral :
      (∫ point in good, Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (ArithmeticTools.twoSlopeProduct (AddMonoidHom.id UnitAddCircle) Q c d TC TD
          (fun j => (c : ℝ) * (actual point).pad.retainedOffsets j + sC point j)
          (fun j => (d : ℝ) * (actual point).pad.retainedOffsets j + sD point j)) (a + 1)
          ∂measure) ≤
        twoRetainedConstant fixed c retainedConstant * (Q : ℝ) ^ (-zeta) := by
    rw [setIntegral_congr_fun hgood (fun point _ => hpt point)]
    refine hbridge.trans_eq ?_
    simp only [twoRetainedConstant]
  have hright := mul_le_mul_of_nonneg_left hretainedIntegral
    (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 24) hsigmaPos.le) (a + 1))
  have herror := mul_le_mul_of_nonneg_left
    ((measureReal_mono (Set.subset_univ good) (μ := measure)).trans hmeasure)
    (mul_nonneg (lowerErrorConstant_nonneg (a + 1) (2 * c * d * r) 1
      (by positivity : (0 : ℝ) ≤ 2 * c * localBaseCap shape)) hsigmaPos.le)
  exact hlower.trans (add_le_add hright herror)

end GelfondSarnak.AutomaticOrbits
