import GelfondSarnak.Local.CubeLowerCellData
import GelfondSarnak.Local.PopulationLowerData
import GelfondSarnak.Local.OriginalCellMeanSubstitution
import GelfondSarnak.Local.HistorySigns

/-! # Exact original lower populations with independently assigned cell tables

The original retained/discarded enumerations, labels, heights, starts and
static conjugations are all kept. Table choices follow the geometric data.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing Filter

/-- The actual retained copied tables, with every original cube conjugation. -/
def retainedPopulationCellTables {kappa : Type*} [Fintype kappa] {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (copies : kappa → UpperCopy) (table : OriginalWindowIndex shape → ℕ → ℂ) :
    Fin (Fintype.card (OriginalRetainedPopulation kappa grid)) → ℕ → ℂ := fun index v =>
  let pair := retainedPopulationEnum kappa grid index
  conjugatePow (copies pair.1).parity (table pair.2.val v)

/-- The actual discarded copied tables, with exactly the same original signs. -/
def discardedPopulationCellTables {kappa : Type*} [Fintype kappa] {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (copies : kappa → UpperCopy) (table : OriginalWindowIndex shape → ℕ → ℂ) :
    Fin (Fintype.card (OriginalDiscardedPopulation kappa grid)) → ℕ → ℂ := fun index v =>
  let pair := discardedPopulationEnum kappa grid index
  conjugatePow (copies pair.1).parity (table pair.2.val v)

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer.
Actual retained tables depend only on the original finite cube pattern,
and are fixed before the original history is integrated. -/
theorem retainedPopulationCellTables_history {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) {delta : Type*}
    (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → delta → Fin (directions n) → ℤ)
    (n : ℕ) (history : Probability.History delta n) :
    retainedPopulationCellTables grid (upperHistoryCopies directions D read n history) table =
      retainedPopulationCellTables grid (upperPatternCopies directions n) table := by
  funext index v
  simp only [retainedPopulationCellTables, upperHistoryCopies_parity, upperPatternCopies]

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer.
Actual discarded tables also retain only their original static signs. -/
theorem discardedPopulationCellTables_history {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ) {delta : Type*}
    (directions : ℕ → ℕ) (D : ℕ → ℤ)
    (read : (n : ℕ) → delta → Fin (directions n) → ℤ)
    (n : ℕ) (history : Probability.History delta n) :
    discardedPopulationCellTables grid (upperHistoryCopies directions D read n history) table =
      discardedPopulationCellTables grid (upperPatternCopies directions n) table := by
  funext index v
  simp only [discardedPopulationCellTables, upperHistoryCopies_parity, upperPatternCopies]

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer.
One actual copied original factor equals its literal cell at the true
lower-copy start, with its cube sign absorbed in the cell table. -/
theorem conjugate_original_cell_eq_actual {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) (window : CubeLowerWindow grid)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (copy : UpperCopy) (X t : ℤ)
    (hstart : window.start hs datum v = X + copy.offset) :
    conjugatePow copy.parity
      (originalCellWindowFunction fixed (localEpsilon fixed) N table datum
        ⟨window.label, window.height⟩ (X + (datum.step : ℤ) * t + copy.offset)) =
      window.actualCellValue hs datum v
        (fun cell => conjugatePow copy.parity (table ⟨window.label, window.height⟩ cell)) t := by
  have harg : ((X + (datum.step : ℤ) * t + copy.offset : ℤ) : ℝ) =
      (window.start hs datum v : ℝ) + (datum.step : ℝ) * (t : ℝ) := by
    rw [hstart]
    push_cast
    ring
  simp only [originalCellWindowFunction, CubeLowerWindow.actualCellValue,
    CubeLowerWindow.modulus, Nat.cast_pow, harg]

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer.
The whole signed original lower population is exactly the two original
Fin-enumerations with their actual copied cell tables and starts. -/
theorem original_population_lower_cell_product {kappa : Type*} [Fintype kappa]
    {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (copies : kappa → UpperCopy) (shifts : kappa → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (hcopies : OriginalCopyLeafOffsets fixed hs grid datum v copies shifts)
    (table : OriginalWindowIndex shape → ℕ → ℂ) (t : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z)
      (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) + (datum.step : ℤ) * t) =
        cubeLowerCellProduct hs datum v (retainedPopulationWindows grid shifts hadmissible)
          (discardedPopulationWindows grid shifts hadmissible)
          (retainedPopulationCellTables grid copies table)
          (discardedPopulationCellTables grid copies table) t := by
  rw [original_lower_population_factorization]
  unfold cubeLowerCellProduct
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro index _
    exact conjugate_original_cell_eq_actual hs grid datum v
      (retainedPopulationWindows grid shifts hadmissible index) table
      (copies (retainedPopulationEnum kappa grid index).1) _ t
      (originalCopyLeafOffsets_start fixed hs grid datum v copies shifts hcopies _)
  · apply Finset.prod_congr rfl
    intro index _
    exact conjugate_original_cell_eq_actual hs grid datum v
      (discardedPopulationWindows grid shifts hadmissible index) table
      (copies (discardedPopulationEnum kappa grid index).1) _ t
      (originalCopyLeafOffsets_start fixed hs grid datum v copies shifts hcopies _)

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix, b:thm-window-transfer. The original hypotheses
construct the same valid final datum for the exact original population; every later cell-table
product has exactly the original interval norm. -/
theorem eventually_originalPopulation_lowerCellData {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count) (slopes : LocalSlopes shape count N),
      LocalAffineForm grid data slopes → LocalSlopeTests grid data slopes →
      (∀ index, 0 < data.mass index →
        (data.datum index).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧ LocalRootTests grid (data.datum index)) →
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ index : Fin count, 0 < data.mass index →
        ∀ v : OriginalTreeSample fixed N, (index, v 0) ∉ event →
        ∀ (kappa : Type*) [Fintype kappa] (copies : kappa → UpperCopy)
          (shifts : kappa → ℕ → ℤ)
          (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy)),
          OriginalCopyLeafOffsets fixed hs grid (data.datum index) v copies shifts →
          ∃ (rg : Fin (Fintype.card (OriginalRetainedPopulation kappa grid)) → Polynomial ℝ)
            (dg : Fin (Fintype.card (OriginalDiscardedPopulation kappa grid)) → Polynomial ℝ),
            let actual := originalPopulationLowerDatum hs grid (data.datum index) v
              (slopes index (v 0)) shifts hadmissible rg dg
            actual.Valid (localRadix fixed (localEpsilon fixed) N)
              (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
            ∀ table : OriginalWindowIndex shape → ℕ → ℂ,
              ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N) (fun t =>
                upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
                  originalCellWindowFunction fixed (localEpsilon fixed) N table (data.datum index) j z)
                  (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v) +
                    ((data.datum index).step : ℤ) * t))‖ =
                lowerCellAffineQuantity (localRadix fixed (localEpsilon fixed) N)
                  (localInnerLength fixed (localEpsilon fixed) N)
                  (retainedPopulationCellTables grid copies table)
                  (fun j => localBaseRadix fixed (localEpsilon fixed) N
                    (discardedPopulationWindows grid shifts hadmissible j).label.2.1)
                  (discardedPopulationCellTables grid copies table) actual := by
  filter_upwards [eventually_originalCube_lowerCellData fixed hs] with N hgood
  intro grid count data slopes hform htests hroot
  obtain ⟨event, hmass, hvalid⟩ := hgood grid count data slopes hform htests hroot
  refine ⟨event, hmass, ?_⟩
  intro index hindex v hv kappa _ copies shifts hadmissible hcopies
  obtain ⟨rg, dg, hdata, heq⟩ := hvalid index hindex v hv _ _
    (retainedPopulationWindows grid shifts hadmissible)
    (discardedPopulationWindows grid shifts hadmissible)
    (retainedPopulationWindows_isRetained grid shifts hadmissible)
    (discardedPopulationWindows_isDiscarded grid shifts hadmissible)
  refine ⟨rg, dg, hdata, ?_⟩
  intro table
  have hproduct : (fun t => upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalCellWindowFunction fixed (localEpsilon fixed) N table (data.datum index) j z)
      (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v) +
        ((data.datum index).step : ℤ) * t)) =
      cubeLowerCellProduct hs (data.datum index) v
        (retainedPopulationWindows grid shifts hadmissible)
        (discardedPopulationWindows grid shifts hadmissible)
        (retainedPopulationCellTables grid copies table)
        (discardedPopulationCellTables grid copies table) := by
    funext t
    exact original_population_lower_cell_product fixed hs grid (data.datum index) v
      copies shifts hadmissible hcopies table t
  rw [hproduct]
  exact heq (retainedPopulationCellTables grid copies table)
    (discardedPopulationCellTables grid copies table)

end GelfondSarnak.Local
