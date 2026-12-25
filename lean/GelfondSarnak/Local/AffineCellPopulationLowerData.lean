import GelfondSarnak.Local.AffinePopulationLowerData
import GelfondSarnak.Local.AffineCellLowerData
import GelfondSarnak.Local.PopulationLowerCellData
import GelfondSarnak.Local.AffineStaticPopulation

/-! # The unchanged affine copied population for actual cell tables -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Drawing Probability Filter

variable {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
  (grid : LocalGrid fixed (localEpsilon fixed) N)

/-- Paper: b:sp-lowform and b:thm-window-transfer. The retained affine tables are fixed
by the actual mask parities before the original draws are integrated. -/
theorem affine_retained_cells_static (table : OriginalWindowIndex shape → ℕ → ℂ)
    {a B : ℕ} (pairs : Fin a → Fin B × Fin B) :
    retainedPopulationCellTables grid (affinePairCopies pairs) table =
      retainedPopulationCellTables grid (affineStaticCopies a) table := by
  funext j v
  simp only [retainedPopulationCellTables, affinePairCopies_parity, affineStaticCopies]

/-- Paper: b:sp-lowform and b:thm-window-transfer. The discarded affine tables have the
same static cube signs under the unchanged original drawing law. -/
theorem affine_discarded_cells_static (table : OriginalWindowIndex shape → ℕ → ℂ)
    {a B : ℕ} (pairs : Fin a → Fin B × Fin B) :
    discardedPopulationCellTables grid (affinePairCopies pairs) table =
      discardedPopulationCellTables grid (affineStaticCopies a) table := by
  funext j v
  simp only [discardedPopulationCellTables, affinePairCopies_parity, affineStaticCopies]

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer. Every actual affine copied
original factor is exactly its original shifted lower window with the original cube
conjugation in its actual table. -/
theorem originalAffinePopulationWindow_cellFactor (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (table : OriginalWindowIndex shape → ℕ → ℂ) (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (copy : κ) (j : OriginalWindowIndex shape) (hj : j ∈ originalLowerWindows grid) (t : ℤ) :
    conjugatePow (copies copy).parity (originalCellWindowFunction fixed (localEpsilon fixed) N table datum j
      ((x.val : ℤ) + (datum.step : ℤ) * t + (copies copy).offset)) =
      (originalAffinePopulationWindow grid copies hbound copy j hj).actualCellValue datum x
        (fun v => conjugatePow (copies copy).parity (table j v)) t := by
  have harg : (((x.val : ℤ) + (datum.step : ℤ) * t + (copies copy).offset : ℤ) : ℝ) =
      (((x.val : ℤ) + (copies copy).offset : ℤ) : ℝ) + (datum.step : ℝ) * (t : ℝ) := by
    push_cast
    ring
  simp only [originalCellWindowFunction, harg,
    originalAffinePopulationWindow, AffineLowerWindow.actualCellValue,
    AffineLowerWindow.start, AffineLowerWindow.modulus, Nat.cast_pow]

/-- Paper: b:sp-iteration, b:sp-lowform, b:thm-window-transfer. The exact original
degree-one lower product equals the finite retained/discarded lower product with every
original copied cell table. -/
theorem original_affine_population_cell_product (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (table : OriginalWindowIndex shape → ℕ → ℂ) (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N) (t : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalCellWindowFunction fixed (localEpsilon fixed) N table datum j z)
      ((x.val : ℤ) + (datum.step : ℤ) * t) =
        affineLowerCellProduct datum x (retainedAffinePopulationWindows grid copies hbound)
          (discardedAffinePopulationWindows grid copies hbound)
          (retainedPopulationCellTables grid copies table) (discardedPopulationCellTables grid copies table) t := by
  rw [original_lower_population_factorization]
  unfold affineLowerCellProduct
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p _
    exact originalAffinePopulationWindow_cellFactor grid datum x table copies hbound
      (retainedPopulationEnum κ grid p).1 (retainedPopulationEnum κ grid p).2.val
      (Finset.mem_filter.1 (retainedPopulationEnum κ grid p).2.property).1 t
  · apply Finset.prod_congr rfl
    intro p _
    exact originalAffinePopulationWindow_cellFactor grid datum x table copies hbound
      (discardedPopulationEnum κ grid p).1 (discardedPopulationEnum κ grid p).2.val
      (Finset.mem_filter.1 (discardedPopulationEnum κ grid p).2.property).1 t

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix, b:thm-window-transfer. In the actual affine
branch, the original hypotheses construct the complete valid lower datum for every original
finite copied population, and the original actual cell-product norm is exactly its lower
affine quantity. -/
theorem originalAffine_population_lowerCellData (hs : shape.degree = 1) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hroot : ∀ index, 0 < data.mass index → LocalRootTests grid (data.datum index)) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index → ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (κ : Type*) [Fintype κ] (copies : κ → UpperCopy)
        (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N),
        ∃ (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
          (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ),
          let actual := originalAffinePopulationDatum grid (data.datum index) x (slopes index x) copies hbound rg dg
          actual.Valid (localRadix fixed (localEpsilon fixed) N)
            (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
          ∀ table : OriginalWindowIndex shape → ℕ → ℂ,
            ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N) (fun t =>
              upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
                originalCellWindowFunction fixed (localEpsilon fixed) N table (data.datum index) j z)
                ((x.val : ℤ) + ((data.datum index).step : ℤ) * t))‖ =
              lowerCellAffineQuantity (localRadix fixed (localEpsilon fixed) N)
                (localInnerLength fixed (localEpsilon fixed) N) (retainedPopulationCellTables grid copies table)
                (fun j => localBaseRadix fixed (localEpsilon fixed) N
                  (discardedAffinePopulationWindows grid copies hbound j).label.2.1)
                (discardedPopulationCellTables grid copies table) actual := by
  obtain ⟨event, hmass, hvalid⟩ := originalAffine_lowerCellData fixed hs grid data slopes hform htests hroot
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx κ _ copies hbound
  obtain ⟨rg, dg, hdata, heq⟩ := hvalid index hindex x hx _ _
    (retainedAffinePopulationWindows grid copies hbound) (discardedAffinePopulationWindows grid copies hbound)
    (retainedAffinePopulationWindows_isRetained grid copies hbound)
    (discardedAffinePopulationWindows_isDiscarded grid copies hbound)
  refine ⟨rg, dg, hdata, ?_⟩
  intro table
  have hproduct : (fun t => upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalCellWindowFunction fixed (localEpsilon fixed) N table (data.datum index) j z)
      ((x.val : ℤ) + ((data.datum index).step : ℤ) * t)) =
      affineLowerCellProduct (data.datum index) x (retainedAffinePopulationWindows grid copies hbound)
        (discardedAffinePopulationWindows grid copies hbound)
        (retainedPopulationCellTables grid copies table) (discardedPopulationCellTables grid copies table) := by
    funext t
    exact original_affine_population_cell_product grid (data.datum index) x table copies hbound t
  rw [hproduct]
  exact heq (retainedPopulationCellTables grid copies table) (discardedPopulationCellTables grid copies table)

end GelfondSarnak.Local
