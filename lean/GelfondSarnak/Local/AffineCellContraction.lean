import GelfondSarnak.Local.CellMomentBudget
import GelfondSarnak.Local.AffineTerminalCellMoment
import GelfondSarnak.Local.AffineCellOriginalClosing

/-! # Complete original affine cell contraction from the retained Haar test -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-lowform and b:thm-window-transfer. The literal affine terminal norm lies
in the unit interval for actual bounded cells, without a unit retained factor. -/
theorem affineOriginalCellPairTerminal_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalLowerWindows grid,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
    (datum : LocalDatum shape) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N ×
      AffineOriginalDrawSample fixed (localEpsilon fixed) N) (x : ℤ) :
    0 ≤ affineOriginalCellPairTerminal fixed grid table datum pairs x ∧
      affineOriginalCellPairTerminal fixed grid table datum pairs x ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply norm_intervalMean_le
  intro t
  apply norm_upperCopyProduct_le_one
  intro z
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j hj => norm_cellValue_le_one
      (localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1)
      (table j) (hbound j hj) _)

/-- Paper: b:sp-aff, lower elimination and b:thm-window-transfer. A fixed positive retained Haar
exponent bounds the actual affine terminal integral under its original pair law. The original
exceptional mass and all actual finite population counts are absorbed by the same numerical
cell-moment budget. -/
theorem exists_affine_terminal_cell_contraction {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1)
    (zeta retainedConstant : ℝ) (hzeta : 0 < zeta)
    (hretainedConstant : 0 ≤ retainedConstant) :
    ∃ gain constant : ℝ, 0 < gain ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
        (table : OriginalWindowIndex shape → ℕ → ℂ),
        (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
        (∀ j ∈ originalDiscardedWindows grid,
          ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
        WindowRetainedTest grid (fun label height => table ⟨label, height⟩)
          zeta retainedConstant →
        ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
        ∀ (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
          (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
          (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
          (∫ point, affineOriginalCellPairTerminal fixed grid table (data.datum point.1)
            point.2.2 (point.2.1.val : ℤ)
            ∂affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ
              (originalUpperDirections fixed 0) (originalUpperFallback grid) hfallback)) ≤
            constant * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-gain) := by
  let κ := AffinePairCopy (originalUpperDirections fixed 0)
  let A := Fintype.card κ * localWindowCap fixed + 1
  obtain ⟨gain, constant, hgain, hconstant, hbudget⟩ :=
    exists_uniform_cell_moment_contraction A A shape.degree
      (localBaseCap shape) fixed.massBound fixed.badBound zeta retainedConstant
      (Nat.cast_nonneg _) fixed.massBound_pos.le fixed.badBound_pos.le hzeta hretainedConstant
  refine ⟨gain, constant, hgain, hconstant, ?_⟩
  filter_upwards [eventually_affine_terminal_cell_moment fixed hs,
    eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed,
    eventually_ge_atTop (1 : ℝ)] with N hmoment hheight hfullHeight hN
  intro grid table hbound hunit hretained count data hh hroot hQ hfallback
  obtain ⟨event, hmassEvent, hmomentEvent⟩ :=
    hmoment grid table hbound hunit zeta retainedConstant hretained count data hh hroot hQ hfallback
  let Omega := AffineExtendedState N count (AffineOriginalPairs fixed N)
  let kernel := affineOriginalPairKernel grid data hs hroot hQ
    (originalUpperDirections fixed 0) (originalUpperFallback grid) hfallback
  let measure := affineExtendedMeasure data kernel
  let good : Set Omega := affineExtendedGood data event
  let f : Omega → ℝ := fun point => affineOriginalCellPairTerminal fixed grid table
    (data.datum point.1) point.2.2 (point.2.1.val : ℤ)
  have hboundLower : ∀ j ∈ originalLowerWindows grid,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1 := by
    intro j hj v hv
    apply hbound j _ v hv
    rw [original_windows_partition grid (hfullHeight grid)]
    exact Finset.mem_union_left _ hj
  have hf (point : Omega) : 0 ≤ f point ∧ f point ≤ 1 :=
    affineOriginalCellPairTerminal_bounds fixed grid table hboundLower
      (data.datum point.1) point.2.2 (point.2.1.val : ℤ)
  have hZ : 0 < localOuterLength N := affineOriginalPoolLength_pos fixed hN 1
  have hmass : measure.real univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.1
  have hgood : MeasurableSet good := (Set.toFinite good).measurableSet
  have hbad : measure.real goodᶜ ≤
      fixed.badBound / localRadix fixed (localEpsilon fixed) N := by
    rw [affineExtendedGood_complement_mass]
    exact hmassEvent
  have hcounts := original_lower_population_cards_le (κ := κ) grid
    (fun b => (hheight grid b).1)
  have hs_eq : originalUpperStageCount fixed = 1 := if_pos hs
  have ha : windowLowerCubeSize grid ≤ A := by
    have hcard :
        (fun s => Fintype.card (OriginalDiscardedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1)
          (originalUpperStageCount fixed) =
        Fintype.card (OriginalDiscardedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) 1) grid) + 1 :=
      congrArg (fun s => Fintype.card (OriginalDiscardedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1) hs_eq
    have hcard_eq : Fintype.card (OriginalDiscardedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) 1) grid) =
        Fintype.card (OriginalDiscardedPopulation κ grid) :=
      Fintype.card_congr (Equiv.refl _)
    change (fun s => Fintype.card (OriginalDiscardedPopulation
      (UpperCopyIndex (originalUpperDirections fixed) s) grid) + 1)
      (originalUpperStageCount fixed) ≤ A
    rw [hcard, hcard_eq]
    exact Nat.add_le_add_right hcounts.2 1
  have hr : Fintype.card (WindowRetainedIndex grid) ≤ A := by
    have hcard :
        (fun s => Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) s) grid))))
          (originalUpperStageCount fixed) =
        Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
          (UpperCopyIndex (originalUpperDirections fixed) 1) grid))) :=
      congrArg (fun s => Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) s) grid)))) hs_eq
    have hcard_eq : Fintype.card (OriginalRetainedPopulation
        (UpperCopyIndex (originalUpperDirections fixed) 1) grid) =
        Fintype.card (OriginalRetainedPopulation κ grid) :=
      Fintype.card_congr (Equiv.refl _)
    change (fun s => Fintype.card (Fin (Fintype.card (OriginalRetainedPopulation
      (UpperCopyIndex (originalUpperDirections fixed) s) grid))))
      (originalUpperStageCount fixed) ≤ A
    rw [hcard, Fintype.card_fin, hcard_eq]
    exact hcounts.1.trans (Nat.le_succ (Fintype.card κ * localWindowCap fixed))
  exact hbudget Omega measure hmass f (measurable_of_countable f)
    (fun point => (hf point).1) (fun point => (hf point).2) good hgood
    (localRadix fixed (localEpsilon fixed) N : ℝ)
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (windowLowerCubeSize grid) (Fintype.card (WindowRetainedIndex grid)) ha hr hbad hmomentEvent

/-- Paper: b:sp-aff, b:sp-iteration and b:thm-window-transfer. The actual original affine cell
target has a uniform positive saving. The same retained test remains unchanged; only upper and
discarded ordinary cells are unit before convexification. -/
theorem exists_affine_cell_contraction_unit_ordinary {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1)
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
    exists_affine_terminal_cell_contraction fixed hs zeta retainedConstant hzeta hretainedConstant
  refine ⟨finalMomentGain c (2 ^ originalUpperDirections fixed 0),
    affineOriginalClosingConstant fixed K 0,
    finalMomentGain_pos hc (pow_pos (by decide : 0 < 2) _),
    affineOriginalClosingConstant_pos fixed K 0, ?_⟩
  filter_upwards [hterminal, eventually_affine_cell_local_from_terminal fixed hs,
    eventually_originalUpper_radix fixed, eventually_original_lower_lt_upper fixed,
    eventually_ge_atTop (1 : ℝ)] with N hterm hclose hQ hheight hN
  intro grid table hbound hupper hdiscarded hretained count data hh amplitude hamp
  have hfallback := originalUpperFallback_mem grid (hheight grid fixed.reference.2.1)
  have h := hclose hN grid table hbound hupper count data hh amplitude hamp hQ hfallback
    c K 0 hc hK.le (le_refl 0)
  apply (by simpa only [mul_one] using h)
  simpa only [mul_one, zero_div, add_zero] using
    hterm grid table hbound hdiscarded hretained count data hh
      (fun i hi => (hh.2.1 i hi).2) hQ hfallback

end GelfondSarnak.Local
