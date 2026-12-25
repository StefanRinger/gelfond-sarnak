import GelfondSarnak.Local.AffineEpsilonPopulationWeights
import GelfondSarnak.Local.AffineEpsilonLowerData

/-! # The complete actual affine population at the supplied epsilon

The actual original lower windows, finite enumerations, pair displacements
and signed weights are preserved. The copied datum is constructed on the
same original good event before the digit weights are supplied.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Probability Filter
open scoped BigOperators

variable {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
  (grid : LocalGrid fixed epsilon N)

/-- One literal original lower window at its actual affine copied displacement. -/
def originalAffinePopulationWindowAtEpsilon (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (copy : κ) (j : OriginalWindowIndex shape) (hj : j ∈ originalLowerWindows grid) : AffineLowerWindowAtEpsilon grid where
  label := j.1
  height := j.2
  height_pos := by
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc] at hj
    exact hj.1
  height_le := by
    simp only [originalLowerWindows, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc] at hj
    exact hj.2
  shift := (copies copy).offset
  shift_bound := hbound copy

/-- The affine retained population uses exactly the original retained finite enumeration. -/
def retainedAffinePopulationWindowsAtEpsilon (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → AffineLowerWindowAtEpsilon grid := fun p =>
  let pair := retainedPopulationEnum κ grid p
  originalAffinePopulationWindowAtEpsilon grid copies hbound pair.1 pair.2.val (Finset.mem_filter.1 pair.2.property).1

/-- Every other original affine lower factor appears in the exact discarded finite enumeration. -/
def discardedAffinePopulationWindowsAtEpsilon (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → AffineLowerWindowAtEpsilon grid := fun p =>
  let pair := discardedPopulationEnum κ grid p
  originalAffinePopulationWindowAtEpsilon grid copies hbound pair.1 pair.2.val (Finset.mem_filter.1 pair.2.property).1

/-- Paper: b:sp-lowform. Every affine retained pair keeps the original retained label and exact
retained height. -/
theorem retainedAffinePopulationWindowsAtEpsilon_isRetained (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (p : Fin (Fintype.card (OriginalRetainedPopulation κ grid))) :
    (retainedAffinePopulationWindowsAtEpsilon grid copies hbound p).IsRetained :=
  (Finset.mem_filter.1 (retainedPopulationEnum κ grid p).2.property).2

/-- Paper: b:sp-lowform. Every affine discarded pair is precisely outside the original retained
height-label population. -/
theorem discardedAffinePopulationWindowsAtEpsilon_isDiscarded (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (p : Fin (Fintype.card (OriginalDiscardedPopulation κ grid))) :
    (discardedAffinePopulationWindowsAtEpsilon grid copies hbound p).IsDiscarded := by
  have h := (Finset.mem_filter.1 (discardedPopulationEnum κ grid p).2.property).2
  exact fun hlabel hheight => h ⟨hlabel, hheight⟩

/-- Paper: b:sp-lowform. The affine zero copy enumerates exactly the original reference window. -/
theorem retainedAffinePopulationWindowsAtEpsilon_reference (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (zeroCopy : κ) (hzero : (copies zeroCopy).offset = 0) :
    retainedAffinePopulationWindowsAtEpsilon grid copies hbound (referencePopulationIndex grid zeroCopy) =
      AffineLowerWindowAtEpsilon.reference grid := by
  simp only [retainedAffinePopulationWindowsAtEpsilon, retainedPopulationEnum_reference,
    originalAffinePopulationWindowAtEpsilon, hzero, AffineLowerWindowAtEpsilon.reference]

/-- Paper: b:sp-iteration, b:sp-lowform. Every actual affine copied original factor is exactly its
original shifted lower window with both original signs included. -/
theorem originalAffinePopulationWindowAtEpsilon_factor (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (weights : LocalWeights shape) (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (copy : κ) (j : OriginalWindowIndex shape) (hj : j ∈ originalLowerWindows grid) (t : ℤ) :
    conjugatePow (copies copy).parity (originalWindowFunction fixed epsilon N weights datum j
      ((x.val : ℤ) + (datum.step : ℤ) * t + (copies copy).offset)) =
      (originalAffinePopulationWindowAtEpsilon grid copies hbound copy j hj).actualWindow datum x
        (signedDigitWeight ((copies copy).parity + j.1.1.val) (weights j.1.2.1 j.1.2.2)) t := by
  rw [conjugatePow_originalWindowFunction]
  have harg : (((x.val : ℤ) + (datum.step : ℤ) * t + (copies copy).offset : ℤ) : ℝ) =
      (((x.val : ℤ) + (copies copy).offset : ℤ) : ℝ) + (datum.step : ℝ) * (t : ℝ) := by
    push_cast
    ring
  rw [harg]
  simp only [originalAffinePopulationWindowAtEpsilon, AffineLowerWindowAtEpsilon.actualWindow,
    AffineLowerWindowAtEpsilon.start, AffineLowerWindowAtEpsilon.modulus, Nat.cast_pow]

/-- Paper: b:sp-iteration, b:sp-lowform. The exact original degree-one lower product equals the
finite retained/discarded lower product with every original signed copied weight. -/
theorem original_affine_population_product_atEpsilon (datum : LocalDatum shape)
    (x : Fin (localOuterLength N)) (weights : LocalWeights shape) (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N) (t : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalWindowFunction fixed epsilon N weights datum j z)
      ((x.val : ℤ) + (datum.step : ℤ) * t) =
        affineLowerProductAtEpsilon datum x (retainedAffinePopulationWindowsAtEpsilon grid copies hbound)
          (discardedAffinePopulationWindowsAtEpsilon grid copies hbound)
          (retainedPopulationWeightsAtEpsilon grid copies weights) (discardedPopulationWeightsAtEpsilon grid copies weights) t := by
  rw [original_lower_population_factorization]
  unfold affineLowerProductAtEpsilon
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p _
    exact originalAffinePopulationWindowAtEpsilon_factor grid datum x weights copies hbound
      (retainedPopulationEnum κ grid p).1 (retainedPopulationEnum κ grid p).2.val
      (Finset.mem_filter.1 (retainedPopulationEnum κ grid p).2.property).1 t
  · apply Finset.prod_congr rfl
    intro p _
    exact originalAffinePopulationWindowAtEpsilon_factor grid datum x weights copies hbound
      (discardedPopulationEnum κ grid p).1 (discardedPopulationEnum κ grid p).2.val
      (Finset.mem_filter.1 (discardedPopulationEnum κ grid p).2.property).1 t

/-- The final actual affine datum of the complete original finite copied population. -/
def originalAffinePopulationDatumAtEpsilon (datum : LocalDatum shape) (x : Fin (localOuterLength N))
    (slopes : LocalLabel shape → ℝ) (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ) :
    LowerAffineDatum (Fintype.card (OriginalDiscardedPopulation κ grid)) (Fintype.card (OriginalRetainedPopulation κ grid)) :=
  affineLowerDatumAtEpsilon datum x slopes (retainedAffinePopulationWindowsAtEpsilon grid copies hbound)
    (discardedAffinePopulationWindowsAtEpsilon grid copies hbound) rg dg

/-- Paper: b:sp-lowform. The exact zero-copy original reference has zero offset in the complete
affine population datum. -/
theorem originalAffinePopulationDatumAtEpsilon_reference (datum : LocalDatum shape) (x : Fin (localOuterLength N))
    (slopes : LocalLabel shape → ℝ) (copies : κ → UpperCopy)
    (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N)
    (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ)
    (zeroCopy : κ) (hzero : (copies zeroCopy).offset = 0) :
    (originalAffinePopulationDatumAtEpsilon grid datum x slopes copies hbound rg dg).retainedOffsets
      (referencePopulationIndex grid zeroCopy) = 0 :=
  affineLowerDatumAtEpsilon_reference_offset datum x slopes _ _ rg dg _
    (retainedAffinePopulationWindowsAtEpsilon_reference grid copies hbound zeroCopy hzero)

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix. In the actual affine branch, the original hypotheses
construct the complete valid lower datum for every original finite copied population, and the
original signed product norm is exactly its lower affine quantity. -/
theorem originalAffine_population_lowerData_atEpsilon (hs : shape.degree = 1) {count : ℕ}
    (data : LocalData shape count) (slopes : LocalSlopes shape count N)
    (hform : LocalAffineForm grid data slopes) (htests : LocalSlopeTests grid data slopes)
    (hroot : ∀ index, 0 < data.mass index → LocalRootTests grid (data.datum index)) :
    ∃ event : Finset (Fin count × Fin (localOuterLength N)),
      localEventMass data N event ≤ fixed.badBound / (localRadix fixed epsilon N : ℝ) ∧
      ∀ index : Fin count, 0 < data.mass index → ∀ x : Fin (localOuterLength N), (index, x) ∉ event →
      ∀ (κ : Type*) [Fintype κ] (copies : κ → UpperCopy)
        (hbound : ∀ copy, |((copies copy).offset : ℝ)| ≤ localOuterLength N),
        ∃ (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
          (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ),
          let actual := originalAffinePopulationDatumAtEpsilon grid (data.datum index) x (slopes index x) copies hbound rg dg
          actual.Valid (localRadix fixed epsilon N)
            (localInnerLength fixed epsilon N) shape.degree ∧
          ∀ weights : LocalWeights shape,
            ‖intervalMean 0 (localInnerLength fixed epsilon N) (fun t =>
              upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
                originalWindowFunction fixed epsilon N weights (data.datum index) j z)
                ((x.val : ℤ) + ((data.datum index).step : ℤ) * t))‖ =
              lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed epsilon N)
                (localInnerLength fixed epsilon N) (retainedPopulationWeightsAtEpsilon grid copies weights)
                (fun j => shape.base (discardedAffinePopulationWindowsAtEpsilon grid copies hbound j).label.2.1)
                (fun j => localBaseRadix fixed epsilon N
                  (discardedAffinePopulationWindowsAtEpsilon grid copies hbound j).label.2.1)
                (discardedPopulationWeightsAtEpsilon grid copies weights) actual := by
  obtain ⟨event, hmass, hvalid⟩ := originalAffine_lowerData_atEpsilon fixed hs grid data slopes hform htests hroot
  refine ⟨event, hmass, ?_⟩
  intro index hindex x hx κ _ copies hbound
  obtain ⟨rg, dg, hdata, heq⟩ := hvalid index hindex x hx _ _
    (retainedAffinePopulationWindowsAtEpsilon grid copies hbound) (discardedAffinePopulationWindowsAtEpsilon grid copies hbound)
    (retainedAffinePopulationWindowsAtEpsilon_isRetained grid copies hbound)
    (discardedAffinePopulationWindowsAtEpsilon_isDiscarded grid copies hbound)
  refine ⟨rg, dg, hdata, ?_⟩
  intro weights
  have hproduct : (fun t => upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalWindowFunction fixed epsilon N weights (data.datum index) j z)
      ((x.val : ℤ) + ((data.datum index).step : ℤ) * t)) =
      affineLowerProductAtEpsilon (data.datum index) x (retainedAffinePopulationWindowsAtEpsilon grid copies hbound)
        (discardedAffinePopulationWindowsAtEpsilon grid copies hbound)
        (retainedPopulationWeightsAtEpsilon grid copies weights) (discardedPopulationWeightsAtEpsilon grid copies weights) := by
    funext t
    exact original_affine_population_product_atEpsilon grid (data.datum index) x weights copies hbound t
  rw [hproduct]
  exact heq (retainedPopulationWeightsAtEpsilon grid copies weights) (discardedPopulationWeightsAtEpsilon grid copies weights)

end GelfondSarnak.Local
