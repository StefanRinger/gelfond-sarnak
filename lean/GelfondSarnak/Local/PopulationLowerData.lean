module

public import GelfondSarnak.Local.PopulationLowerProduct

@[expose] public section

/-! # The complete valid lower datum of the exact original finite copied population -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Filter
open scoped BigOperators

/-- The actual final datum formed by the original retained/discarded Fin-enumerations. -/
def originalPopulationLowerDatum {κ : Type*} [Fintype κ] {shape : LocalShape}
    (hs : 2 ≤ shape.degree) {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (slopes : LocalLabel shape → ℝ)
    (shifts : κ → ℕ → ℤ) (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ) :
    LowerAffineDatum (Fintype.card (OriginalDiscardedPopulation κ grid)) (Fintype.card (OriginalRetainedPopulation κ grid)) :=
  cubeLowerDatum hs datum v slopes (retainedPopulationWindows grid shifts hadmissible)
    (discardedPopulationWindows grid shifts hadmissible) rg dg

/-- Paper: b:sp-lowform. The distinguished zero-pattern original reference has offset zero in the
actual final Fin-enumerated lower datum. -/
theorem originalPopulationLowerDatum_reference_offset {κ : Type*} [Fintype κ] {shape : LocalShape}
    (hs : 2 ≤ shape.degree) {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (slopes : LocalLabel shape → ℝ)
    (shifts : κ → ℕ → ℤ) (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ)
    (zeroCopy : κ) (hzero : shifts zeroCopy = fun _ => 0) :
    (originalPopulationLowerDatum hs grid datum v slopes shifts hadmissible rg dg).retainedOffsets
      (referencePopulationIndex grid zeroCopy) = 0 :=
  cubeLowerDatum_reference_offset hs datum v slopes _ _ rg dg _
    (retainedPopulationWindows_reference grid shifts hadmissible zeroCopy hzero)

/-- Paper: b:sp-lowform, b:sp-marg, b:sp-mix. The original hypotheses construct a complete valid
lower datum for the exact final original copy-window population. The event, actual starts, all
labels and signs are preserved; the later arbitrary original weights yield exactly the original
signed product norm. -/
theorem eventually_originalPopulation_lowerData {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (count : ℕ) (data : LocalData shape count) (slopes : LocalSlopes shape count N),
      LocalAffineForm grid data slopes → LocalSlopeTests grid data slopes →
      (∀ index, 0 < data.mass index →
        (data.datum index).returnModulus ≤ N ^ (19 / 25 : ℝ) ∧ LocalRootTests grid (data.datum index)) →
      ∃ event : Finset (Fin count × Fin (localOuterLength N)),
        localEventMass data N event ≤ fixed.badBound / (localRadix fixed (localEpsilon fixed) N : ℝ) ∧
        ∀ index : Fin count, 0 < data.mass index → ∀ v : OriginalTreeSample fixed N, (index, v 0) ∉ event →
        ∀ (κ : Type*) [Fintype κ] (copies : κ → UpperCopy) (shifts : κ → ℕ → ℤ)
          (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy)),
          OriginalCopyLeafOffsets fixed hs grid (data.datum index) v copies shifts →
          ∃ (rg : Fin (Fintype.card (OriginalRetainedPopulation κ grid)) → Polynomial ℝ)
            (dg : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) → Polynomial ℝ),
            let actual := originalPopulationLowerDatum hs grid (data.datum index) v (slopes index (v 0))
              shifts hadmissible rg dg
            actual.Valid (localRadix fixed (localEpsilon fixed) N)
              (localInnerLength fixed (localEpsilon fixed) N) shape.degree ∧
            ∀ weights : LocalWeights shape,
              ‖intervalMean 0 (localInnerLength fixed (localEpsilon fixed) N) (fun t =>
                upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
                  originalWindowFunction fixed (localEpsilon fixed) N weights (data.datum index) j z)
                  (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v) +
                    ((data.datum index).step : ℤ) * t))‖ =
                lowerAffineQuantity (shape.base fixed.reference.2.1) (localRadix fixed (localEpsilon fixed) N)
                  (localInnerLength fixed (localEpsilon fixed) N) (retainedPopulationWeights grid copies weights)
                  (fun j => shape.base (discardedPopulationWindows grid shifts hadmissible j).label.2.1)
                  (fun j => localBaseRadix fixed (localEpsilon fixed) N
                    (discardedPopulationWindows grid shifts hadmissible j).label.2.1)
                  (discardedPopulationWeights grid copies weights) actual := by
  filter_upwards [eventually_originalCube_lowerData fixed hs] with N hgood
  intro grid count data slopes hform htests hroot
  obtain ⟨event, hmass, hvalid⟩ := hgood grid count data slopes hform htests hroot
  refine ⟨event, hmass, ?_⟩
  intro index hindex v hv κ _ copies shifts hadmissible hcopies
  obtain ⟨rg, dg, hdata, heq⟩ := hvalid index hindex v hv _ _
    (retainedPopulationWindows grid shifts hadmissible) (discardedPopulationWindows grid shifts hadmissible)
    (retainedPopulationWindows_isRetained grid shifts hadmissible)
    (discardedPopulationWindows_isDiscarded grid shifts hadmissible)
  refine ⟨rg, dg, hdata, ?_⟩
  intro weights
  have hproduct : (fun t => upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalWindowFunction fixed (localEpsilon fixed) N weights (data.datum index) j z)
      (actualTreeTranslation fixed hs grid (data.datum index) (originalSampleInput fixed N v) +
        ((data.datum index).step : ℤ) * t)) =
      cubeLowerProduct hs (data.datum index) v (retainedPopulationWindows grid shifts hadmissible)
        (discardedPopulationWindows grid shifts hadmissible)
        (retainedPopulationWeights grid copies weights) (discardedPopulationWeights grid copies weights) := by
    funext t
    exact original_population_lower_product fixed hs grid (data.datum index) v copies shifts hadmissible hcopies weights t
  rw [hproduct]
  exact heq (retainedPopulationWeights grid copies weights) (discardedPopulationWeights grid copies weights)

end GelfondSarnak.Local
