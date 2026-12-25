import GelfondSarnak.Local.AffinePopulationMarginals
import GelfondSarnak.Local.AffineEpsilonPopulationLowerData

/-! # Actual affine population marginals at the supplied epsilon

Both the empty-mask original offset and every nonempty original pair
pattern are controlled under the unchanged full original measure. The
existing epsilon-parametric kernels and marginal estimates are reused.
The selected good event is only restricted, never renormalized.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Local
open Classical Parameters Targets Drawing Probability MeasureTheory Set
open scoped BigOperators

/-- Paper: b:sp-lowform. Every actual affine retained coordinate is its unchanged original copied
offset, independently of slopes and all chosen remainder polynomials. -/
theorem originalAffinePopulationDatumAtEpsilon_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count a : ℕ}
    (data : LocalData shape count)
    (p : AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N))
    (slopes : LocalLabel shape → ℝ)
    (hbound : ∀ copy, |((affinePairCopies p.2.2 copy).offset : ℝ)| ≤ localOuterLength N)
    (rg : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation (AffinePairCopy a) grid)) → Polynomial ℝ)
    (j : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid))) :
    (originalAffinePopulationDatumAtEpsilon grid (data.datum p.1) p.2.1 slopes (affinePairCopies p.2.2) hbound rg dg).retainedOffsets j =
      affineOriginalOffset grid data (retainedPopulationEnum (AffinePairCopy a) grid j).1.2
        (retainedPopulationEnum (AffinePairCopy a) grid j).2.val.1 p := by
  dsimp only [originalAffinePopulationDatumAtEpsilon, affineLowerDatumAtEpsilon, retainedAffinePopulationWindowsAtEpsilon,
    originalAffinePopulationWindowAtEpsilon, AffineLowerWindowAtEpsilon.start]
  rw [affinePairCopies_offset, Int.cast_add, cubePairShiftInt_cast]
  rfl

/-- Paper: b:lem-randomoffsets and b:sp-base. Every nonreference original affine retained coordinate
has the required residue marginal under the same complete original measure. The coordinate may be
represented by any exactly equal lower datum; all slopes and remainder polynomials remain
unrestricted. -/
theorem affineOriginalPopulation_marginal_atEpsilon {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed epsilon N) (hZ : 0 < localOuterLength N)
    (hmass : ∑ i, data.mass i ≤ fixed.massBound) (htests : LocalOffsetTests grid data) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (good : Set (AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N)))
    (c : AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N) →
        Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)) → ℝ)
    (hcoord : ∀ p j, c p j = affineOriginalOffset grid data
      (retainedPopulationEnum (AffinePairCopy a) grid j).1.2
      (retainedPopulationEnum (AffinePairCopy a) grid j).2.val.1 p)
    (j : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)))
    (hne : j ≠ referencePopulationIndex grid (affinePairZeroCopy a)) :
    OriginalMarginalBound
      (affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ a fallback hfallback)) good
      (fun p => windowResiduesModulo (by omega : 0 < localRadix fixed epsilon N)
        (localRadix fixed epsilon N) (c p) j)
      (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound) := by
  apply original_marginal_of_pattern_arc_bounds _ good (by omega) c j
    fixed.offsetBound fixed.massBound fixed.offsetBound_pos.le fixed.massBound_pos.le
  intro I
  have hlabel : (retainedPopulationEnum (AffinePairCopy a) grid j).2.val.1 ∈ fixed.retained :=
    (Finset.mem_filter.1 (retainedPopulationEnum (AffinePairCopy a) grid j).2.property).2.1
  simp_rw [hcoord]
  by_cases hempty : (retainedPopulationEnum (AffinePairCopy a) grid j).1.2 = ∅
  · left
    simp only [hempty, affineOriginalOffset_empty]
    apply (affineExtendedMeasure_zeroPattern_bound grid data htests
      (affineOriginalPairKernel grid data hs hroot hQ a fallback hfallback) good _ hlabel
      (affinePopulation_empty_ne_reference grid j hne hempty) I).trans
    exact le_add_of_nonneg_right (mul_nonneg fixed.massBound_pos.le (by positivity))
  · right
    exact affineOriginalOffset_nonzero_mass_bound grid data hs hroot hQ hZ hmass a fallback hfallback
      good _ (Finset.nonempty_iff_ne_empty.mpr hempty) _ hlabel I

end GelfondSarnak.Local
