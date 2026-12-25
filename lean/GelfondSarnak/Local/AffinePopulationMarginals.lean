module

public import GelfondSarnak.Local.AffineExtendedMarginals
public import GelfondSarnak.Local.AffinePopulationLowerData
public import GelfondSarnak.Local.AffineOriginalTerminal

@[expose] public section

/-! # Original marginals for the complete signed affine retained population -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Probability MeasureTheory Set
open scoped BigOperators

/-- The actual affine upper cube has one initial copy and one finite mask. -/
abbrev AffinePairCopy (a : ℕ) := PUnit × Finset (Fin a)

/-- The original all-zero affine cube vertex. -/
def affinePairZeroCopy (a : ℕ) : AffinePairCopy a := (PUnit.unit, ∅)

/-- The exact signed copies created by the original affine pair cube. -/
def affinePairCopies {a B : ℕ} (pairs : Fin a → Fin B × Fin B) : AffinePairCopy a → UpperCopy :=
  expandedUpperCopies affineInitialCopy 1 (fun i => drawDifference (pairs i))

/-- Paper: b:sp-iteration. The affine copied displacement is the original integer pair sum,
including the empty mask. -/
theorem affinePairCopies_offset {a B : ℕ} (pairs : Fin a → Fin B × Fin B) (copy : AffinePairCopy a) :
    (affinePairCopies pairs copy).offset = cubePairShiftInt copy.2 pairs := by
  simp only [affinePairCopies, expandedUpperCopies, affineInitialCopy, zero_add, one_mul,
    cubePairShiftInt, drawDifference, drawStep, add_sub_add_right_eq_sub]

/-- Paper: b:sp-iteration. Every affine conjugation count is the original mask cardinality and is
independent of every draw. -/
theorem affinePairCopies_parity {a B : ℕ} (pairs : Fin a → Fin B × Fin B) (copy : AffinePairCopy a) :
    (affinePairCopies pairs copy).parity = copy.2.card := by
  simp only [affinePairCopies, expandedUpperCopies, affineInitialCopy, Nat.zero_add]

/-- Paper: b:sp-iteration. The original affine reference has exactly zero displacement and zero
conjugation count. -/
theorem affinePairCopies_zero {a B : ℕ} (pairs : Fin a → Fin B × Fin B) :
    affinePairCopies pairs (affinePairZeroCopy a) = ⟨0, 0⟩ := by
  simp [affinePairCopies, affinePairZeroCopy, expandedUpperCopies, affineInitialCopy]

/-- Paper: b:sp-lowform. The actual affine direction budget controls every original cube
displacement before any event restriction. -/
theorem affinePairCopies_bound {a B Z : ℕ} (pairs : Fin a → Fin B × Fin B)
    (hbudget : a * B ≤ Z) (copy : AffinePairCopy a) :
    |((affinePairCopies pairs copy).offset : ℝ)| ≤ Z := by
  rw [affinePairCopies_offset]
  exact cubePairShiftInt_abs_le_length copy.2 pairs hbudget

/-- Paper: b:sp-lowform. Every actual affine retained coordinate is its unchanged original copied
offset, independently of slopes and all chosen remainder polynomials. -/
theorem originalAffinePopulationDatum_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) {count a : ℕ}
    (data : LocalData shape count)
    (p : AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N × AffineOriginalDrawSample fixed (localEpsilon fixed) N))
    (slopes : LocalLabel shape → ℝ)
    (hbound : ∀ copy, |((affinePairCopies p.2.2 copy).offset : ℝ)| ≤ localOuterLength N)
    (rg : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)) → Polynomial ℝ)
    (dg : Fin (Fintype.card (OriginalDiscardedPopulation (AffinePairCopy a) grid)) → Polynomial ℝ)
    (j : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid))) :
    (originalAffinePopulationDatum grid (data.datum p.1) p.2.1 slopes (affinePairCopies p.2.2) hbound rg dg).retainedOffsets j =
      affineOriginalOffset grid data (retainedPopulationEnum (AffinePairCopy a) grid j).1.2
        (retainedPopulationEnum (AffinePairCopy a) grid j).2.val.1 p := by
  dsimp only [originalAffinePopulationDatum, affineLowerDatum, retainedAffinePopulationWindows,
    originalAffinePopulationWindow, AffineLowerWindow.start]
  rw [affinePairCopies_offset, Int.cast_add, cubePairShiftInt_cast]
  rfl

/-- Paper: b:sp-base. A nonreference affine retained coordinate with empty mask has an original
label different from the reference label. -/
theorem affinePopulation_empty_ne_reference {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {a : ℕ}
    (j : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)))
    (hne : j ≠ referencePopulationIndex grid (affinePairZeroCopy a))
    (hempty : (retainedPopulationEnum (AffinePairCopy a) grid j).1.2 = ∅) :
    (retainedPopulationEnum (AffinePairCopy a) grid j).2.val.1 ≠ fixed.reference := by
  intro hl
  apply hne
  apply (retainedPopulationEnum (AffinePairCopy a) grid).injective
  rw [retainedPopulationEnum_reference]
  apply Prod.ext
  · apply Prod.ext (Subsingleton.elim _ _) hempty
  · apply Subtype.ext
    have hh := (Finset.mem_filter.1 (retainedPopulationEnum (AffinePairCopy a) grid j).2.property).2.2
    exact Sigma.ext hl (by simpa only [heq_eq_eq] using hh)

/-- Paper: b:lem-randomoffsets and b:sp-base. Every nonreference original affine retained coordinate
has the required residue marginal under the same complete original measure. The coordinate may be
represented by any exactly equal lower datum; all slopes and remainder polynomials remain
unrestricted. -/
theorem affineOriginalPopulation_marginal {shape : LocalShape} {fixed : LocalFixed shape}
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (hZ : 0 < localOuterLength N)
    (hmass : ∑ i, data.mass i ≤ fixed.massBound) (htests : LocalOffsetTests grid data) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (good : Set (AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N × AffineOriginalDrawSample fixed (localEpsilon fixed) N)))
    (c : AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N × AffineOriginalDrawSample fixed (localEpsilon fixed) N) →
        Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)) → ℝ)
    (hcoord : ∀ p j, c p j = affineOriginalOffset grid data
      (retainedPopulationEnum (AffinePairCopy a) grid j).1.2
      (retainedPopulationEnum (AffinePairCopy a) grid j).2.val.1 p)
    (j : Fin (Fintype.card (OriginalRetainedPopulation (AffinePairCopy a) grid)))
    (hne : j ≠ referencePopulationIndex grid (affinePairZeroCopy a)) :
    OriginalMarginalBound
      (affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ a fallback hfallback)) good
      (fun p => windowResiduesModulo (by omega : 0 < localRadix fixed (localEpsilon fixed) N)
        (localRadix fixed (localEpsilon fixed) N) (c p) j)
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
