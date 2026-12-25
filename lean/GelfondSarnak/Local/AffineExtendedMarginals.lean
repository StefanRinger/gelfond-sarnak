module

public import GelfondSarnak.Local.AffineExtendedMeasure
public import GelfondSarnak.Local.SelectedAffineOriginalLaw
public import GelfondSarnak.Local.OffsetArcBudgets
public import GelfondSarnak.Local.CubeInputShifts

@[expose] public section

/-! # Original affine offsets under the genuine independent pair laws -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Probability MeasureTheory Set
open scoped BigOperators

/-- The good affine event keeps positive original mass and avoids the unchanged original bad event.
-/
def affineExtendedGood {shape : LocalShape} {N : ℝ} {count : ℕ} {δ : Type*}
    (data : LocalData shape count) (event : Finset (Fin count × Fin (localOuterLength N))) :
    Set (AffineExtendedState N count δ) :=
  {p | 0 < data.mass p.1 ∧ (p.1, p.2.1) ∉ event}

/-- Paper: b:sp-base. Zero-mass data may be removed from the original affine good event at no
additional exceptional cost. -/
theorem affineExtendedGood_complement_mass {shape : LocalShape} {N : ℝ} {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (event : Finset (Fin count × Fin (localOuterLength N))) :
    (affineExtendedMeasure data kernel).real (affineExtendedGood data event)ᶜ =
      localEventMass data N event := by
  rw [← affineExtendedMeasure_event data kernel event]
  rw [affineExtendedMeasure_apply, affineExtendedMeasure_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < data.mass i
  · apply congrArg (data.mass i * ·)
    apply congrArg (· / (localOuterLength N : ℝ))
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg (kernel i x).real
    funext draw
    simp only [affineExtendedGood, Set.mem_compl_iff, Set.mem_setOf_eq, hi,
      true_and, not_not]
  · have hz : data.mass i = 0 := le_antisymm (le_of_not_gt hi) (data.mass_nonneg i)
    simp only [hz, zero_mul]

/-- Paper: b:sp-base. The unshifted affine offset has exactly its original marginal under every
normalized drawing extension. -/
theorem affineExtendedMeasure_offset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (label : LocalLabel shape) (I : CircleArc) :
    (affineExtendedMeasure data kernel).real {p | I.contains (originalOffset grid data label (p.1, p.2.1))} =
      localOffsetMass grid data label I := by
  rw [affineExtendedMeasure_apply]
  simp only [Set.mem_setOf_eq, FiniteLaw.real_const]
  rfl

/-- Paper: b:sp-base. The zero affine pattern keeps the exact original offset bound after every
good-event restriction. -/
theorem affineExtendedMeasure_zeroPattern_bound {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (data : LocalData shape count) (htests : LocalOffsetTests grid data)
    (kernel : Fin count → Fin (localOuterLength N) → FiniteLaw δ)
    (good : Set (AffineExtendedState N count δ)) (label : LocalLabel shape)
    (hlabel : label ∈ fixed.retained) (hne : label ≠ fixed.reference) (I : CircleArc) :
    (affineExtendedMeasure data kernel).real
      (good ∩ {p | I.contains (originalOffset grid data label (p.1, p.2.1))}) ≤
      fixed.offsetBound * (I.length + ((localRadix fixed epsilon N : ℝ) ^ 3)⁻¹) := by
  apply (measureReal_mono inter_subset_right).trans
  rw [affineExtendedMeasure_offset]
  exact htests label hlabel hne I

/-- Every positive-mass datum gets its actual selected affine family. The immaterial zero-mass atoms
receive a normalized law. -/
def affineOriginalDataFamily {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed epsilon N) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (i : Fin count) : Fin a → FiniteLaw (AffineOriginalDrawSample fixed epsilon N) :=
  letI : Nonempty (AffineOriginalDrawSample fixed epsilon N) :=
    ⟨⟨0, pow_pos (by omega : 0 < localRadix fixed epsilon N) 200⟩⟩
  if hi : 0 < data.mass i then
    affineOriginalFamily grid (data.datum i) hs (hroot i hi) hQ a fallback hfallback
  else fun _ => FiniteLaw.uniform (AffineOriginalDrawSample fixed epsilon N)

/-- The actual independent pairs selected for the complete original affine datum. -/
def affineOriginalPairKernel {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed epsilon N) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (i : Fin count) (_x : Fin (localOuterLength N)) :
    FiniteLaw (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N) :=
  FiniteLaw.independent (fun j =>
    (affineOriginalDataFamily grid data hs hroot hQ a fallback hfallback i j).prod
      (affineOriginalDataFamily grid data hs hroot hQ a fallback hfallback i j))

/-- Paper: b:sp-iteration, b:sp-base. Every positive-mass original datum uses precisely its genuine
selected affine family, including padding directions. -/
theorem affineOriginalDataFamily_positive {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed epsilon N) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (i : Fin count) (hi : 0 < data.mass i) :
    affineOriginalDataFamily grid data hs hroot hQ a fallback hfallback i =
      affineOriginalFamily grid (data.datum i) hs (hroot i hi) hQ a fallback hfallback := by
  simp only [affineOriginalDataFamily, dif_pos hi]

/-- The literal original affine copied offset, before any restriction to good data. -/
def affineOriginalOffset {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count a : ℕ}
    (data : LocalData shape count) (mask : Finset (Fin a)) (label : LocalLabel shape)
    (p : AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N)) : ℝ :=
  (((data.datum p.1).polynomial label).eval ((p.2.1.val : ℝ) + cubePairShift mask p.2.2) -
    ((data.datum p.1).polynomial fixed.reference).eval (p.2.1.val : ℝ)) / grid.targetModulus

/-- Paper: b:sp-base. The empty original cube pattern is exactly the original unshifted offset. -/
theorem affineOriginalOffset_empty {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count a : ℕ}
    (data : LocalData shape count) (label : LocalLabel shape)
    (p : AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N)) :
    affineOriginalOffset grid data (∅ : Finset (Fin a)) label p =
      originalOffset grid data label (p.1, p.2.1) := by
  simp only [affineOriginalOffset, cubePairShift, Finset.sum_empty, add_zero, originalOffset]

/-- Paper: b:sp-base. Every nonempty actual affine cube pattern has its original offset estimate
under the exact selected independent pair kernel. -/
theorem affineOriginalPairKernel_nonzero_bound {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed epsilon N) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (mask : Finset (Fin a)) (hmask : mask.Nonempty)
    (label : LocalLabel shape) (hlabel : label ∈ fixed.retained) (I : CircleArc)
    (i : Fin count) (hi : 0 < data.mass i) (x : Fin (localOuterLength N)) :
    (affineOriginalPairKernel grid data hs hroot hQ a fallback hfallback i x).real
      (fun pairs => if I.contains (affineOriginalOffset grid data mask label (i, x, pairs)) then 1 else 0) ≤
      I.length + 5 * ((localRadix fixed epsilon N : ℝ) ^ 4)⁻¹ := by
  unfold affineOriginalPairKernel
  rw [affineOriginalDataFamily_positive grid data hs hroot hQ a fallback hfallback i hi]
  have h := affineOriginalFamily_pair_offset grid (data.datum i) hs (hroot i hi) hQ
    fallback hfallback mask hmask label hlabel (x.val : ℝ)
    (((data.datum i).polynomial fixed.reference).eval (x.val : ℝ)) I.asArcSet
  simp only [affineOriginalOffset, CircleArc.asArcSet, CircleArc.coe_mem_toSet_iff,
    Real.rpow_neg (Nat.cast_nonneg (localRadix fixed epsilon N)), Real.rpow_ofNat] at h ⊢
  convert h using 1
  apply congrArg (FiniteLaw.real _)
  funext pairs
  exact ite_cond_congr rfl

/-- Paper: b:sp-base. Every nonempty affine pattern keeps its unnormalized original marginal after
an arbitrary good-event restriction. -/
theorem affineOriginalOffset_nonzero_mass_bound {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (hs : shape.degree = 1)
    (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (hQ : 4 ≤ localRadix fixed epsilon N) (hZ : 0 < localOuterLength N)
    (hmass : ∑ i, data.mass i ≤ fixed.massBound) (a : ℕ)
    (fallback : OriginalWindowIndex shape) (hfallback : fallback ∈ originalUpperWindows grid)
    (good : Set (AffineExtendedState N count
      (Fin a → AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N)))
    (mask : Finset (Fin a)) (hmask : mask.Nonempty)
    (label : LocalLabel shape) (hlabel : label ∈ fixed.retained) (I : CircleArc) :
    (affineExtendedMeasure data (affineOriginalPairKernel grid data hs hroot hQ a fallback hfallback)).real
      (good ∩ {p | I.contains (affineOriginalOffset grid data mask label p)}) ≤
      fixed.massBound * (I.length + 5 * ((localRadix fixed epsilon N : ℝ) ^ 4)⁻¹) := by
  apply (affineExtendedMeasure_conditional_restrict data
    (affineOriginalPairKernel grid data hs hroot hQ a fallback hfallback) hZ good
    {p | I.contains (affineOriginalOffset grid data mask label p)}
    (I.length + 5 * ((localRadix fixed epsilon N : ℝ) ^ 4)⁻¹) ?_).trans
  · exact mul_le_mul_of_nonneg_right hmass (add_nonneg I.length_nonneg (by positivity))
  · intro i hi x
    exact affineOriginalPairKernel_nonzero_bound grid data hs hroot hQ a fallback hfallback
      mask hmask label hlabel I i hi x

end GelfondSarnak.Local
