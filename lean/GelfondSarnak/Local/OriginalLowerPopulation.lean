module

public import GelfondSarnak.Local.OriginalWindowOwners

@[expose] public section

/-! # Exact retained and discarded populations of the original lower copies -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- Precisely the original retained labels at the single retained height. -/
def originalRetainedWindows {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : Finset (OriginalWindowIndex shape) :=
  (originalLowerWindows grid).filter (fun j => j.1 ∈ fixed.retained ∧ j.2 = grid.retainedHeight)

/-- Every other original lower factor must be eliminated. -/
def originalDiscardedWindows {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) : Finset (OriginalWindowIndex shape) :=
  (originalLowerWindows grid).filter (fun j => ¬ (j.1 ∈ fixed.retained ∧ j.2 = grid.retainedHeight))

/-- Paper: lower elimination in b:local-window. The original lower
population splits exactly at the retained labels and retained height. -/
theorem original_lower_partition {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) :
    originalLowerWindows grid = originalRetainedWindows grid ∪ originalDiscardedWindows grid := by
  ext j
  simp only [originalRetainedWindows, originalDiscardedWindows, Finset.mem_union, Finset.mem_filter]
  tauto

/-- Paper: lower elimination in b:local-window. No lower copy is duplicated by the partition. -/
theorem original_lower_partition_disjoint {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) :
    Disjoint (originalRetainedWindows grid) (originalDiscardedWindows grid) := by
  apply Finset.disjoint_left.2
  intro j hj hk
  exact (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hj).2

/-- Paper: lower elimination in b:local-window. The selected reference is always present in the
actual retained population. -/
theorem original_reference_mem {shape : LocalShape} {fixed : LocalFixed shape} {epsilon N : ℝ}
    (grid : LocalGrid fixed epsilon N) :
    (⟨fixed.reference, grid.retainedHeight⟩ : OriginalWindowIndex shape) ∈ originalRetainedWindows grid := by
  simp only [originalRetainedWindows, originalLowerWindows, Finset.mem_filter,
    Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Icc]
  exact ⟨⟨grid.retainedHeight_pos, grid.retainedHeight_le⟩, fixed.reference_mem, trivial⟩

abbrev OriginalRetainedPopulation (κ : Type*) {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) := κ × {j // j ∈ originalRetainedWindows grid}

abbrev OriginalDiscardedPopulation (κ : Type*) {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) := κ × {j // j ∈ originalDiscardedWindows grid}

/-- An exact finite enumeration, preserving every original retained copy. -/
def retainedPopulationEnum (κ : Type*) [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) ≃ OriginalRetainedPopulation κ grid :=
  (Fintype.equivFin (OriginalRetainedPopulation κ grid)).symm

/-- An exact finite enumeration, preserving every original discarded copy. -/
def discardedPopulationEnum (κ : Type*) [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) :
    Fin (Fintype.card (OriginalDiscardedPopulation κ grid)) ≃ OriginalDiscardedPopulation κ grid :=
  (Fintype.equivFin (OriginalDiscardedPopulation κ grid)).symm

/-- The retained reference is the original reference window at the chosen zero copy. -/
def referencePopulationIndex {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (zeroCopy : κ) :
    Fin (Fintype.card (OriginalRetainedPopulation κ grid)) :=
  (retainedPopulationEnum κ grid).symm (zeroCopy, ⟨⟨fixed.reference, grid.retainedHeight⟩, original_reference_mem grid⟩)

/-- Paper: lower elimination in b:local-window. Enumeration keeps the exact reference label, height
and zero copy. -/
theorem retainedPopulationEnum_reference {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (zeroCopy : κ) :
    retainedPopulationEnum κ grid (referencePopulationIndex grid zeroCopy) =
      (zeroCopy, ⟨⟨fixed.reference, grid.retainedHeight⟩, original_reference_mem grid⟩) :=
  Equiv.apply_symm_apply _ _

/-- Paper: lower elimination in b:local-window. The retained population is nonempty even when every
discarded family is empty. -/
theorem originalRetainedPopulation_card_pos {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (zeroCopy : κ) :
    0 < Fintype.card (OriginalRetainedPopulation κ grid) :=
  Fintype.card_pos_iff.mpr ⟨(zeroCopy, ⟨⟨fixed.reference, grid.retainedHeight⟩, original_reference_mem grid⟩)⟩

/-- Paper: lower elimination in b:local-window. Both exact populations
obey the same structural copy bound, before all data and frequencies. -/
theorem original_lower_population_cards_le {κ : Type*} [Fintype κ] {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localHeightCap fixed) :
    Fintype.card (OriginalRetainedPopulation κ grid) ≤ Fintype.card κ * localWindowCap fixed ∧
      Fintype.card (OriginalDiscardedPopulation κ grid) ≤ Fintype.card κ * localWindowCap fixed := by
  have hlower : (originalLowerWindows grid).card ≤ localWindowCap fixed :=
    window_family_card_le fixed _ (fun label => hheight label.2.1)
  constructor
  · change Fintype.card (κ × {j // j ∈ originalRetainedWindows grid}) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans hlower)
  · change Fintype.card (κ × {j // j ∈ originalDiscardedWindows grid}) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans hlower)

/-- Paper: b:sp-iteration. A signed-copy product can be enumerated
as a single exact finite family of original copy-window pairs. -/
theorem upperCopyProduct_fin_population {κ ι : Type*} [Fintype κ]
    (copies : κ → UpperCopy) (windows : Finset ι) (V : ι → ℤ → ℂ) (X : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ windows, V j z) X =
      ∏ p : Fin (Fintype.card (κ × {j // j ∈ windows})),
        let pair := (Fintype.equivFin (κ × {j // j ∈ windows})).symm p
        conjugatePow (copies pair.1).parity (V pair.2.val (X + (copies pair.1).offset)) := by
  let F (pair : κ × {j // j ∈ windows}) :=
    conjugatePow (copies pair.1).parity (V pair.2.val (X + (copies pair.1).offset))
  have hprod : upperCopyProduct copies (fun z => ∏ j ∈ windows, V j z) X = ∏ pair, F pair := by
    simp only [upperCopyProduct, conjugatePow_prod, Fintype.prod_prod_type, F]
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.prod_coe_sort windows _).symm
  rw [hprod]
  exact Fintype.prod_equiv (Fintype.equivFin (κ × {j // j ∈ windows})) _ _ (by intro i; simp [F])

/-- Paper: b:sp-iteration, lower elimination in b:local-window.
The final signed original lower product is exactly the product of the
retained and discarded finite enumerations consumed by lower elimination. -/
theorem original_lower_population_factorization {κ : Type*} [Fintype κ] {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (copies : κ → UpperCopy) (V : OriginalWindowIndex shape → ℤ → ℂ) (X : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid, V j z) X =
      (∏ p : Fin (Fintype.card (OriginalRetainedPopulation κ grid)),
        let pair := retainedPopulationEnum κ grid p
        conjugatePow (copies pair.1).parity (V pair.2.val (X + (copies pair.1).offset))) *
      (∏ p : Fin (Fintype.card (OriginalDiscardedPopulation κ grid)),
        let pair := discardedPopulationEnum κ grid p
        conjugatePow (copies pair.1).parity (V pair.2.val (X + (copies pair.1).offset))) := by
  rw [original_lower_partition grid]
  simp only [Finset.prod_union (original_lower_partition_disjoint grid)]
  rw [upperCopyProduct_mul, upperCopyProduct_fin_population, upperCopyProduct_fin_population]
  rfl

/-- The vertex choosing the zero face at every original upper stage. -/
def zeroUpperCopyIndex (directions : ℕ → ℕ) : (stage : ℕ) → UpperCopyIndex directions stage
  | 0 => PUnit.unit
  | stage + 1 => (zeroUpperCopyIndex directions stage, ∅)

/-- Paper: b:sp-iteration. The distinguished original copy always
has displacement zero and unchanged sign. -/
theorem upperCopyFamily_zero {directions : ℕ → ℕ} (D : ℕ → ℤ)
    (b : (stage : ℕ) → Fin (directions stage) → ℤ) (stage : ℕ) :
    upperCopyFamily directions D b stage (zeroUpperCopyIndex directions stage) = ⟨0, 0⟩ := by
  induction stage with
  | zero => rfl
  | succ stage ih => simp only [upperCopyFamily, zeroUpperCopyIndex, expandedUpperCopies, ih,
      Finset.sum_empty, mul_zero, add_zero, Finset.card_empty]

end GelfondSarnak.Local
