module

public import GelfondSarnak.Transfer.TentMeans
public import GelfondSarnak.Differencing.Weyl

@[expose] public section

/-! Independent row coordinates and the exact leading integer combination of each mode. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical Polynomial

/-- The list contains at most one coordinate of each order for each row.
The positive integer multipliers are part of the original weight data. -/
structure RowCoordinates (ι κ : Type*) where
  row : ι → κ
  order : ι → ℕ
  order_pos : ∀ i, 1 ≤ order i
  distinct : Function.Injective (fun i => (row i, order i))
  multiplier : ι → ℕ
  multiplier_pos : ∀ i, 1 ≤ multiplier i

/-- Group the occupied coordinates of one degree into the original row labels. -/
def RowCoordinates.rowCombination {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (a : κ) : ℤ :=
  ∑ i, if data.row i = a ∧ data.order i = degree then frequency i * (data.multiplier i : ℤ) else 0

/-- Uniqueness of each row/order coordinate gives its exact single contribution. -/
theorem RowCoordinates.rowCombination_at {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (i : ι) :
    data.rowCombination frequency (data.order i) (data.row i) =
      frequency i * (data.multiplier i : ℤ) := by
  unfold RowCoordinates.rowCombination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hnot : ¬(data.row j = data.row i ∧ data.order j = data.order i) := by
      intro h
      exact hji (data.distinct (Prod.ext h.1 h.2))
    simp [hnot]
  · simp

/-- Missing row/order pairs have coefficient exactly zero. -/
theorem RowCoordinates.rowCombination_eq_zero {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (a : κ)
    (habsent : ¬∃ i, data.row i = a ∧ data.order i = degree) :
    data.rowCombination frequency degree a = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp only [if_neg (fun h => habsent ⟨i, h⟩)]

/-- The grouped row coefficient has the original frequency bound times the
single multiplier bound; there is no coordinate-count loss. -/
theorem RowCoordinates.rowCombination_bound {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (degree : ℕ) (a : κ)
    {H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hfrequency : ∀ i, |(frequency i : ℝ)| ≤ H)
    (hmultiplier : ∀ i, (data.multiplier i : ℝ) ≤ C) :
    |(data.rowCombination frequency degree a : ℝ)| ≤ H * C := by
  by_cases hex : ∃ i, data.row i = a ∧ data.order i = degree
  · obtain ⟨i, rfl, rfl⟩ := hex
    rw [data.rowCombination_at, Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (data.multiplier i) : (0 : ℝ) ≤ data.multiplier i)]
    exact mul_le_mul (hfrequency i) (hmultiplier i) (Nat.cast_nonneg _) hH
  · rw [data.rowCombination_eq_zero frequency degree a hex, Int.cast_zero, abs_zero]
    exact mul_nonneg hH hC

/-- A nonzero occupied coordinate remains nonzero after grouping its row. -/
theorem RowCoordinates.rowCombination_ne_zero {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (i : ι) (hi : frequency i ≠ 0) :
    data.rowCombination frequency (data.order i) ≠ 0 := by
  intro h
  have heq := congrFun h (data.row i)
  rw [data.rowCombination_at] at heq
  exact mul_ne_zero hi (by exact_mod_cast (by have := data.multiplier_pos i; omega : data.multiplier i ≠ 0)) heq

/-- Every nonzero finite frequency vector has a highest occupied degree. -/
theorem RowCoordinates.exists_highest_order {ι κ : Type*} [Fintype ι]
    (data : RowCoordinates ι κ) (frequency : ι → ℤ) (hf : frequency ≠ 0) :
    ∃ i, frequency i ≠ 0 ∧ ∀ j, frequency j ≠ 0 → data.order j ≤ data.order i := by
  have hnonempty : ((Finset.univ : Finset ι).filter (fun i => frequency i ≠ 0)).Nonempty := by
    by_contra h
    apply hf
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ data.order hnonempty
  exact ⟨i, (Finset.mem_filter.mp hi).2,
    fun j hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

end
end GelfondSarnak.Transfer
