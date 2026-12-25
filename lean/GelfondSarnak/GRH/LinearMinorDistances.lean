import GelfondSarnak.GRH.LinearMinorPacking

/-! # Exact multiplicities of differences in a Type-II row interval -/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- The nonnegative integer distance of two natural row indices. -/
def rowDistance (first second : ℕ) : ℕ := (first - second) + (second - first)

/-- Paper: a:linear-minor. Row distance is symmetric. -/
theorem rowDistance_comm (first second : ℕ) : rowDistance first second = rowDistance second first := by
  simp only [rowDistance, Nat.add_comm]

/-- Paper: a:linear-minor. The increasing-order distance is the exact natural difference. -/
theorem rowDistance_of_le {first second : ℕ} (h : first ≤ second) :
    rowDistance first second = second - first := by
  simp only [rowDistance, Nat.sub_eq_zero_of_le h, zero_add]

/-- Paper: a:linear-minor. The decreasing-order distance is the exact natural difference. -/
theorem rowDistance_of_le_right {first second : ℕ} (h : second ≤ first) :
    rowDistance first second = first - second := by
  simp only [rowDistance, Nat.sub_eq_zero_of_le h, add_zero]

/-- Paper: a:classical-rational-sum. The actual circle kernel is nonnegative. -/
theorem linearMinorKernel_nonneg {height : ℝ} (hheight : 0 ≤ height) (phase : ℝ) :
    0 ≤ linearMinorKernel height phase :=
  truncatedReciprocal_nonneg hheight (circleNorm_nonneg _)

/-- Paper: a:classical-rational-sum. Negating the phase preserves the kernel. -/
theorem linearMinorKernel_neg (height phase : ℝ) :
    linearMinorKernel height (-phase) = linearMinorKernel height phase := by
  simp only [linearMinorKernel, circleNorm_neg]

/-- Paper: a:linear-minor. Row differences can be indexed by their
actual natural distance, with no change in the circle kernel. -/
theorem linearMinorKernel_sub_rowDistance (height alpha : ℝ) (first second : ℕ) :
    linearMinorKernel height (alpha * ((first : ℝ) - second)) =
      linearMinorKernel height (alpha * (rowDistance first second : ℝ)) := by
  by_cases h : first ≤ second
  · rw [rowDistance_of_le h]
    have heq : alpha * ((first : ℝ) - second) =
        -(alpha * ((second - first : ℕ) : ℝ)) := by
      rw [Nat.cast_sub h]
      ring
    rw [heq, linearMinorKernel_neg]
  · have h' : second ≤ first := by omega
    rw [rowDistance_of_le_right h', Nat.cast_sub h']

/-- Paper: a:linear-minor. Each distance from a fixed row index has
at most two preimages, including distance zero. -/
theorem rowDistance_fiber_card_le_two (indices : Finset ℕ) (center distance : ℕ) :
    ((indices.filter (fun n => rowDistance n center = distance)).card : ℝ) ≤ 2 := by
  classical
  have hsubset : indices.filter (fun n => rowDistance n center = distance) ⊆
      {center + distance, center - distance} := by
    intro n hn
    have hd := (Finset.mem_filter.mp hn).2
    by_cases h : n ≤ center
    · rw [rowDistance_of_le h] at hd
      have heq : n = center - distance := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr heq
    · have h' : center ≤ n := by omega
      rw [rowDistance_of_le_right h'] at hd
      have heq : n = center + distance := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl heq
  exact_mod_cast (Finset.card_le_card hsubset).trans Finset.card_le_two

/-- Paper: a:linear-minor. The complete row difference sum has at most
twice the actual one-dimensional kernel mass; the diagonal is retained. -/
theorem linearMinorKernel_row_sum_le (height alpha : ℝ) (hheight : 0 ≤ height)
    (M center : ℕ) (hcenter : center ∈ Finset.Ico M (2 * M)) :
    (∑ other ∈ Finset.Ico M (2 * M),
      linearMinorKernel height (alpha * ((center : ℝ) - other))) ≤
      2 * ∑ distance ∈ Finset.range (M + 1),
        linearMinorKernel height (alpha * (distance : ℝ)) := by
  classical
  let rows := Finset.Ico M (2 * M)
  let fibers : ℕ → Finset ℕ := fun distance =>
    rows.filter (fun other => rowDistance other center = distance)
  have hmap (other : ℕ) (hother : other ∈ rows) : rowDistance other center ≤ M := by
    have hb := Finset.mem_Ico.mp hother
    have hc := Finset.mem_Ico.mp hcenter
    by_cases h : other ≤ center
    · rw [rowDistance_of_le h]
      omega
    · rw [rowDistance_of_le_right (show center ≤ other by omega)]
      omega
  have hpartition :
      (∑ other ∈ rows, linearMinorKernel height (alpha * (rowDistance other center : ℝ))) =
      ∑ distance ∈ Finset.range (M + 1),
        ∑ other ∈ fibers distance, linearMinorKernel height (alpha * (rowDistance other center : ℝ)) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro other hother
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmap other hother))
  simp_rw [linearMinorKernel_sub_rowDistance height alpha center, rowDistance_comm center]
  change (∑ other ∈ rows, linearMinorKernel height (alpha * (rowDistance other center : ℝ))) ≤ _
  rw [hpartition, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro distance _
  have hconstant : (∑ other ∈ fibers distance,
      linearMinorKernel height (alpha * (rowDistance other center : ℝ))) =
      ((fibers distance).card : ℝ) * linearMinorKernel height (alpha * (distance : ℝ)) := by
    calc
      _ = ∑ _other ∈ fibers distance, linearMinorKernel height (alpha * (distance : ℝ)) := by
        apply Finset.sum_congr rfl
        intro other hother
        rw [(Finset.mem_filter.mp hother).2]
      _ = _ := by simp
  rw [hconstant]
  exact mul_le_mul_of_nonneg_right (rowDistance_fiber_card_le_two rows center distance)
    (linearMinorKernel_nonneg hheight _)

end
end GelfondSarnak.GRH
