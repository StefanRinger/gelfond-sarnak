import GelfondSarnak.Arithmetic.PrimeBounds

/-! Finite partial summation with explicit variation and subinterval bounds. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- Bounds for all initial sums, including the empty sum. -/
def PrefixSumBound (f : ℕ → ℂ) (N : ℕ) (bound : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ N → ‖∑ n ∈ Finset.range k, f n‖ ≤ bound

/-- Paper: a:weight-transfer.
Finite partial summation charges the actual variation of the real weight. -/
theorem weighted_sum_le_variation (weight : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ)
    (bound : ℝ) (bound_nonneg : 0 ≤ bound) (prefix_bound : PrefixSumBound f N bound) :
    ‖∑ n ∈ Finset.range N, weight n • f n‖ ≤
      bound * (|weight (N - 1)| +
        ∑ n ∈ Finset.range (N - 1), |weight (n + 1) - weight n|) := by
  rw [finite_partial_summation]
  calc
    _ ≤ ‖weight (N - 1) • ∑ n ∈ Finset.range N, f n‖ +
        ‖∑ n ∈ Finset.range (N - 1), (weight (n + 1) - weight n) •
          ∑ j ∈ Finset.range (n + 1), f j‖ := norm_sub_le _ _
    _ ≤ |weight (N - 1)| * bound +
        ∑ n ∈ Finset.range (N - 1), |weight (n + 1) - weight n| * bound := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (prefix_bound N le_rfl) (abs_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (prefix_bound (n + 1) (by
          have := Finset.mem_range.mp hn; omega)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Paper: a:weight-transfer.
Increasing nonnegative weights cost at most twice their largest value. -/
theorem weighted_sum_le_of_monotone (weight : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ)
    (bound maximum : ℝ) (bound_nonneg : 0 ≤ bound)
    (prefix_bound : PrefixSumBound f N bound) (monotone : Monotone weight)
    (weight_nonneg : 0 ≤ weight 0) (weight_le : weight (N - 1) ≤ maximum) :
    ‖∑ n ∈ Finset.range N, weight n • f n‖ ≤ 2 * bound * maximum := by
  have hnonnegative : 0 ≤ weight (N - 1) := weight_nonneg.trans (monotone (Nat.zero_le _))
  have hvariation : (∑ n ∈ Finset.range (N - 1), |weight (n + 1) - weight n|) =
      weight (N - 1) - weight 0 := by
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (monotone (Nat.le_succ _)))]
    exact Finset.sum_range_sub weight (N - 1)
  apply (weighted_sum_le_variation weight f N bound bound_nonneg prefix_bound).trans
  rw [hvariation, abs_of_nonneg hnonnegative]
  nlinarith

/-- Paper: a:weight-transfer.
Decreasing nonnegative weights cost only their initial value. -/
theorem weighted_sum_le_of_antitone (weight : ℕ → ℝ) (f : ℕ → ℂ) (N : ℕ)
    (bound : ℝ) (bound_nonneg : 0 ≤ bound)
    (prefix_bound : PrefixSumBound f N bound) (antitone : Antitone weight)
    (weight_nonneg : 0 ≤ weight (N - 1)) :
    ‖∑ n ∈ Finset.range N, weight n • f n‖ ≤ bound * weight 0 := by
  have hvariation : (∑ n ∈ Finset.range (N - 1), |weight (n + 1) - weight n|) =
      weight 0 - weight (N - 1) := by
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (antitone (Nat.le_succ _)))]
    rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
    ring
  apply (weighted_sum_le_variation weight f N bound bound_nonneg prefix_bound).trans
  rw [hvariation, abs_of_nonneg weight_nonneg]
  ring_nf
  exact le_rfl

/-- The natural logarithm at natural inputs, with its real convention at zero,
is monotone and nonnegative. -/
theorem log_nat_monotone : Monotone (fun n : ℕ => Real.log (n : ℝ)) := by
  intro a b hab
  by_cases ha : a = 0
  · subst a
    simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero ha)) (by exact_mod_cast hab)

/-- Paper: a:weight-transfer.
Uniform prefix bounds allow insertion of a logarithmic weight. -/
theorem log_weighted_sum_le (f : ℕ → ℂ) (N : ℕ) (bound : ℝ)
    (bound_nonneg : 0 ≤ bound) (prefix_bound : PrefixSumBound f N bound) :
    ‖∑ n ∈ Finset.range N, (Real.log (n : ℝ) : ℂ) * f n‖ ≤
      2 * bound * Real.log (N : ℝ) := by
  have h := weighted_sum_le_of_monotone (fun n => Real.log (n : ℝ)) f N
    bound (Real.log (N : ℝ)) bound_nonneg prefix_bound log_nat_monotone
    (by simp) (log_nat_monotone (Nat.sub_le N 1))
  simpa only [Complex.real_smul] using h

end
end Arithmetic
end GelfondSarnak
