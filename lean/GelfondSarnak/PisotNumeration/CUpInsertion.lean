import GelfondSarnak.PisotNumeration.CUpStatement

/-!
# Endpoint costs of the insertion

Paper: c:upper-tree, "Insertion and linearization" and the `σ = 0` marginals: translating the
uniform variable `x ∈ [M]` by an integer `h` independent of `x` changes every mean of a function
of modulus at most one by at most `2|h|/M`; in particular the law of `x + h` differs from the
uniform law on arbitrary events by at most `2|h|/M`. With `M = ⌊N²⌋` and
`|h| ≤ N^{1.76 + 2γ_o/(1000 s²)}` this is the paper's `O(Q^{-5})` replacement cost, and
averaging over the independent shift gives the same bound for the inserted point `X'`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators

theorem cup_Icc_sum_eq_range (M : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, f (n : ℤ) = ∑ k ∈ Finset.range M, f ((k : ℤ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    push_cast; ring_nf

/-- Telescoping a nonnegative translation. -/
theorem cup_shift_sum_le (M : ℕ) (f : ℤ → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (h : ℕ) :
    ‖∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + h) - f ((k : ℤ) + 1))‖ ≤ 2 * h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hsplit : ∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + (h + 1 : ℕ)) - f ((k : ℤ) + 1)) =
        ∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + h) - f ((k : ℤ) + 1)) +
          ∑ k ∈ Finset.range M, (f (((k + 1 : ℕ) : ℤ) + 1 + h) - f ((k : ℤ) + 1 + h)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      push_cast; ring_nf
    rw [hsplit, Finset.sum_range_sub (fun k : ℕ => f ((k : ℤ) + 1 + h))]
    calc ‖∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + h) - f ((k : ℤ) + 1)) +
          (f ((M : ℤ) + 1 + h) - f (((0 : ℕ) : ℤ) + 1 + h))‖
        ≤ ‖∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + h) - f ((k : ℤ) + 1))‖ +
          (‖f ((M : ℤ) + 1 + h)‖ + ‖f (((0 : ℕ) : ℤ) + 1 + h)‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ 2 * h + (1 + 1) := add_le_add ih (add_le_add (hf _) (hf _))
      _ = 2 * ((h + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Paper: c:upper-tree, insertion cost: `|𝔼_{x∈[M]} f(x+h) - 𝔼_{x∈[M]} f(x)| ≤ 2|h|/M`. -/
theorem cup_shift_mean_le (M : ℕ) (f : ℤ → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) (h : ℤ) :
    ‖cupMean M (fun x => f (x + h)) - cupMean M f‖ ≤ 2 * |(h : ℝ)| / M := by
  by_cases hM : M = 0
  · subst hM; simp [cupMean]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hsum : ‖∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + h) - f ((k : ℤ) + 1))‖ ≤ 2 * |(h : ℝ)| := by
    rcases le_or_gt 0 h with h0 | h0
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have := cup_shift_sum_le M f hf n
      simpa using this
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h0.le
      subst hn
      let g : ℤ → ℂ := fun y => f (y - n)
      have := cup_shift_sum_le M g (fun y => hf _) n
      have heq : ∑ k ∈ Finset.range M, (f ((k : ℤ) + 1 + -(n : ℤ)) - f ((k : ℤ) + 1)) =
          -∑ k ∈ Finset.range M, (g ((k : ℤ) + 1 + n) - g ((k : ℤ) + 1)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro k _
        simp only [g]; ring_nf
      rw [heq, norm_neg]
      simpa using this
  unfold cupMean
  rw [← mul_sub, cup_Icc_sum_eq_range M (fun x => f (x + h)), cup_Icc_sum_eq_range M f,
    ← Finset.sum_sub_distrib, norm_mul,
    norm_inv, Complex.norm_natCast]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [add_assoc, add_comm, add_left_comm] using hsum)
    (by positivity)

/-- The real form for events: the law of `x + h`, `x` uniform on `[M]`, differs from the uniform
law by at most `2|h|/M` on every event. -/
theorem cup_shift_event_le (M : ℕ) (E : Set ℤ) (h : ℤ) :
    |cupRealMean M (fun x => E.indicator 1 (x + h)) - cupRealMean M (E.indicator 1)| ≤
      2 * |(h : ℝ)| / M := by
  have hc := cup_shift_mean_le M (fun y => ((E.indicator 1 y : ℝ) : ℂ))
    (fun y => by
      by_cases hy : y ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]) h
  have heq : ((cupRealMean M (fun x => E.indicator 1 (x + h)) -
      cupRealMean M (E.indicator 1) : ℝ) : ℂ) =
      cupMean M (fun x => ((E.indicator 1 (x + h) : ℝ) : ℂ)) -
        cupMean M (fun y => ((E.indicator 1 y : ℝ) : ℂ)) := by
    simp only [cupRealMean, cupMean]
    push_cast; ring
  rw [← heq, Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

end GelfondSarnak.PisotNumeration
