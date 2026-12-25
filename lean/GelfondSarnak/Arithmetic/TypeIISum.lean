import GelfondSarnak.Arithmetic.TypeI
import GelfondSarnak.Arithmetic.TypeIIBlock

/-! Summing the relevant Type-II boxes with exact product cutoffs. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak
namespace Arithmetic
noncomputable section

/-- The two factor variables are partitioned independently; the summand itself
retains the original product condition. -/
theorem sum_product_dyadicBlocks (kernel : ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, kernel m n) =
      ∑ k ∈ dyadicLevels N, ∑ l ∈ dyadicLevels N,
        ∑ m ∈ dyadicBlock k, ∑ n ∈ dyadicBlock l,
          if m ≤ N then if n ≤ N then kernel m n else 0 else 0 := by
  rw [sum_dyadicBlocks]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (∑ m ∈ dyadicBlock k, if m ≤ N then ∑ n ∈ Finset.Icc 1 N, kernel m n else 0) =
        ∑ m ∈ dyadicBlock k, ∑ l ∈ dyadicLevels N, ∑ n ∈ dyadicBlock l,
          if m ≤ N then if n ≤ N then kernel m n else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m ≤ N
      · simp only [hm, if_true]
        exact sum_dyadicBlocks (kernel m) N
      · simp [hm]
    _ = _ := Finset.sum_comm

/-- Restricting either coefficient to the original factor range absorbs the
separate endpoint masks and leaves the original product mask unchanged. -/
theorem dyadic_convolution_sum {X : ℝ} (hX : 1 ≤ X) (interval : SummationInterval X)
    (a b : ArithmeticFunction ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ interval.indices, (a * b) n * f n) =
      ∑ k ∈ dyadicLevels ⌊2 * X⌋₊, ∑ l ∈ dyadicLevels ⌊2 * X⌋₊,
        typeIISum f interval (2 ^ k) (2 ^ l)
          (fun m => if m ≤ ⌊2 * X⌋₊ then a m else 0)
          (fun n => if n ≤ ⌊2 * X⌋₊ then b n else 0) := by
  rw [interval_convolution_sum hX, sum_product_dyadicBlocks]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [typeIISum, ← dyadicBlock_eq_Ico]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  by_cases hm : m ≤ ⌊2 * X⌋₊ <;> by_cases hn : n ≤ ⌊2 * X⌋₊ <;> simp [hm, hn]

/-- Paper: a:weight-transfer.
The high-support convolution is controlled by the genuine Type-II hypothesis,
with all original product and endpoint restrictions still present. -/
theorem typeII_convolution_bound {X U E C : ℝ} {f : ℕ → ℂ}
    (estimate : TypeIIEstimate X U E C f) (hX : 1 ≤ X) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (interval : SummationInterval X) (a b : ArithmeticFunction ℂ) (H : ℝ) (hH : 0 < H)
    (support_a : ∀ n : ℕ, (n : ℝ) ≤ U → a n = 0)
    (support_b : ∀ n : ℕ, (n : ℝ) ≤ U → b n = 0)
    (bounded_a : ∀ n : ℕ, (n : ℝ) ≤ 2 * X → ‖a n‖ ≤ H)
    (bounded_b : ∀ n : ℕ, ‖b n‖ ≤ (divisorCount 2 n : ℝ)) :
    ‖∑ n ∈ interval.indices, (a * b) n * f n‖ ≤
      16 * C * X * E * H * transferLog X ^ 4 := by
  classical
  let N := ⌊2 * X⌋₊
  let aa : ℕ → ℂ := fun n => if n ≤ N then a n else 0
  let bb : ℕ → ℂ := fun n => if n ≤ N then b n else 0
  have hNle : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have haa (n : ℕ) : ‖aa n‖ ≤ H := by
    dsimp [aa]
    split_ifs with hn
    · exact bounded_a n ((by exact_mod_cast hn : (n : ℝ) ≤ (N : ℝ)).trans hNle)
    · simpa using hH.le
  have hbb (n : ℕ) : ‖bb n‖ ≤ (divisorCount 2 n : ℝ) := by
    dsimp [bb]
    split_ifs
    · exact bounded_b n
    · simp
  have hsupa (n : ℕ) (hn : (n : ℝ) ≤ U) : aa n = 0 := by simp [aa, support_a n hn]
  have hsupb (n : ℕ) (hn : (n : ℝ) ≤ U) : bb n = 0 := by simp [bb, support_b n hn]
  have hblock (k l : ℕ) :
      ‖typeIISum f interval (2 ^ k) (2 ^ l) aa bb‖ ≤
        4 * C * X * E * H * transferLog X ^ 2 := by
    by_cases hactive : ∃ m ∈ dyadicBlock k, ∃ n ∈ dyadicBlock l,
        aa m ≠ 0 ∧ bb n ≠ 0 ∧ m * n ∈ interval.indices
    · rcases hactive with ⟨m, hm, n, hn, ham, hbn, hproduct⟩
      have hma : U < (m : ℝ) := by
        by_contra h
        exact ham (hsupa m (le_of_not_gt h))
      have hnb : U < (n : ℝ) := by
        by_contra h
        exact hbn (hsupb n (le_of_not_gt h))
      have hscales := dyadic_product_scales hm hn
        (by simpa only [Nat.cast_mul] using
          And.intro (interval.lower (m * n) hproduct) (interval.upper (m * n) hproduct))
      exact typeII_block_bound estimate hX hC hE interval (2 ^ k) (2 ^ l)
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
        (dyadic_lower_gt_half hm hma) (dyadic_lower_gt_half hn hnb)
        hscales.1 hscales.2 aa bb H hH (fun m _ => haa m) hbb
    · have hzero : typeIISum f interval (2 ^ k) (2 ^ l) aa bb = 0 := by
        unfold typeIISum
        rw [← dyadicBlock_eq_Ico, ← dyadicBlock_eq_Ico]
        apply Finset.sum_eq_zero
        intro m hm
        apply Finset.sum_eq_zero
        intro n hn
        by_cases ham : aa m = 0
        · simp [ham]
        by_cases hbn : bb n = 0
        · simp [hbn]
        have hp : m * n ∉ interval.indices := fun hp => hactive ⟨m, hm, n, hn, ham, hbn, hp⟩
        simp [hp]
      rw [hzero, norm_zero]
      positivity
  have hlevels : ((dyadicLevels N).card : ℝ) ≤ 2 * transferLog X := by
    have hfirst := dyadicLevels_card_le N
    have hNpos : 0 < (N : ℝ) := by
      have h : 1 ≤ N := by apply Nat.le_floor; norm_num; linarith
      exact_mod_cast (by omega : 0 < N)
    have hlog := Real.log_le_log hNpos (hNle.trans (by linarith : 2 * X ≤ 4 * X))
    unfold transferLog
    linarith
  rw [dyadic_convolution_sum hX]
  change ‖∑ k ∈ dyadicLevels N, ∑ l ∈ dyadicLevels N,
    typeIISum f interval (2 ^ k) (2 ^ l) aa bb‖ ≤ _
  calc
    _ ≤ ∑ k ∈ dyadicLevels N, ∑ l ∈ dyadicLevels N,
        ‖typeIISum f interval (2 ^ k) (2 ^ l) aa bb‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ dyadicLevels N, ∑ _l ∈ dyadicLevels N,
        4 * C * X * E * H * transferLog X ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      exact hblock k l
    _ = ((dyadicLevels N).card : ℝ) ^ 2 *
        (4 * C * X * E * H * transferLog X ^ 2) := by simp; ring
    _ ≤ (2 * transferLog X) ^ 2 *
        (4 * C * X * E * H * transferLog X ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlevels 2
    _ = _ := by ring

end
end Arithmetic
end GelfondSarnak
