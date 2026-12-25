import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Block sequences

Elementary facts on increasing integer sequences `b_0 < b_1 < ⋯`, used for the strong MOMO
property in `cor:momo-models`.

* `blockIndex b n` is the largest `k` with `b_k ≤ n`, the index of the block `[b_k, b_{k+1})`
  containing `n`.
* If the gaps `b_{k+1} - b_k` tend to infinity, then `blockIndex b N = o(N)`
  (`tendsto_blockIndex_div`): `[0, N)` meets only `o(N)` blocks, and only `o(N)` integers below
  `N` are followed by a block start (`card_succ_mem_range_le`).
* `sum_range_blocks` splits a sum over `[0, b_K)` into the blocks.
* `exists_slow_level` is the diagonal choice of a slowly growing level `ℓ(n) → ∞`: if for every
  fixed `L` the times which are not good for `L` have upper density at most `η`, then the times
  `n` which are not good for `ℓ(n)` have upper density at most `3η`.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology
open scoped BigOperators

/-- The largest `k` with `b k ≤ n` (for strictly increasing `b` with `b 0 ≤ n`). -/
def blockIndex (b : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => b k ≤ n) n

section BlockIndex

variable {b : ℕ → ℕ}

theorem le_blockIndex (hb : StrictMono b) {k n : ℕ} (h : b k ≤ n) : k ≤ blockIndex b n :=
  Nat.le_findGreatest ((hb.id_le k).trans h) h

theorem apply_blockIndex_le {n : ℕ} (h0 : b 0 ≤ n) : b (blockIndex b n) ≤ n :=
  Nat.findGreatest_spec (P := fun k => b k ≤ n) (Nat.zero_le n) h0

theorem lt_apply_blockIndex_succ (hb : StrictMono b) (n : ℕ) : n < b (blockIndex b n + 1) := by
  by_contra h
  have := le_blockIndex hb (not_lt.mp h)
  omega

theorem blockIndex_eq (hb : StrictMono b) {k n : ℕ} (h1 : b k ≤ n) (h2 : n < b (k + 1)) :
    blockIndex b n = k := by
  refine le_antisymm ?_ (le_blockIndex hb h1)
  have h3 : b (blockIndex b n) ≤ n := apply_blockIndex_le ((hb.monotone (Nat.zero_le k)).trans h1)
  have := hb.lt_iff_lt.mp (h3.trans_lt h2)
  omega

theorem blockIndex_apply (hb : StrictMono b) (k : ℕ) : blockIndex b (b k) = k :=
  blockIndex_eq hb le_rfl (hb (Nat.lt_succ_self k))

theorem blockIndex_mono (hb : StrictMono b) {m n : ℕ} (h0 : b 0 ≤ m) (h : m ≤ n) :
    blockIndex b m ≤ blockIndex b n :=
  le_blockIndex hb ((apply_blockIndex_le h0).trans h)

theorem tendsto_blockIndex (hb : StrictMono b) : Tendsto (blockIndex b) atTop atTop :=
  tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (b k)).mono fun _ hn => le_blockIndex hb hn

/-- If the gaps tend to infinity, then `b` grows faster than every linear function. -/
theorem exists_linear_lower_bound (hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop)
    (H : ℕ) : ∃ k₀ : ℕ, ∀ k, H * k ≤ b k + H * k₀ := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · exact ⟨0, fun k => by simp⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hgap.eventually (eventually_ge_atTop H))
  refine ⟨k₀, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rcases le_or_gt k₀ k with h | h
    · have := hk₀ k h
      rw [Nat.mul_succ]
      omega
    · calc H * (k + 1) ≤ H * k₀ := Nat.mul_le_mul_left _ h
        _ ≤ _ := Nat.le_add_left _ _

/-- The number of blocks meeting `[0, N]` is `o(N)` when the gaps tend to infinity. -/
theorem eventually_blockIndex_le (hb0 : b 0 = 0)
    (hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (blockIndex b N : ℝ) ≤ ε * N := by
  obtain ⟨H, hH⟩ := exists_nat_gt (2 / ε)
  have hHpos : (0 : ℝ) < H := (by positivity : (0 : ℝ) < 2 / ε).trans hH
  obtain ⟨k₀, hk₀⟩ := exists_linear_lower_bound hgap H
  have hev : ∀ᶠ N : ℕ in atTop, (2 * (k₀ : ℝ)) / ε ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with N hN
  have h1 : b (blockIndex b N) ≤ N := apply_blockIndex_le (hb0.le.trans (Nat.zero_le N))
  have h2 := hk₀ (blockIndex b N)
  have h3 : (H : ℝ) * blockIndex b N ≤ N + H * k₀ := by
    exact_mod_cast h2.trans (Nat.add_le_add_right h1 _)
  have h4 : 2 * (k₀ : ℝ) ≤ N * ε := (div_le_iff₀ hε).mp hN
  have h5 : 2 < H * ε := (div_lt_iff₀ hε).mp hH
  have h6 : (N : ℝ) * 2 ≤ N * (H * ε) := mul_le_mul_of_nonneg_left h5.le (Nat.cast_nonneg N)
  have h7 : (H : ℝ) * (2 * k₀) ≤ H * (N * ε) := mul_le_mul_of_nonneg_left h4 hHpos.le
  have h8 : (H : ℝ) * blockIndex b N ≤ H * (ε * N) := by linarith
  exact le_of_mul_le_mul_left h8 hHpos

theorem tendsto_blockIndex_div (hb0 : b 0 = 0)
    (hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop) :
    Tendsto (fun N : ℕ => (blockIndex b N : ℝ) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_blockIndex_le hb0 hgap (half_pos hε), eventually_gt_atTop 0]
    with N hN hpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ hN').mpr hN).trans_lt (half_lt_self hε)

open Classical in
/-- At most `blockIndex b N` integers `n < N` are followed by a block start. -/
theorem card_succ_mem_range_le (hb : StrictMono b) (hb0 : b 0 = 0) (N : ℕ) :
    ((Finset.range N).filter fun n => n + 1 ∈ Set.range b).card ≤ blockIndex b N := by
  have hsub : ((Finset.range N).filter fun n => n + 1 ∈ Set.range b) ⊆
      (Finset.Icc 1 (blockIndex b N)).image fun k => b k - 1 := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, k, hk⟩ := hn
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, le_blockIndex hb (by omega)⟩, by omega⟩
    by_contra h
    have : k = 0 := by omega
    subst this
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- A sum over `[0, b_K)` is the sum of the sums over the blocks `[b_k, b_{k+1})`, `k < K`. -/
theorem sum_range_blocks {M : Type*} [AddCommMonoid M] (hb : Monotone b) (hb0 : b 0 = 0)
    (F : ℕ → M) (K : ℕ) :
    ∑ n ∈ Finset.range (b K), F n =
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (b k) (b (k + 1)), F n := by
  induction K with
  | zero => simp [hb0]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hb (Nat.le_succ K))]

end BlockIndex

/-! ### The slowly growing level -/

/-- A strictly increasing sequence with prescribed lower bounds and prescribed ratio. -/
theorem exists_fast_sequence (c : ℕ → ℕ) (R : ℕ) :
    ∃ M : ℕ → ℕ, StrictMono M ∧ (∀ i, c i ≤ M i) ∧ ∀ i, R * M i ≤ M (i + 1) := by
  let M : ℕ → ℕ := fun i => Nat.rec (c 0) (fun j r => c (j + 1) + (R + 1) * r + 1) i
  have hs : ∀ i, M (i + 1) = c (i + 1) + (R + 1) * M i + 1 := fun i => rfl
  refine ⟨M, strictMono_nat_of_lt_succ fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hs, Nat.succ_mul]
    omega
  · cases i with
    | zero => exact le_rfl
    | succ i => rw [hs]; omega
  · rw [hs, Nat.succ_mul]
    omega

open Classical in
/-- The diagonal choice of a level: if for each fixed `L ≥ 1` eventually at most `η N` of the
integers `n < N` fail `G L n`, then there is a level `ℓ(n) ≥ 1` with `ℓ(n) → ∞`, eventually
`ℓ(n) ≤ η n`, such that eventually at most `3 η N` of the integers `n < N` fail `G (ℓ n) n`. -/
theorem exists_slow_level {η : ℝ} (hη : 0 < η) (G : ℕ → ℕ → Prop)
    (h : ∀ L : ℕ, 1 ≤ L → ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter fun n => ¬ G L n).card : ℝ) ≤ η * N) :
    ∃ ℓ : ℕ → ℕ, (∀ n, 1 ≤ ℓ n) ∧ Tendsto ℓ atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, (ℓ n : ℝ) ≤ η * n) ∧
      ∀ᶠ N : ℕ in atTop,
        (((Finset.range N).filter fun n => ¬ G (ℓ n) n).card : ℝ) ≤ 3 * η * N := by
  have h' : ∀ i : ℕ, ∃ c : ℕ, (∀ N, c ≤ N →
      (((Finset.range N).filter fun n => ¬ G (i + 1) n).card : ℝ) ≤ η * N) ∧
      ((i + 1 : ℕ) : ℝ) ≤ η * c := by
    intro i
    obtain ⟨c₁, hc₁⟩ := eventually_atTop.mp (h (i + 1) (Nat.le_add_left 1 i))
    obtain ⟨c₂, hc₂⟩ := exists_nat_ge (((i + 1 : ℕ) : ℝ) / η)
    refine ⟨max c₁ c₂, fun N hN => hc₁ N ((le_max_left _ _).trans hN), ?_⟩
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ c₂ * η := (div_le_iff₀ hη).mp hc₂
    have h2 : (c₂ : ℝ) ≤ (max c₁ c₂ : ℕ) := by exact_mod_cast le_max_right _ _
    nlinarith
  choose c hc hc' using h'
  obtain ⟨R, hR⟩ := exists_nat_ge (1 / η)
  obtain ⟨M, hM, hcM, hRM⟩ := exists_fast_sequence c R
  have hratio : ∀ i, (M i : ℝ) ≤ η * M (i + 1) := by
    intro i
    have h1 : 1 ≤ R * η := (div_le_iff₀ hη).mp hR
    have h2 : (R : ℝ) * M i ≤ M (i + 1) := by exact_mod_cast hRM i
    have h3 : (0 : ℝ) ≤ M i := Nat.cast_nonneg _
    nlinarith
  refine ⟨fun n => blockIndex M n + 1, fun n => Nat.le_add_left 1 _,
    (tendsto_add_atTop_nat 1).comp (tendsto_blockIndex hM), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn
    refine (hc' (blockIndex M n)).trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    exact_mod_cast (hcM _).trans (apply_blockIndex_le hn)
  · filter_upwards [eventually_ge_atTop (M 1)] with N hN
    have hM01 : M 0 ≤ M 1 := hM.monotone (Nat.zero_le 1)
    have hi1 : 1 ≤ blockIndex M N := le_blockIndex hM hN
    obtain ⟨i, hi⟩ : ∃ i, blockIndex M N = i + 1 := ⟨blockIndex M N - 1, by omega⟩
    have hMN : M (i + 1) ≤ N := hi ▸ apply_blockIndex_le (hM01.trans hN)
    have hsub : ((Finset.range N).filter fun n => ¬ G (blockIndex M n + 1) n) ⊆
        Finset.range (M i) ∪ ((Finset.range (M (i + 1))).filter fun n => ¬ G (i + 1) n) ∪
          ((Finset.range N).filter fun n => ¬ G (i + 1 + 1) n) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases h1 : n < M i
      · exact Or.inl (Or.inl h1)
      · have h2 : i ≤ blockIndex M n := le_blockIndex hM (not_lt.mp h1)
        by_cases h3 : n < M (i + 1)
        · have h4 : blockIndex M n = i := blockIndex_eq hM (not_lt.mp h1) h3
          rw [h4] at hn
          exact Or.inl (Or.inr ⟨h3, hn.2⟩)
        · have h5 : i + 1 ≤ blockIndex M n := le_blockIndex hM (not_lt.mp h3)
          have h6 : blockIndex M n ≤ i + 1 := hi ▸ blockIndex_mono hM
            ((hM.monotone (Nat.zero_le _)).trans (not_lt.mp h3)) hn.1.le
          have h7 : blockIndex M n = i + 1 := le_antisymm h6 h5
          rw [h7] at hn
          exact Or.inr hn
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_range] at hcard
    have hcard' : (((Finset.range N).filter fun n => ¬ G (blockIndex M n + 1) n).card : ℝ) ≤
        M i + ((Finset.range (M (i + 1))).filter fun n => ¬ G (i + 1) n).card +
          ((Finset.range N).filter fun n => ¬ G (i + 1 + 1) n).card := by
      exact_mod_cast hcard
    have e1 := hratio i
    have e2 := hc i (M (i + 1)) ((hcM i).trans (hM.monotone (Nat.le_succ i)))
    have e3 := hc (i + 1) N ((hcM (i + 1)).trans hMN)
    have e4 : η * (M (i + 1) : ℝ) ≤ η * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hMN) hη.le
    linarith

end GelfondSarnak.UniqueErgodicModels
