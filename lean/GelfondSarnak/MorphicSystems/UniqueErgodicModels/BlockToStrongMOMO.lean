import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Defs
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.BlockSequences
import GelfondSarnak.MorphicSystems.BlockUniform

/-!
# The block theorem implies the strong MOMO property

First step of the proof of `cor:momo-models`. Let `0 = b_0 < b_1 < ⋯` with `b_{k+1} - b_k → ∞`.
For `N ≥ 1` the left endpoints `1` and the `b_k ∈ [1, N]` define a partition of `[1, N]` into
`o(N)` intervals (`blockStarts`). For `N = b_K - 1` the blocks `[b_k, b_{k+1})`, `1 ≤ k < K`, are
intervals of this partition, and the block `k = 0` is bounded independently of `K`. Hence the
conclusion of `d:block` with `D = 1` for all `f ∈ C(X)` gives the strong MOMO property
(`strongMOMO_of_block`).
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology GelfondSarnak.Morphic GelfondSarnak.MorphicSystems
open scoped BigOperators

/-- The left endpoints `1` and `b_k ∈ [1, N]`, `k ≥ 1`. -/
def blockStarts (b : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (insert 1 ((Finset.Icc 1 (blockIndex b N)).image b)).filter fun a => 1 ≤ a ∧ a ≤ N

section

variable {b : ℕ → ℕ}

theorem blockStarts_partition (b : ℕ → ℕ) (N : ℕ) :
    IsIntervalPartitionStarts (blockStarts b N) N :=
  ⟨fun _ ha => Finset.mem_Icc.mpr (Finset.mem_filter.mp ha).2,
    fun hN => Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, le_rfl, hN⟩⟩

theorem card_blockStarts_le (b : ℕ → ℕ) (N : ℕ) :
    (blockStarts b N).card ≤ blockIndex b N + 1 := by
  refine (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1
  simp

theorem blockStarts_sparse (hb0 : b 0 = 0)
    (hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop) :
    Tendsto (fun N : ℕ => ((blockStarts b N).card : ℝ) / N) atTop (𝓝 0) := by
  have h1 := (tendsto_blockIndex_div hb0 hgap).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at h1
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  exact_mod_cast card_blockStarts_le b N

theorem apply_mem_blockStarts (hb : StrictMono b) {k N : ℕ} (hk : 1 ≤ k) (h : b k ≤ N) :
    b k ∈ blockStarts b N :=
  Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨k, Finset.mem_Icc.mpr ⟨hk, le_blockIndex hb h⟩, rfl⟩), hk.trans (hb.id_le k), h⟩

theorem mem_blockStarts {s N : ℕ} (h : s ∈ blockStarts b N) :
    s ≤ N ∧ (s = 1 ∨ ∃ j, s = b j) := by
  obtain ⟨h1, -, h3⟩ := Finset.mem_filter.mp h
  refine ⟨h3, ?_⟩
  rcases Finset.mem_insert.mp h1 with h | h
  · exact Or.inl h
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨j, rfl⟩

/-- At scale `N = b_K - 1` the interval starting at `b_k`, `1 ≤ k < K`, is `[b_k, b_{k+1})`. -/
theorem block_blockStarts (hb : StrictMono b) {k K : ℕ} (hk : 1 ≤ k) (hkK : k < K) :
    block (blockStarts b (b K - 1)) (b K - 1) (b k) = Finset.Ico (b k) (b (k + 1)) := by
  have hbk : 1 ≤ b k := hk.trans (hb.id_le k)
  have hlt : b k < b K := hb hkK
  unfold block
  congr 1
  refine nextStart_eq_of (fun s hs hlt' => ?_) ?_
  · obtain ⟨-, rfl | ⟨j, rfl⟩⟩ := mem_blockStarts hs
    · omega
    · exact hb.monotone (hb.lt_iff_lt.mp hlt')
  · rcases Nat.lt_or_ge (k + 1) K with h | h
    · left
      have : b (k + 1) < b K := hb h
      exact ⟨apply_mem_blockStarts hb (Nat.le_add_left 1 k) (by omega), hb (Nat.lt_succ_self k)⟩
    · right
      have hK : K = k + 1 := by omega
      subst hK
      refine ⟨by omega, fun s hs => ?_⟩
      obtain ⟨hsN, rfl | ⟨j, rfl⟩⟩ := mem_blockStarts hs
      · exact hbk
      · have : j < k + 1 := hb.lt_iff_lt.mp (by omega)
        exact hb.monotone (Nat.le_of_lt_succ this)

end

/-- If the block form of `d:block` with speed `D = 1` holds for a bounded weight `u` and all
continuous observables of a compact system `(X, T)`, then `(X, T)` has the strong MOMO property
relative to `u`. -/
theorem strongMOMO_of_block {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : X → X}
    {u : ℕ → ℂ} (hu : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C)
    (h : ∀ f : C(X, ℂ), FactorBlockOrthogonality T 1 f fun _ => u) : StrongMOMO T u := by
  intro b hb0 hb hgap x f
  obtain ⟨C, hC⟩ := hu
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let c : ℕ → ℝ := fun k => ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), f (T^[n - b k] (x k)) * u n‖
  have hc0 : ∀ k, 0 ≤ c k := fun k => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hblock := h f (blockStarts b) (blockStarts_partition b) (blockStarts_sparse hb0 hgap)
    (ε / 2) (half_pos hε)
  have hbtop : Tendsto (fun K => b K - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hb.tendsto_atTop
  have hconst : ∀ᶠ K : ℕ in atTop, 2 * c 0 / ε < b K :=
    (tendsto_natCast_atTop_atTop.comp hb.tendsto_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [hbtop.eventually hblock, hconst, eventually_ge_atTop 1] with K hK hK0 hK1
  have hpos : 0 < b K := (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1).trans_le (hb.id_le K)
  have hpos' : (0 : ℝ) < b K := by exact_mod_cast hpos
  -- the blocks `1 ≤ k < K` are blocks of the partition
  have hmain : ∑ k ∈ Finset.Ico 1 K, c k ≤ ε / 2 * b K := by
    have h1 := hK fun n => x (blockIndex b n)
    have h2 : ∑ k ∈ Finset.Ico 1 K, c k ≤ ε / 2 * ((b K - 1 : ℕ) : ℝ) := by
      refine le_trans ?_ h1
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (s := (Finset.Ico 1 K).image b) (fun a ha => ?_) fun _ _ _ => norm_nonneg _)
      · rw [Finset.sum_image fun k _ k' _ hkk => hb.injective hkk]
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.mp hk
        rw [block_blockStarts hb hk1 hkK, blockIndex_apply hb]
        refine congrArg norm (Finset.sum_congr rfl fun n _ => ?_)
        rw [one_mul, mul_comm]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.mp hk
        have : b k < b K := hb hkK
        exact apply_mem_blockStarts hb hk1 (by omega)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (half_pos hε).le)
    exact_mod_cast Nat.sub_le _ _
  have hsplit : ∑ k ∈ Finset.range K, c k = c 0 + ∑ k ∈ Finset.Ico 1 K, c k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hK1]
  have h3 : 2 * c 0 < b K * ε := (div_lt_iff₀ hε).mp hK0
  have h4 : 0 ≤ ∑ k ∈ Finset.range K, c k := Finset.sum_nonneg fun k _ => hc0 k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) h4), inv_mul_eq_div,
    div_lt_iff₀ hpos']
  show ∑ k ∈ Finset.range K, c k < ε * b K
  rw [hsplit]
  linarith

end GelfondSarnak.UniqueErgodicModels
