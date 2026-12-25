import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Defs
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.BlockSequences

/-!
# Sequences shadowed by a system with the strong MOMO property

The combinatorial part of the implication P1 ⇒ P2 (arXiv:1704.03506, Section 2.1) used for
`cor:momo-models`. Let `(Y, S)` have the strong MOMO property relative to a bounded `u`, let
`g_1, …, g_t ∈ C(Y)` and let `(a_n)` be a bounded sequence. The time `n` is *shadowed* at level
`L` with accuracy `η` when some `g_j` and some orbit segment of length `L` in `Y` satisfy
`∑_{s < L} |a_{n+s} - g_j(S^s y)| ≤ η L`. If for every fixed `L` the times which are not shadowed
have upper density at most `η`, then `|∑_{n < N} a_n u(n)| ≤ K η N` for all large `N`, where `K`
depends only on the bounds of `u`, `a` and the `g_j`
(`eventually_norm_sum_le_of_shadowed`).

The blocks are built greedily: `b_{k+1}` is the first time `n ≥ b_k + ℓ(b_k)` which is shadowed at
its level `ℓ(n)`, where `ℓ(n) → ∞` slowly.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology
open scoped BigOperators

/-- The time `n` of the sequence `a` is shadowed at level `L` with accuracy `η` by an orbit
segment of `(Y, S)` seen through one of the functions `g_j`. -/
def Shadowed {Y : Type*} [TopologicalSpace Y] (S : Y → Y) {t : ℕ} (g : Fin t → C(Y, ℂ))
    (a : ℕ → ℂ) (η : ℝ) (L n : ℕ) : Prop :=
  ∃ (j : Fin t) (y : Y), ∑ s ∈ Finset.range L, ‖a (n + s) - g j (S^[s] y)‖ ≤ η * L

/-- The greedy block sequence: from a level function `ℓ ≥ 1` and an unbounded set of good times,
blocks `0 = b_0 < b_1 < ⋯` such that `b_1, b_2, …` are good, `b_{k+1} ≥ b_k + ℓ(b_k)` and no time
in `[b_k + ℓ(b_k), b_{k+1})` is good. -/
theorem exists_greedy_blocks (good : ℕ → Prop) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (hgood : ∀ m, ∃ n, m ≤ n ∧ good n) :
    ∃ b : ℕ → ℕ, b 0 = 0 ∧ StrictMono b ∧ (∀ k, good (b (k + 1))) ∧
      (∀ k, b k + ℓ (b k) ≤ b (k + 1)) ∧
      ∀ k n, b k + ℓ (b k) ≤ n → n < b (k + 1) → ¬ good n := by
  classical
  have hnext : ∀ m, ∃ n, m ≤ n ∧ good n ∧ ∀ i, m ≤ i → i < n → ¬ good i := by
    intro m
    refine ⟨Nat.find (hgood m), (Nat.find_spec (hgood m)).1, (Nat.find_spec (hgood m)).2,
      fun i hi hlt hg => ?_⟩
    exact Nat.find_min (hgood m) hlt ⟨hi, hg⟩
  choose nx h1 h2 h3 using hnext
  let b : ℕ → ℕ := fun k => Nat.rec 0 (fun _ r => nx (r + ℓ r)) k
  have hs : ∀ k, b (k + 1) = nx (b k + ℓ (b k)) := fun k => rfl
  refine ⟨b, rfl, strictMono_nat_of_lt_succ fun k => ?_, fun k => hs k ▸ h2 _,
    fun k => hs k ▸ h1 _, fun k n hn hlt => h3 _ n hn (hs k ▸ hlt)⟩
  have := h1 (b k + ℓ (b k))
  have := hℓ (b k)
  rw [hs]
  omega

/-- A set of times whose complement has upper density below one is unbounded. -/
theorem exists_good_ge {good : ℕ → Prop} [DecidablePred fun n => ¬ good n] {θ : ℝ} (hθ : θ < 1)
    (h : ∀ᶠ N : ℕ in atTop, (((Finset.range N).filter fun n => ¬ good n).card : ℝ) ≤ θ * N)
    (m : ℕ) : ∃ n, m ≤ n ∧ good n := by
  by_contra hcon
  push Not at hcon
  have hev : ∀ᶠ N : ℕ in atTop, (m : ℝ) / (1 - θ) < N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N, hN, hlt⟩ := (h.and hev).exists
  have hsub : Finset.Ico m N ⊆ (Finset.range N).filter fun n => ¬ good n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.2, hcon n hn.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h1
  have h2 : (N : ℝ) ≤ m + ((Finset.range N).filter fun n => ¬ good n).card := by
    exact_mod_cast (by omega : N ≤ m + ((Finset.range N).filter fun n => ¬ good n).card)
  have h3 : (m : ℝ) < N * (1 - θ) := (div_lt_iff₀ (by linarith)).mp hlt
  nlinarith

section

variable {Y : Type*} [TopologicalSpace Y] {S : Y → Y} {u : ℕ → ℂ} {t : ℕ} {g : Fin t → C(Y, ℂ)}
  {a : ℕ → ℂ} {A C η : ℝ}

/-- The error on one block: on the first `ℓ` times the shadowing bound, on the remaining (bad)
times the trivial bound. -/
theorem block_error_le (hA : 0 ≤ A) (ha : ∀ n, ‖a n‖ ≤ A) (hg : ∀ j y, ‖g j y‖ ≤ A)
    {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) {m m' ℓ : ℕ} (hℓ : m + ℓ ≤ m')
    (hbad : ∀ n, m + ℓ ≤ n → n < m' → β n = 1) {j : Fin t} {y : Y}
    (hsh : ∑ s ∈ Finset.range ℓ, ‖a (m + s) - g j (S^[s] y)‖ ≤ η * ℓ) :
    ∑ n ∈ Finset.Ico m m', ‖a n - g j (S^[n - m] y)‖ ≤
      η * ℓ + 2 * A * ∑ n ∈ Finset.Ico m m', β n := by
  rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right m ℓ) hℓ]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_Ico_eq_sum_range]
    simpa using hsh
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (f := fun n => ‖a n - g j (S^[n - m] y)‖)
      (g := fun n => 2 * A * β n) fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_left (Nat.le_add_right m ℓ)) fun n _ _ => ?_)
    · rw [Finset.mem_Ico] at hn
      rw [hbad n hn.1 hn.2, mul_one]
      calc ‖a n - g j (S^[n - m] y)‖ ≤ ‖a n‖ + ‖g j (S^[n - m] y)‖ := norm_sub_le _ _
        _ ≤ 2 * A := by linarith [ha n, hg j (S^[n - m] y)]
    · have := hβ0 n
      positivity

/-- Total error over the first `K` blocks. -/
theorem blocks_error_le (hA : 0 ≤ A) (hη : 0 ≤ η) (ha : ∀ n, ‖a n‖ ≤ A)
    (hg : ∀ j y, ‖g j y‖ ≤ A) {β : ℕ → ℝ} (hβ0 : ∀ n, 0 ≤ β n) {b ℓ : ℕ → ℕ} (hb0 : b 0 = 0)
    (hℓ : ∀ k, b k + ℓ (b k) ≤ b (k + 1))
    (hbad : ∀ k n, b k + ℓ (b k) ≤ n → n < b (k + 1) → β n = 1) {j : ℕ → Fin t} {y : ℕ → Y}
    (hsh : ∀ k, 1 ≤ k → ∑ s ∈ Finset.range (ℓ (b k)), ‖a (b k + s) - g (j k) (S^[s] (y k))‖ ≤
      η * ℓ (b k)) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (b k) (b (k + 1)),
        ‖a n - g (j k) (S^[n - b k] (y k))‖ ≤
      2 * A * b 1 + η * b K + 2 * A * ∑ n ∈ Finset.range (b K), β n := by
  have hmono : Monotone b := monotone_nat_of_le_succ fun k => (Nat.le_add_right _ _).trans (hℓ k)
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, hb0, Nat.cast_zero, mul_zero, add_zero]
    positivity
  | succ K ih =>
    have hsplit : ∑ n ∈ Finset.range (b (K + 1)), β n =
        ∑ n ∈ Finset.range (b K), β n + ∑ n ∈ Finset.Ico (b K) (b (K + 1)), β n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hmono (Nat.le_succ K))]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h1 : ∑ n ∈ Finset.Ico (b 0) (b 1), ‖a n - g (j 0) (S^[n - b 0] (y 0))‖ ≤
          ∑ _n ∈ Finset.Ico (b 0) (b 1), 2 * A := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc ‖a n - g (j 0) (S^[n - b 0] (y 0))‖ ≤ ‖a n‖ + ‖g (j 0) (S^[n - b 0] (y 0))‖ :=
              norm_sub_le _ _
          _ ≤ 2 * A := by linarith [ha n, hg (j 0) (S^[n - b 0] (y 0))]
      rw [Finset.sum_const, Nat.card_Ico, hb0, Nat.sub_zero, nsmul_eq_mul] at h1
      have h2 : 0 ≤ ∑ n ∈ Finset.range (b 1), β n := Finset.sum_nonneg fun n _ => hβ0 n
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      rw [hb0]
      have h3 : 0 ≤ η * (b 1 : ℝ) := by positivity
      have h4 : 0 ≤ 2 * A * ∑ n ∈ Finset.range (b 1), β n := by positivity
      linarith
    · rw [Finset.sum_range_succ, hsplit]
      have h1 := block_error_le hA ha hg hβ0 (hℓ K) (hbad K) (hsh K hK)
      have h2 : ((b K : ℕ) : ℝ) + ℓ (b K) ≤ b (K + 1) := by exact_mod_cast hℓ K
      have h3 : η * ((b K : ℝ) + ℓ (b K)) ≤ η * b (K + 1) := mul_le_mul_of_nonneg_left h2 hη
      linarith

/-- The strong MOMO property for finitely many functions at once, with a varying choice of the
function on the blocks. -/
theorem StrongMOMO.eventually_sum_le (hS : StrongMOMO S u) {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb : StrictMono b) (hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop)
    (j : ℕ → Fin t) (y : ℕ → Y) (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∑ k ∈ Finset.range K,
      ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (j k) (S^[n - b k] (y k)) * u n‖ ≤ η * b K := by
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin t))
    fun i _ => hS b hb0 hb hgap y (g i)
  rw [Finset.sum_const_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη), eventually_ge_atTop 1] with K hK hK1
  have hpos : (0 : ℝ) < b K := by
    have : K ≤ b K := hb.id_le K
    exact_mod_cast (by omega : 0 < b K)
  rw [← Finset.mul_sum, inv_mul_eq_div, div_lt_iff₀ hpos] at hK
  refine le_trans ?_ hK.le
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  exact Finset.single_le_sum
    (f := fun i => ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), g i (S^[n - b k] (y k)) * u n‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ (j k))

open Classical in
/-- A bounded sequence most of whose times are shadowed, at every level, by orbit segments of a
system with the strong MOMO property is almost orthogonal to `u`. -/
theorem eventually_norm_sum_le_of_shadowed (hS : StrongMOMO S u) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hu : ∀ n, ‖u n‖ ≤ C) (ha : ∀ n, ‖a n‖ ≤ A) (hg : ∀ j y, ‖g j y‖ ≤ A) (hη : 0 < η)
    (hη1 : 3 * η < 1)
    (hsh : ∀ L : ℕ, 1 ≤ L → ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter fun n => ¬ Shadowed S g a η L n).card : ℝ) ≤ η * N) :
    ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Finset.range N, a n * u n‖ ≤ (C * (1 + 10 * A) + 2) * η * N := by
  obtain ⟨ℓ, hℓ1, hℓtop, hℓsmall, hcount⟩ := exists_slow_level hη (Shadowed S g a η) hsh
  set good : ℕ → Prop := fun n => Shadowed S g a η (ℓ n) n with hgood
  obtain ⟨b, hb0, hb, hbgood, hbℓ, hbbad⟩ := exists_greedy_blocks good ℓ hℓ1
    (exists_good_ge hη1 hcount)
  have hbtop : Tendsto b atTop atTop := hb.tendsto_atTop
  have hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      have := hbℓ k
      show ℓ (b k) ≤ _
      omega) (hℓtop.comp hbtop)
  -- the shadowing orbit segments
  have hchoice : ∀ k, ∃ (j : Fin t) (y : Y), 1 ≤ k →
      ∑ s ∈ Finset.range (ℓ (b k)), ‖a (b k + s) - g j (S^[s] y)‖ ≤ η * ℓ (b k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨j, y, -⟩ := hbgood 0
      exact ⟨j, y, fun h => absurd h (by omega)⟩
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      obtain ⟨j, y, h⟩ := hbgood i
      exact ⟨j, y, fun _ => h⟩
  choose j y hjy using hchoice
  -- the indicator of the times which are not shadowed
  let β : ℕ → ℝ := fun n => if ¬ good n then 1 else 0
  have hβ0 : ∀ n, 0 ≤ β n := fun n => by
    simp only [β]
    split_ifs <;> norm_num
  have hβ1 : ∀ n, ¬ good n → β n = 1 := fun n hn => by
    simp only [β, hn, not_false_eq_true, ite_true]
  have hβsum : ∀ N, ∑ n ∈ Finset.range N, β n =
      (((Finset.range N).filter fun n => ¬ good n).card : ℝ) := fun N => by
    simp only [β, Finset.sum_boole]
  have herr := blocks_error_le (S := S) (a := a) hA hη.le ha hg hβ0 hb0 hbℓ
    (fun k n h1 h2 => hβ1 n (hbbad k n h1 h2)) hjy
  have hmomo := hS.eventually_sum_le (g := g) hb0 hb hgap j y hη
  have hK := tendsto_blockIndex hb
  have hconst : ∀ᶠ N : ℕ in atTop, 2 * A * C * b 1 / η ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hK.eventually hmomo, hK.eventually (hbtop.eventually hℓsmall), hcount, hconst]
    with N hN1 hN2 hN3 hN4
  set K := blockIndex b N with hKdef
  have hbK : b K ≤ N := apply_blockIndex_le (hb0.le.trans (Nat.zero_le N))
  have hNlt : N < b (K + 1) := lt_apply_blockIndex_succ hb N
  have hbK' : (b K : ℝ) ≤ N := by exact_mod_cast hbK
  -- the tail `[b_K, N)`
  have htail : ‖∑ n ∈ Finset.Ico (b K) N, a n * u n‖ ≤ A * C * (4 * η * N) := by
    have h1 : ‖∑ n ∈ Finset.Ico (b K) N, a n * u n‖ ≤ (N - b K : ℕ) * (A * C) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∑ n ∈ Finset.Ico (b K) N, ‖a n * u n‖ ≤ ∑ _n ∈ Finset.Ico (b K) N, A * C := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul]
        exact mul_le_mul (ha n) (hu n) (norm_nonneg _) hA
      rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have h2 : Finset.Ico (b K + ℓ (b K)) N ⊆ (Finset.range N).filter fun n => ¬ good n := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.2,
        hbbad K n hn.1 (hn.2.trans hNlt)⟩
    have h3 := Finset.card_le_card h2
    rw [Nat.card_Ico] at h3
    have h4 : ((N - b K : ℕ) : ℝ) ≤
        ℓ (b K) + ((Finset.range N).filter fun n => ¬ good n).card := by
      exact_mod_cast (by omega : N - b K ≤
        ℓ (b K) + ((Finset.range N).filter fun n => ¬ good n).card)
    have h5 : η * (b K : ℝ) ≤ η * N := mul_le_mul_of_nonneg_left hbK' hη.le
    have h6 : ((N - b K : ℕ) : ℝ) ≤ 4 * η * N := by linarith
    calc _ ≤ ((N - b K : ℕ) : ℝ) * (A * C) := h1
      _ ≤ (4 * η * N) * (A * C) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = A * C * (4 * η * N) := by ring
  -- the complete blocks
  have hmain : ‖∑ n ∈ Finset.range (b K), a n * u n‖ ≤
      C * (2 * A * b 1 + η * N + 2 * A * (3 * η * N)) + η * N := by
    rw [sum_range_blocks hb.monotone hb0]
    have h1 : ∀ k, ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), a n * u n‖ ≤
        C * ∑ n ∈ Finset.Ico (b k) (b (k + 1)), ‖a n - g (j k) (S^[n - b k] (y k))‖ +
          ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (j k) (S^[n - b k] (y k)) * u n‖ := by
      intro k
      have e : ∑ n ∈ Finset.Ico (b k) (b (k + 1)), a n * u n =
          ∑ n ∈ Finset.Ico (b k) (b (k + 1)), (a n - g (j k) (S^[n - b k] (y k))) * u n +
            ∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (j k) (S^[n - b k] (y k)) * u n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ n ∈ Finset.range (b K), β n ≤ 3 * η * N := by
      refine le_trans ?_ hN3
      rw [← hβsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hbK) fun n _ _ => hβ0 n
    have h3 : η * (b K : ℝ) ≤ η * N := mul_le_mul_of_nonneg_left hbK' hη.le
    refine add_le_add (mul_le_mul_of_nonneg_left ((herr K).trans ?_) hC) (hN1.trans h3)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * A)
    linarith
  have hsplit : ∑ n ∈ Finset.range N, a n * u n =
      ∑ n ∈ Finset.range (b K), a n * u n + ∑ n ∈ Finset.Ico (b K) N, a n * u n := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) hbK]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hmain htail).trans ?_)
  have h7 : 2 * A * C * b 1 ≤ N * η := (div_le_iff₀ hη).mp hN4
  linarith

end

end GelfondSarnak.UniqueErgodicModels
