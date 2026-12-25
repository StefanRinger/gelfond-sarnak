import GelfondSarnak.MorphicSystems.UniqueErgodicModels.Defs
import GelfondSarnak.MorphicSystems.UniqueErgodicModels.BlockSequences
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Strong MOMO implies uniform convergence

Last step of the proof of `cor:momo-models` (compare the remark after Definition 6 in
arXiv:1704.03506): if `(Y, S)` has the strong MOMO property relative to a bounded `u`, then
`sup_{y ∈ Y} |N⁻¹ ∑_{n < N} g(S^n y) u(n)| → 0` for every `g ∈ C(Y)`
(`StrongMOMO.tendsto_iSup`).

If the convergence is not uniform, there are `ε > 0`, rapidly increasing `b_1 < b_2 < ⋯` and
points `y_k` with `|∑_{n < b_{k+1}} g(S^n y_k) u(n)| > ε b_{k+1}`. Starting the orbit at
`S^{b_k} y_k` on the block `[b_k, b_{k+1})`, the last block alone contradicts the strong MOMO
property.
-/

set_option autoImplicit false

namespace GelfondSarnak.UniqueErgodicModels

open Filter Topology
open scoped BigOperators

variable {Y : Type*} [TopologicalSpace Y] {S : Y → Y} {u : ℕ → ℂ}

/-- The strong MOMO property relative to a bounded `u` implies, for every bounded `g ∈ C(Y)`,
`|∑_{n < N} g(S^n y) u(n)| ≤ ε N` for all large `N`, uniformly in `y ∈ Y`. -/
theorem StrongMOMO.eventually_norm_sum_le (hS : StrongMOMO S u) {C G : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C) (g : C(Y, ℂ)) (hg : ∀ y, ‖g y‖ ≤ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ y : Y, ‖∑ n ∈ Finset.range N, g (S^[n] y) * u n‖ ≤ ε * N := by
  by_contra hcon
  rw [eventually_atTop] at hcon
  push Not at hcon
  choose nx hnx y₀ hy₀ using hcon
  have hY : Nonempty Y := ⟨y₀ 0⟩
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg (y₀ 0))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  obtain ⟨R, hR⟩ := exists_nat_ge (2 * (G * C) / ε)
  -- the rapidly increasing sequence
  obtain ⟨b, hb0, hs⟩ : ∃ b : ℕ → ℕ, b 0 = 0 ∧
      ∀ k, b (k + 1) = nx ((R + 1) * b k + k + 1) :=
    ⟨fun k => Nat.rec 0 (fun k r => nx ((R + 1) * r + k + 1)) k, rfl, fun k => rfl⟩
  have hgrow : ∀ k, (R + 1) * b k + k + 1 ≤ b (k + 1) := fun k => hs k ▸ hnx _
  have hgap' : ∀ k, k ≤ b (k + 1) - b k := by
    intro k
    have := hgrow k
    rw [Nat.succ_mul] at this
    omega
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun k => by
    have := hgrow k
    rw [Nat.succ_mul] at this
    omega
  have hgap : Tendsto (fun k => b (k + 1) - b k) atTop atTop :=
    tendsto_atTop_mono hgap' tendsto_id
  let y : ℕ → Y := fun k => y₀ ((R + 1) * b k + k + 1)
  have hy : ∀ k, ε * b (k + 1) < ‖∑ n ∈ Finset.range (b (k + 1)), g (S^[n] (y k)) * u n‖ :=
    fun k => hs k ▸ hy₀ _
  -- the last block is large
  have hlast : ∀ k, ε / 2 * b (k + 1) ≤
      ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (S^[n - b k] (S^[b k] (y k))) * u n‖ := by
    intro k
    have e : ∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (S^[n - b k] (S^[b k] (y k))) * u n =
        ∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (S^[n] (y k)) * u n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Finset.mem_Ico.mp hn).1]
    have hsplit : ∑ n ∈ Finset.range (b (k + 1)), g (S^[n] (y k)) * u n =
        ∑ n ∈ Finset.range (b k), g (S^[n] (y k)) * u n +
          ∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (S^[n] (y k)) * u n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hb.monotone (Nat.le_succ k))]
    have hfirst : ‖∑ n ∈ Finset.range (b k), g (S^[n] (y k)) * u n‖ ≤ b k * (G * C) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∑ n ∈ Finset.range (b k), ‖g (S^[n] (y k)) * u n‖ ≤
          ∑ _n ∈ Finset.range (b k), G * C := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hg _) (hu n) (norm_nonneg _) hG
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h1 := hy k
    rw [hsplit] at h1
    have h2 := h1.trans_le (norm_add_le _ _)
    have h3 : 2 * (G * C) ≤ R * ε := (div_le_iff₀ hε).mp hR
    have h4 : (R : ℝ) * b k ≤ b (k + 1) := by
      have := hgrow k
      rw [Nat.succ_mul] at this
      exact_mod_cast (by omega : R * b k ≤ b (k + 1))
    have h5 : (b k : ℝ) * (2 * (G * C)) ≤ b k * (R * ε) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have h6 : ε * ((R : ℝ) * b k) ≤ ε * b (k + 1) := mul_le_mul_of_nonneg_left h4 hε.le
    rw [e]
    linarith
  have hlim := (hS b hb0 hb hgap (fun k => S^[b k] (y k)) g).comp (tendsto_add_atTop_nat 1)
  have hge : ∀ k : ℕ, ε / 2 ≤ ((fun K : ℕ => (b K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ‖∑ n ∈ Finset.Ico (b k) (b (k + 1)), g (S^[n - b k] (S^[b k] (y k))) * u n‖) ∘
        fun a => a + 1) k := by
    intro k
    show ε / 2 ≤ (b (k + 1) : ℝ)⁻¹ * _
    have hpos : (0 : ℝ) < b (k + 1) := by
      have := hgrow k
      exact_mod_cast (by omega : 0 < b (k + 1))
    rw [inv_mul_eq_div, le_div_iff₀ hpos, Finset.sum_range_succ]
    exact (hlast k).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have := ge_of_tendsto' hlim hge
  linarith

/-- The strong MOMO property relative to a bounded `u` on a compact space implies
`sup_{y ∈ Y} |N⁻¹ ∑_{n < N} g(S^n y) u(n)| → 0` for every `g ∈ C(Y)`. -/
theorem StrongMOMO.tendsto_iSup [CompactSpace Y] (hS : StrongMOMO S u)
    (hu : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) (g : C(Y, ℂ)) :
    Tendsto (fun N : ℕ => ⨆ y : Y, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (S^[n] y) * u n‖)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hS.eventually_norm_sum_le hC g (fun y => g.norm_coe_le_norm y) (half_pos hε),
    eventually_gt_atTop 0] with N hN hNpos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hle : ∀ y, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (S^[n] y) * u n‖ ≤ ε / 2 := by
    intro y
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_iff₀ hN0]
    exact hN y
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun y => norm_nonneg _)]
  exact (Real.iSup_le hle (half_pos hε).le).trans_lt (half_lt_self hε)

end GelfondSarnak.UniqueErgodicModels
