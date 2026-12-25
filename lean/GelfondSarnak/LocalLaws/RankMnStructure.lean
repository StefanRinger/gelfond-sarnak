import GelfondSarnak.LocalLaws.RankMnRank
import GelfondSarnak.Pisot.TraceForm

/-!
# Corollary `c:multinacci`, structural part

Paper: Corollary `c:multinacci` (first paragraph and proof). The exact trace relation of the ranks:
`G_i = Tr(cβ^i)` for every `i ≥ 0` with `c ∈ ℚ(β)`, `c > 0`. The sequence `G_i` satisfies the
recurrence of `f_k` from `i = 0` (`G_{i+k} = ∑_{j<k} G_{i+j}`), so `exists_trace_coeff` gives
`c`; and `|G_i − cβ^i| ≤ ∑_ψ |ψ(c)|` (the other conjugates of `β` lie in the unit disk), so
`c ≤ 0` would bound the unbounded sequence `G_i ≥ i + 1`.

Main result: `multinacciStructure_holds : MultinacciStructureStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration

/-- The multinacci recurrence from `i = 0`: `G_{i+k} = ∑_{j<k} G_{i+j}`. -/
theorem mnG_rec (k : ℕ) (_hk : 1 ≤ k) (i : ℕ) :
    mnG k (i + k) = ∑ j ∈ range k, mnG k (i + j) := by
  rw [mnG, dif_neg (by omega), Fin.sum_univ_eq_sum_range (fun j => mnG k (i + k - (j + 1))) k,
    ← Finset.sum_range_reflect (fun j => mnG k (i + j)) k]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  congr 1
  omega

/-- A positive trace coefficient: if `G_i = Tr(cβ^i)` for all `i` and `G` is unbounded, then
`c > 0`. -/
theorem trace_coeff_pos (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (c : Fld β)
    (G : ℕ → ℕ) (hG : ∀ i, (G i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ))
    (hunb : ∀ M : ℝ, ∃ i, M < G i) : 0 < (c : ℝ) := by
  classical
  by_contra hc
  push Not at hc
  set M : ℝ := ∑ ψ : Emb β, ‖ψ c‖ with hM
  obtain ⟨i, hi⟩ := hunb M
  have h1 := trace_eq_real_add (c * gen β ^ i)
  have hcoe : ((c * gen β ^ i : Fld β) : ℝ) = (c : ℝ) * β ^ i := by simp
  rw [hcoe] at h1
  have h2 : (((G i : ℝ) - (c : ℝ) * β ^ i : ℝ) : ℂ) =
      ∑ ψ ∈ Finset.univ.erase (realEmb β), ψ (c * gen β ^ i) := by
    rw [Complex.ofReal_sub, hG i, Complex.ofReal_ratCast, h1]
    ring
  have h3 : ‖∑ ψ ∈ Finset.univ.erase (realEmb β), ψ (c * gen β ^ i)‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun ψ hψ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun ψ _ _ => norm_nonneg (ψ c))
    rw [map_mul, map_pow, norm_mul, norm_pow]
    have hlt := norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)
    have : ‖ψ (gen β)‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hlt.le
    calc ‖ψ c‖ * ‖ψ (gen β)‖ ^ i ≤ ‖ψ c‖ * 1 :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = ‖ψ c‖ := mul_one _
  rw [← h2, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := le_abs_self ((G i : ℝ) - (c : ℝ) * β ^ i)
  have h5 : (c : ℝ) * β ^ i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg (by linarith [hP.2.1]) i)
  linarith

/-- Paper: c:multinacci. The exact trace relation (c:rank-trace) with `i₀ = 0` and
`c > 0`. -/
theorem mn_trace {k : ℕ} {β : ℝ} [Fact (IsIntegral ℤ β)] (hk : 2 ≤ k) (hβ1 : 1 < β)
    (hβ : Polynomial.aeval β (mnPoly k) = 0) :
    ∃ c : Fld β, 0 < (c : ℝ) ∧ ∀ i : ℕ,
      (mnG k i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ) := by
  have hR := mnRoot_of hk hβ1 hβ
  have hmin := mn_minpoly hk hβ1 hβ
  obtain ⟨c, hc⟩ := exists_trace_coeff (β := β) (by linarith) (fun i => (mnG k i : ℚ)) 0
    (fun i _ => by
      rw [hmin, mnPoly_natDegree, Finset.sum_range_succ]
      have hcoef : ∀ j ∈ range k, ((mnPoly k).coeff j : ℚ) * (mnG k (i + j) : ℚ) =
          -(mnG k (i + j) : ℚ) := by
        intro j hj
        have := mem_range.1 hj
        rw [mnPoly_coeff, if_neg (by omega), if_pos this]
        push_cast
        ring
      rw [Finset.sum_congr rfl hcoef, mnPoly_coeff, if_pos rfl, if_neg (lt_irrefl k),
        mnG_rec k (by omega) i]
      push_cast
      rw [Finset.sum_neg_distrib]
      ring)
  have htr : ∀ i : ℕ, (mnG k i : ℝ) = ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ) := by
    intro i
    have := hc i (Nat.zero_le i)
    rw [← this]
    push_cast
    rfl
  refine ⟨c, trace_coeff_pos β (mn_isPisot hk hβ1 hβ) c (mnG k) htr fun M => ?_, htr⟩
  obtain ⟨i, hi⟩ := exists_nat_gt M
  refine ⟨i, lt_of_lt_of_le hi ?_⟩
  have := hR.mnG_ge i
  exact_mod_cast (by omega : i ≤ mnG k i)

/-- Paper: Corollary `c:multinacci`, structural part. -/
theorem multinacciStructure_holds : MultinacciStructureStatement := by
  intro k hk
  obtain ⟨β₀, h1, _, h0⟩ := mn_exists_root k hk
  have hβ₀ : Polynomial.aeval β₀ (mnPoly k) = 0 := by rw [aeval_mnPoly]; exact h0
  have hR₀ : MnRoot k β₀ := mnRoot_of hk h1 hβ₀
  refine ⟨mn_irreducible hk h1 hβ₀, ⟨β₀, ⟨h1, hβ₀⟩, fun y hy => ?_⟩, hR₀.repr, ?_⟩
  · exact mn_root_unique k (by omega) (by linarith [hy.1]) (by linarith)
      (by rw [← aeval_mnPoly]; exact hy.2) h0
  · intro β _ hβ1 hβ
    have hR := mnRoot_of hk hβ1 hβ
    exact ⟨hR.lt_two, mn_isPisot hk hβ1 hβ, mn_minpoly hk hβ1 hβ, mn_cfprmNβ hk hβ1 hβ,
      mn_resonanceD hk hβ1 hβ, hR.legal_iff, hR.crankG_eq, mn_trace hk hβ1 hβ, hR.rankObj⟩

end GelfondSarnak.LocalLaws
