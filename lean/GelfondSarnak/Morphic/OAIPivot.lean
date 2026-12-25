import GelfondSarnak.Morphic.OAIChebyshev
import GelfondSarnak.MorphicInputs.OAIGraph

/-!
# The pivot saving of OAI Lemma 16.5

OAI, proof of Lemma 16.5: "The harmonic sum of a core prime in such an interval is `O(B^{−1+η})`,
uniformly in its position. To see this, write the interval as `(x, τx]`. If it meets the core
band, then `x ≥ exp(B^{1−η})/τ`, and the prime-counting upper bound gives
`∑_{x<p≤τx, p∈C} 1/p ≤ π(τx)/x ≪_τ 1/log x ≪ B^{−1+η}`."

`sum_inv_core_window_le`: for large `B`, every `1 ≤ τ ≤ 2`, every `x` and every set `P` of core
primes in `(x, τx]`, `∑_{p∈P} 1/p ≤ 6 / B^{1−η}`. The proof uses the Chebyshev window bound
`sum_inv_primes_window_le` (`∑_{x<p≤2x} 1/p ≤ 3/log x`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open GelfondSarnak.MorphicInputs Filter

/-- OAI, proof of Lemma 16.5: core primes in a window `(x, τx]` have reciprocal sum
`≤ 6 / B^{1−η}` for large `B`. -/
theorem sum_inv_core_window_le :
    ∀ᶠ B : ℝ in atTop, ∀ (x τ : ℝ), 1 ≤ τ → τ ≤ 2 → ∀ P : Finset ℕ,
      (∀ p ∈ P, p ∈ coreBand B ∧ x < p ∧ (p : ℝ) ≤ τ * x) →
      ∑ p ∈ P, (p : ℝ)⁻¹ ≤ 6 / B ^ (1 - oaiEta) := by
  have hη : 0 < 1 - oaiEta := by unfold oaiEta oaiEps; norm_num
  filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (4 : ℝ),
    eventually_gt_atTop (0 : ℝ)] with B hB4 hB0
  intro x τ hτ1 hτ2 P hP
  set y := B ^ (1 - oaiEta) with hy
  have hy0 : 0 < y := by linarith
  rcases P.eq_empty_or_nonempty with hPe | ⟨p₀, hp₀⟩
  · rw [hPe, Finset.sum_empty]; positivity
  obtain ⟨hp₀C, hxp₀, hp₀x⟩ := hP p₀ hp₀
  have hlogp₀ : y < Real.log p₀ := by
    simp only [coreBand, Finset.mem_filter] at hp₀C
    exact hp₀C.2.2.1
  have hp₀pos : (0 : ℝ) < p₀ := by
    have := (Finset.mem_filter.1 hp₀C).2.1.pos
    exact_mod_cast this
  -- `x ≥ p₀/2 > exp(y)/2`
  have hx2 : (p₀ : ℝ) ≤ 2 * x := by nlinarith
  have hexp : Real.exp y < p₀ := by
    rw [← Real.exp_log hp₀pos]; exact Real.exp_lt_exp.2 hlogp₀
  have hey : 2 * y ≤ Real.exp y := by
    have h1 := Real.add_one_le_exp y
    have h2 : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h3 := Real.add_one_le_exp (y / 2)
    nlinarith
  have hxlow : Real.exp y / 2 < x := by linarith
  have hx2' : 2 ≤ x := by nlinarith
  -- window bound
  have hwin := sum_inv_primes_window_le hx2' P fun p hp => by
    obtain ⟨hpC, hxp, hpx⟩ := hP p hp
    refine ⟨(Finset.mem_filter.1 hpC).2.1, hxp, ?_⟩
    nlinarith
  -- `log x ≥ y − log 2 ≥ y/2`
  have hlogx : y / 2 ≤ Real.log x := by
    have hx0 : 0 < x := by linarith
    have h1 : Real.log (Real.exp y / 2) ≤ Real.log x :=
      Real.log_le_log (by positivity) hxlow.le
    rw [Real.log_div (Real.exp_pos y).ne' (by norm_num), Real.log_exp] at h1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hlx0 : 0 < Real.log x := by linarith
  calc ∑ p ∈ P, (p : ℝ)⁻¹ ≤ 3 / Real.log x := hwin
    _ ≤ 3 / (y / 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogx
    _ = 6 / y := by field_simp; ring

end GelfondSarnak.Morphic
