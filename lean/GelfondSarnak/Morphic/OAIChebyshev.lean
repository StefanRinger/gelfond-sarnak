import GelfondSarnak.Morphic.OAITree

/-!
# A Chebyshev bound for reciprocal primes in a dyadic window

OAI, proof of Lemma 16.5: "write the interval as `(x, τx]` ... the prime-counting upper bound
gives `∑_{x<p≤τx} 1/p ≤ π(τx)/x ≪ 1/log x`" (with `τ < 2`).

We prove the explicit form `∑_{x < p ≤ 2x} 1/p ≤ 3 / log x` for real `x ≥ 2`, for any finite set
of primes in the window. The product of these primes divides the primorial `⌊2x⌋#`, which is at
most `4 ^ ⌊2x⌋ ≤ 4 ^ (2x)`; since each prime exceeds `x`, the number `n` of primes satisfies
`x ^ n ≤ 4 ^ (2x)`, i.e. `n log x ≤ 4 x log 2 ≤ 3x`, and the sum is at most `n / x`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

/-- Chebyshev's bound in a dyadic window: `∑_{x < p ≤ 2x} 1/p ≤ 3/log x` for real `x ≥ 2`. -/
theorem sum_inv_primes_window_le {x : ℝ} (hx : 2 ≤ x) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x) :
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ 3 / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set N := ⌊2 * x⌋₊ with hN
  have hNx : (N : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  -- The product of the primes in `P` divides the primorial of `N`.
  have hsub : P ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, -, hp2⟩ := hP p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hp2), hpp⟩
  have hdvd : (∏ p ∈ P, p) ∣ primorial N := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hprodN : (∏ p ∈ P, p) ≤ 4 ^ N :=
    (Nat.le_of_dvd (primorial_pos N) hdvd).trans (primorial_le_four_pow N)
  have hprodR : (∏ p ∈ P, (p : ℝ)) ≤ (4 : ℝ) ^ N := by
    have h := (Nat.cast_le (α := ℝ)).2 hprodN
    rw [Nat.cast_prod, Nat.cast_pow] at h
    simpa using h
  -- Every prime exceeds `x`.
  have hpow : x ^ P.card ≤ ∏ p ∈ P, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hx0.le) (fun p hp => (hP p hp).2.1.le)
  have hlog : (P.card : ℝ) * Real.log x ≤ N * Real.log 4 := by
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hx0 _) (hpow.trans hprodR)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (P.card : ℝ) * Real.log x ≤ 3 * x := by
    rw [hlog4] at hlog
    nlinarith [mul_le_mul_of_nonneg_right hNx hlog2pos.le,
      mul_le_mul_of_nonneg_left hlog2.le hx0.le]
  -- Each reciprocal is at most `1/x`.
  have hsum : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ P.card * x⁻¹ := by
    have h : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ ∑ _p ∈ P, x⁻¹ :=
      Finset.sum_le_sum fun p hp => inv_anti₀ hx0 (hP p hp).2.1.le
    simpa using h
  calc ∑ p ∈ P, (p : ℝ)⁻¹ ≤ P.card * x⁻¹ := hsum
    _ ≤ 3 / Real.log x := by
      rw [le_div_iff₀ hlogx]
      calc (P.card : ℝ) * x⁻¹ * Real.log x = (P.card * Real.log x) * x⁻¹ := by ring
        _ ≤ (3 * x) * x⁻¹ := mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hx0.le)
        _ = 3 := by field_simp

end GelfondSarnak.Morphic
