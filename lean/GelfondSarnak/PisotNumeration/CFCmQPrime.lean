import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary prime bounds for the prime-pair transfer

Paper, Lemma `a:glob-prime-bounds` (Elementary prime bounds), in the form used by the proof of
Lemma `ccost:pair-transfer`: Chebyshev's bound `ψ(x) ≪ x` (Mathlib), discrete partial summation,
and the resulting estimates

* `cfcmq_vonMangoldt_div_le`: `∑_{k < d ≤ N} Λ(d)/d ≤ K (1 + log((N+1)/(k+1)))`, `K = log 4 + 4`;
* `cfcmq_nonprime_div_le`: `∑_{k < d ≤ N, d not prime} Λ(d)/d ≤ 2 log N (N^{-1/2} + 2 k^{-1/2})`
  (from `ψ − θ ≤ 2 √x log x`, Mathlib);
* `cfcmq_inv_sq_le`: `∑_{k < d ≤ N} d^{-2} ≤ 2/(k+1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset Real ArithmeticFunction

/-- Discrete partial summation: with `S(j) = ∑_{k<d≤j} a d`,
`∑_{k<d≤N} a d / d = S(N)/(N+1) + ∑_{k<j≤N} S(j)/(j(j+1))`. -/
theorem cfcmq_abel_eq (a : ℕ → ℝ) (k N : ℕ) (hkN : k ≤ N) :
    ∑ d ∈ Ioc k N, a d / d = (∑ d ∈ Ioc k N, a d) / ((N : ℝ) + 1) +
      ∑ j ∈ Ioc k N, (∑ d ∈ Ioc k j, a d) / ((j : ℝ) * ((j : ℝ) + 1)) := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
    rw [Finset.sum_Ioc_succ_top hkN, Finset.sum_Ioc_succ_top hkN,
      Finset.sum_Ioc_succ_top hkN, ih, Finset.sum_Ioc_succ_top hkN]
    push_cast
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 1 + 1 := by positivity
    field_simp
    ring

/-- Partial summation as an inequality: for `a ≥ 0` with `∑_{0<d≤j} a d ≤ g j`,
`∑_{k<d≤N} a d / d ≤ g(N)/(N+1) + ∑_{k<j≤N} g(j)/(j(j+1))`. -/
theorem cfcmq_abel_le (a g : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) (hg : ∀ j, ∑ d ∈ Ioc 0 j, a d ≤ g j)
    (k N : ℕ) (hkN : k ≤ N) :
    ∑ d ∈ Ioc k N, a d / d ≤ g N / ((N : ℝ) + 1) +
      ∑ j ∈ Ioc k N, g j / ((j : ℝ) * ((j : ℝ) + 1)) := by
  rw [cfcmq_abel_eq a k N hkN]
  have hS : ∀ j, ∑ d ∈ Ioc k j, a d ≤ g j := fun j =>
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le k))
      (fun d _ _ => ha d)).trans (hg j)
  refine add_le_add (div_le_div_of_nonneg_right (hS N) (by positivity)) ?_
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right (hS j) (by positivity)

/-- `∑_{k<j≤N} 1/(j+1) ≤ log((N+1)/(k+1))`. -/
theorem cfcmq_sum_inv_succ_le (k N : ℕ) (hkN : k ≤ N) :
    ∑ j ∈ Ioc k N, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (((N : ℝ) + 1) / ((k : ℝ) + 1)) := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
    rw [Finset.sum_Ioc_succ_top hkN]
    push_cast
    have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsplit : Real.log (((N : ℝ) + 1 + 1) / ((k : ℝ) + 1)) =
        Real.log (((N : ℝ) + 1) / ((k : ℝ) + 1)) + Real.log (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    rw [hsplit]
    have hstep : (1 : ℝ) / ((N : ℝ) + 1 + 1) ≤ Real.log (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1)) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) by
        positivity)
      have heq : 1 - (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1))⁻¹ = 1 / ((N : ℝ) + 1 + 1) := by
        field_simp; ring
      linarith
    linarith

/-- `1/((N+1)√(N+1)) ≤ 2/√N − 2/√(N+1)` for `N ≥ 1`. -/
theorem cfcmq_inv_sqrt_step {N : ℝ} (hN : 1 ≤ N) :
    1 / ((N + 1) * √(N + 1)) ≤ 2 / √N - 2 / √(N + 1) := by
  set t := √N with ht
  set s := √(N + 1) with hs
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have htt : t * t = N := Real.mul_self_sqrt (by linarith)
  have hss : s * s = N + 1 := Real.mul_self_sqrt (by linarith)
  have hts : t ≤ s := Real.sqrt_le_sqrt (by linarith)
  have h : (s - t) * (s + t) = 1 := by nlinarith [hss, htt]
  have key : t * (s + t) ≤ 2 * s ^ 2 := by nlinarith
  have h2 : t ≤ 2 * s ^ 2 * (s - t) := by
    have hpos : 0 < s + t := by linarith
    have : t * (s + t) ≤ 2 * s ^ 2 * (s - t) * (s + t) := by
      calc t * (s + t) ≤ 2 * s ^ 2 := key
        _ = 2 * s ^ 2 * ((s - t) * (s + t)) := by rw [h, mul_one]
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hpos
  rw [← hss]
  rw [div_sub_div _ _ ht0.ne' hs0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h2 hs0.le]

/-- `∑_{k<j≤N} 1/(j√j) ≤ 2/√k` for `k ≥ 1`. -/
theorem cfcmq_sum_inv_sqrt_le (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ j ∈ Ioc k N, (1 : ℝ) / ((j : ℝ) * √(j : ℝ)) ≤ 2 / √(k : ℝ) - 2 / √(N : ℝ) := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
    rw [Finset.sum_Ioc_succ_top hkN]
    push_cast
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hk.trans hkN
    have := cfcmq_inv_sqrt_step hN
    linarith

/-- The constant of Chebyshev's bound in Mathlib, `ψ(x) ≤ (log 4 + 4) x`. -/
def cfcmqK : ℝ := Real.log 4 + 4

theorem cfcmqK_pos : 0 < cfcmqK := by
  unfold cfcmqK; have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith

theorem cfcmqK_le : cfcmqK ≤ 11 / 2 := by
  unfold cfcmqK
  have h4 : Real.log 4 < 3 / 2 := by
    have h2 := Real.log_two_lt_d9
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith
  linarith

/-- `∑_{0<d≤j} Λ(d) = ψ(j)`. -/
theorem cfcmq_sum_vonMangoldt_eq_psi (j : ℕ) :
    ∑ d ∈ Ioc 0 j, Λ d = Chebyshev.psi (j : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]

/-- Paper, `a:glob-prime-bounds` (Mertens-type upper bound):
`∑_{k<d≤N} Λ(d)/d ≤ K (1 + log((N+1)/(k+1)))`. -/
theorem cfcmq_vonMangoldt_div_le (k N : ℕ) (hkN : k ≤ N) :
    ∑ d ∈ Ioc k N, Λ d / d ≤ cfcmqK * (1 + Real.log (((N : ℝ) + 1) / ((k : ℝ) + 1))) := by
  have hab := cfcmq_abel_le (fun d => Λ d) (fun j => cfcmqK * j) (fun d => vonMangoldt_nonneg)
    (fun j => by
      rw [cfcmq_sum_vonMangoldt_eq_psi]
      exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg j)) k N hkN
  refine hab.trans ?_
  have hK := cfcmqK_pos
  have h1 : cfcmqK * (N : ℝ) / ((N : ℝ) + 1) ≤ cfcmqK := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : ∑ j ∈ Ioc k N, cfcmqK * (j : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) =
      cfcmqK * ∑ j ∈ Ioc k N, (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : (0 : ℝ) < j := by
      have := (mem_Ioc.mp hj).1; exact_mod_cast (show 0 < j by omega)
    field_simp
  rw [h2]
  have h3 := cfcmq_sum_inv_succ_le k N hkN
  nlinarith

/-- `ψ − θ` in the form used below: `∑_{0<d≤j, d not prime} Λ(d) ≤ 2 √j log j`. -/
theorem cfcmq_nonprime_partial_le (j : ℕ) :
    ∑ d ∈ Ioc 0 j, (if d.Prime then 0 else Λ d) ≤ 2 * √(j : ℝ) * Real.log j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj
  · subst h0; simp
  have heq : ∑ d ∈ Ioc 0 j, (if d.Prime then 0 else Λ d) =
      Chebyshev.psi (j : ℝ) - Chebyshev.theta (j : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> simp_all
  rw [heq]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hj)

/-- Paper, `a:glob-prime-bounds` (the prime powers):
`∑_{k<d≤N, d not prime} Λ(d)/d ≤ 2 log N (1/√N + 2/√k)` for `1 ≤ k ≤ N`. -/
theorem cfcmq_nonprime_div_le (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ d ∈ Ioc k N, (if d.Prime then 0 else Λ d) / d ≤
      2 * Real.log N * (1 / √(N : ℝ) + 2 / √(k : ℝ)) := by
  have hab := cfcmq_abel_le (fun d => if d.Prime then 0 else Λ d)
    (fun j => 2 * √(j : ℝ) * Real.log j)
    (fun d => by split_ifs; exacts [le_rfl, vonMangoldt_nonneg])
    cfcmq_nonprime_partial_le k N hkN
  refine hab.trans ?_
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hk.trans hkN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hsNN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
  -- the boundary term
  have hb : 2 * √(N : ℝ) * Real.log N / ((N : ℝ) + 1) ≤ 2 * Real.log N * (1 / √(N : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * Real.log N * (1 / √(N : ℝ)) * ((N : ℝ) + 1) =
        2 * Real.log N * (√(N : ℝ) + 1 / √(N : ℝ)) := by
      field_simp; rw [Real.sq_sqrt hN0.le]
    rw [this]
    have : 0 ≤ 1 / √(N : ℝ) := by positivity
    nlinarith
  -- the sum
  have hs : ∑ j ∈ Ioc k N, 2 * √(j : ℝ) * Real.log j / ((j : ℝ) * ((j : ℝ) + 1)) ≤
      2 * Real.log N * ∑ j ∈ Ioc k N, (1 : ℝ) / ((j : ℝ) * √(j : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ j := by
      have := (mem_Ioc.mp hj).1; exact_mod_cast (show 1 ≤ j by omega)
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hj).2
    have hj0 : (0 : ℝ) < j := by linarith
    have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hj0
    have hsjj : √(j : ℝ) * √(j : ℝ) = j := Real.mul_self_sqrt hj0.le
    have hlogj : Real.log j ≤ Real.log N := Real.log_le_log hj0 hjN
    have hlj0 : 0 ≤ Real.log j := Real.log_nonneg hj1
    rw [div_le_iff₀ (by positivity)]
    have : 2 * Real.log N * (1 / ((j : ℝ) * √(j : ℝ))) * ((j : ℝ) * ((j : ℝ) + 1)) =
        2 * Real.log N * (((j : ℝ) + 1) / √(j : ℝ)) := by
      field_simp
    rw [this]
    have h1 : √(j : ℝ) ≤ ((j : ℝ) + 1) / √(j : ℝ) := by
      rw [le_div_iff₀ hsj, hsjj]; linarith
    have h2 : 0 ≤ √(j : ℝ) := hsj.le
    nlinarith [mul_le_mul hlogj h1 h2 hlogN]
  have hsq := cfcmq_sum_inv_sqrt_le k N hk hkN
  have hsN' : 0 ≤ 2 / √(N : ℝ) := by positivity
  have hfin : 2 * Real.log N * ∑ j ∈ Ioc k N, (1 : ℝ) / ((j : ℝ) * √(j : ℝ)) ≤
      2 * Real.log N * (2 / √(k : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ ≤ 2 * Real.log N * (1 / √(N : ℝ)) + 2 * Real.log N * (2 / √(k : ℝ)) :=
        add_le_add hb (hs.trans hfin)
    _ = _ := by ring

/-- `∑_{k<d≤N} d^{-2} ≤ 2/(k+1)`. -/
theorem cfcmq_inv_sq_le (k N : ℕ) :
    ∑ d ∈ Ioc k N, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 / ((k : ℝ) + 1) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) k (N + 1)
  have hset : Ioc k N = Ioo k (N + 1) := by
    ext d; simp only [mem_Ioc, mem_Ioo]; omega
  rw [hset]
  simpa [one_div] using h

end GelfondSarnak.PisotNumeration
