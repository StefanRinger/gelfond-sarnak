import GelfondSarnak.Morphic.MinorPairSum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sieve part of (d:minor-short)

Paper, proof of Lemma d:short-projected, display (d:minor-short): "Integers with no such prime
divisor have limiting density `O((log H)^{-1/2})` by the Chinese remainder theorem and Mertens'
estimate." Here the sieving primes are those in `(4^{j₀}, 4^{j₁}]`. In place of Mertens' estimate
we use Chebyshev's bounds from Mathlib (`Chebyshev.theta_ge'`, `Chebyshev.theta_le_log4_mul_x`),
which give `∑_{4^j < p ≤ 4^{j+1}} 1/p ≥ 1/(8(j+1))` for `j ≥ 7`; the Chinese remainder theorem
enters through `Nat.Ico_filter_coprime_le`.

* `sum_primes_Ioc_pow`: splitting a prime sum over `(b^{k₀}, b^{k₁}]` into blocks;
* `inv_sum_block_ge`, `sum_inv_sieve_ge`: lower bound for `∑ 1/p`;
* `prod_one_sub_inv_le_exp`, `card_sieved_le`: the count of unsieved integers.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Finset

/-- Splitting a prime sum over `(b^{k₀}, b^{k₁}]` into the blocks `(b^k, b^{k+1}]`. -/
theorem sum_primes_Ioc_pow {M : Type*} [AddCommMonoid M] (F : ℕ → M) (b k₀ k₁ : ℕ)
    (hb : 1 ≤ b) (h : k₀ ≤ k₁) :
    ∑ p ∈ (Ioc (b ^ k₀) (b ^ k₁)).filter Nat.Prime, F p =
      ∑ k ∈ Ico k₀ k₁, ∑ p ∈ (Ioc (b ^ k) (b ^ (k + 1))).filter Nat.Prime, F p := by
  induction k₁, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, ← ih, sum_filter, sum_filter, sum_filter,
      ← sum_Ioc_consecutive _ (Nat.pow_le_pow_right hb hk)
        (Nat.pow_le_pow_right hb (Nat.le_succ k))]

theorem theta_nat (n : ℕ) :
    Chebyshev.theta n = ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Nat.floor_natCast]

theorem theta_block (j : ℕ) :
    Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) - Chebyshev.theta ((4 ^ j : ℕ) : ℝ) =
      ∑ p ∈ (Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, Real.log p := by
  rw [theta_nat, theta_nat, sum_filter, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le (4 ^ j))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))]
  ring

theorem two_pow_ge (j : ℕ) (hj : 7 ≤ j) : 8 * j + 9 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

/-- Chebyshev: `∑_{4^j < p ≤ 4^{j+1}} log p ≥ 4^j log 2` for `j ≥ 7`. -/
theorem theta_block_ge (j : ℕ) (hj : 7 ≤ j) :
    (4 : ℝ) ^ j * Real.log 2 ≤
      ∑ p ∈ (Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, Real.log p := by
  rw [← theta_block]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := (2 : ℝ) ^ j with hs
  have hs0 : 0 ≤ s := by positivity
  have h4 : (4 : ℝ) ^ j = s ^ 2 := by
    rw [hs, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hy : ((4 ^ j : ℕ) : ℝ) = s ^ 2 := by push_cast; exact h4
  have hy1 : ((4 ^ (j + 1) : ℕ) : ℝ) = 4 * s ^ 2 := by
    push_cast; rw [pow_succ, h4]; ring
  have hupper := Chebyshev.theta_le_log4_mul_x (x := ((4 ^ j : ℕ) : ℝ)) (by positivity)
  have hlower := Chebyshev.theta_ge' (x := ((4 ^ (j + 1) : ℕ) : ℝ))
    (by exact_mod_cast Nat.one_le_pow _ _ (by norm_num))
  set A := Chebyshev.theta ((4 ^ (j + 1) : ℕ) : ℝ) with hA
  set B := Chebyshev.theta ((4 ^ j : ℕ) : ℝ) with hB
  have hsq : Real.sqrt ((4 ^ (j + 1) : ℕ) : ℝ) = 2 * s := by
    rw [hy1, show 4 * s ^ 2 = (2 * s) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hlogx : Real.log ((4 ^ (j + 1) : ℕ) : ℝ) = 2 * ((j : ℝ) + 1) * Real.log 2 := by
    push_cast; rw [Real.log_pow, log_four]; push_cast; ring
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hlogx2 : Real.log (4 * s ^ 2 + 2) ≤ 2 * ((j : ℝ) + 2) * Real.log 2 := by
    have h1 : 4 * s ^ 2 + 2 ≤ (4 : ℝ) ^ (j + 2) := by
      rw [pow_add, h4]; nlinarith
    calc Real.log (4 * s ^ 2 + 2) ≤ Real.log ((4 : ℝ) ^ (j + 2)) :=
          Real.log_le_log (by positivity) h1
      _ = _ := by rw [Real.log_pow, log_four]; push_cast; ring
  rw [hsq, hlogx, hy1] at hlower
  rw [hy, log_four] at hupper
  have hs8 : 8 * (j : ℝ) + 9 ≤ s := by rw [hs]; exact_mod_cast two_pow_ge j hj
  have key : 2 * (j : ℝ) + 5 + 8 * ((j : ℝ) + 1) * s ≤ s ^ 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left key hl2.le
  rw [h4]
  nlinarith

/-- `∑_{4^j < p ≤ 4^{j+1}} 1/p ≥ 1/(8(j+1))` for `j ≥ 7`. -/
theorem inv_sum_block_ge (j : ℕ) (hj : 7 ≤ j) :
    1 / (8 * ((j : ℝ) + 1)) ≤
      ∑ p ∈ (Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 / (p : ℝ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := (4 : ℝ) ^ (j + 1) * (2 * ((j : ℝ) + 1) * Real.log 2) with hD
  have hD0 : 0 < D := by positivity
  have hterm : ∀ p ∈ (Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime,
      Real.log p / D ≤ 1 / (p : ℝ) := by
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hpx : (p : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by exact_mod_cast hp.1.2
    have hlogp : Real.log p ≤ 2 * ((j : ℝ) + 1) * Real.log 2 := by
      calc Real.log p ≤ Real.log ((4 : ℝ) ^ (j + 1)) := Real.log_le_log hp0 hpx
        _ = _ := by rw [Real.log_pow, log_four]; push_cast; ring
    rw [div_le_div_iff₀ hD0 hp0]
    calc Real.log p * p ≤ (2 * ((j : ℝ) + 1) * Real.log 2) * (4 : ℝ) ^ (j + 1) :=
          mul_le_mul hlogp hpx hp0.le (by positivity)
      _ = 1 * D := by rw [hD]; ring
  have hsum := sum_le_sum hterm
  rw [← sum_div] at hsum
  have hθ := theta_block_ge j hj
  calc 1 / (8 * ((j : ℝ) + 1)) = (4 : ℝ) ^ j * Real.log 2 / D := by
        rw [hD, pow_succ]; field_simp; ring
    _ ≤ (∑ p ∈ (Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, Real.log p) / D :=
        div_le_div_of_nonneg_right hθ hD0.le
    _ ≤ _ := hsum

/-- Harmonic sums: `∑_{j₀ ≤ j < j₁} 1/(j+1) ≥ log(j₁+1) − 1 − log j₀`. -/
theorem sum_Ico_inv_ge (j₀ j₁ : ℕ) (h : j₀ ≤ j₁) :
    Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀ ≤ ∑ j ∈ Ico j₀ j₁, 1 / ((j : ℝ) + 1) := by
  have h1 := log_add_one_le_harmonic j₁
  have h2 := harmonic_le_one_add_log j₀
  have hsplit : ((harmonic j₁ : ℚ) : ℝ) =
      (harmonic j₀ : ℝ) + ∑ j ∈ Ico j₀ j₁, 1 / ((j : ℝ) + 1) := by
    simp only [harmonic, one_div]
    push_cast
    rw [← sum_range_add_sum_Ico _ h]
  push_cast at h1
  linarith

/-- Lower bound for the reciprocal sum of the sieving primes `(4^{j₀}, 4^{j₁}]`. -/
theorem sum_inv_sieve_ge (j₀ j₁ : ℕ) (h7 : 7 ≤ j₀) (h : j₀ ≤ j₁) :
    (Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀) / 8 ≤
      ∑ p ∈ (Ioc (4 ^ j₀) (4 ^ j₁)).filter Nat.Prime, (1 / (p : ℝ)) := by
  rw [sum_primes_Ioc_pow _ 4 j₀ j₁ (by norm_num) h]
  have hb : ∀ j ∈ Ico j₀ j₁, 1 / 8 * (1 / ((j : ℝ) + 1)) ≤
      ∑ p ∈ (Ioc (4 ^ j) (4 ^ (j + 1))).filter Nat.Prime, (1 / (p : ℝ)) := by
    intro j hj
    have := inv_sum_block_ge j (by have := (mem_Ico.mp hj).1; omega)
    calc 1 / 8 * (1 / ((j : ℝ) + 1)) = 1 / (8 * ((j : ℝ) + 1)) := by
          rw [one_div_mul_one_div]
      _ ≤ _ := this
  have hh := sum_Ico_inv_ge j₀ j₁ h
  calc (Real.log ((j₁ : ℝ) + 1) - 1 - Real.log j₀) / 8 ≤
        1 / 8 * ∑ j ∈ Ico j₀ j₁, 1 / ((j : ℝ) + 1) := by linarith
    _ = ∑ j ∈ Ico j₀ j₁, 1 / 8 * (1 / ((j : ℝ) + 1)) := by rw [mul_sum]
    _ ≤ _ := sum_le_sum hb

theorem prod_one_sub_inv_le_exp (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ s, 1 / (p : ℝ)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hs p hp
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    linarith
  · intro p _
    have := Real.add_one_le_exp (-(1 / (p : ℝ)))
    linarith

/-- The Chinese remainder theorem: the integers in `[1, Y]` without prime factor in `s` number at
most `Y ∏_{p ∈ s} (1 − 1/p) + ∏_{p ∈ s} p`. -/
theorem card_sieved_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (Y : ℕ) :
    (((Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)).card : ℝ) ≤
      Y * ∏ p ∈ s, (1 - 1 / (p : ℝ)) + ∏ p ∈ s, (p : ℝ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ∏ p ∈ s, p := ⟨_, rfl⟩
  have hQ0 : Q ≠ 0 := by
    rw [hQ]; exact prod_ne_zero_iff.mpr (fun p hp => (hs p hp).ne_zero)
  have hsub : (Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n) ⊆
      (Ico 1 (1 + Y)).filter (fun x => Q.Coprime x) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [mem_filter, mem_Ico]
    refine ⟨⟨hn.1.1, by omega⟩, ?_⟩
    rw [hQ, Nat.coprime_prod_left_iff]
    intro p hp
    exact (Nat.Prime.coprime_iff_not_dvd (hs p hp)).mpr (hn.2 p hp)
  have hcard := (card_le_card hsub).trans (Nat.Ico_filter_coprime_le 1 Y hQ0)
  have hpf : Q.primeFactors = s := by rw [hQ]; exact Nat.primeFactors_prod hs
  have htot : (Nat.totient Q : ℝ) = Q * ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors Q
    rw [hpf] at h
    have h' := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at h'
    simpa [one_div] using h'
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  have hc : (((Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)).card : ℝ) ≤
      (Nat.totient Q : ℝ) * (((Y / Q : ℕ) : ℝ) + 1) := by exact_mod_cast hcard
  have hdiv : ((Y / Q : ℕ) : ℝ) ≤ (Y : ℝ) / Q := Nat.cast_div_le
  have hφQ : (Nat.totient Q : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hQs : ∏ p ∈ s, (p : ℝ) = Q := by rw [hQ]; push_cast; rfl
  rw [hQs]
  set R := ∏ p ∈ s, (1 - 1 / (p : ℝ)) with hR
  calc (((Icc 1 Y).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)).card : ℝ)
      ≤ (Nat.totient Q : ℝ) * (((Y / Q : ℕ) : ℝ) + 1) := hc
    _ ≤ (Nat.totient Q : ℝ) * ((Y : ℝ) / Q + 1) := by gcongr
    _ = (Nat.totient Q : ℝ) * ((Y : ℝ) / Q) + Nat.totient Q := by ring
    _ = Y * R + Nat.totient Q := by congr 1; rw [htot]; field_simp
    _ ≤ Y * R + Q := by linarith

end

end GelfondSarnak.Morphic
