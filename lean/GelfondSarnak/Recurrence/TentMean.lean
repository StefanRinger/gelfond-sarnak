module

public import GelfondSarnak.Recurrence.Counting

@[expose] public section

/-! # The exact normalized tent lower bound from short returns -/

set_option autoImplicit false

noncomputable section

open Finset
open scoped BigOperators

namespace GelfondSarnak.Recurrence

/-- Paper: a:weyl-inverse. Integer truncation loses at most a factor two. -/
theorem nat_div_half_bound {M N : ℕ} (hM : 0 < M) (hNM : M ≤ N) :
    N ≤ 2 * (N / M) * M := by
  have hq : 1 ≤ N / M := (Nat.one_le_div_iff hM).mpr hNM
  have hrem := Nat.mod_lt N hM
  have hsplit := Nat.mod_add_div N M
  have hmul := Nat.mul_le_mul_right M hq
  nlinarith

/-- Paper: a:weyl-inverse. Short simultaneous returns imply the exact
normalized lower bound for products of the actual periodic tents. -/
theorem periodicTent_mean_lower {m k M N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hM : 0 < M) (hNM : M ≤ N) (α : Fin m → ℝ)
    (hreturn : ∀ β : Fin m → ℝ, ∃ z : ℕ, 1 ≤ z ∧ z ≤ M ∧
      ∀ i, circleNorm (β i * (z : ℝ) ^ k) ≤ ρ / 2) :
    (1 / 2 : ℝ) ^ m / (2 * (M : ℝ) ^ 2) ≤
      (∑ l ∈ Finset.Icc 1 N, ∏ i, periodicTent ρ (α i * (l : ℝ) ^ k)) / N := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hM hNM)
  have hsum := periodicTent_sum_lower hρ α hreturn (N := N)
  have hN : (N : ℝ) ≤ 2 * (N / M : ℕ) * M := by
    exact_mod_cast nat_div_half_bound hM hNM
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * (M : ℝ) ^ 2) hNr).mpr
  have hN' := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)
  have hsum' := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * M)
  nlinarith

/-- Paper: a:weyl-inverse. Replacing the integer return bound by its
power scale gives exactly `2^(-m-1) U^(-2R)`. -/
theorem periodicTent_mean_power_lower {m k M N R : ℕ} {U : ℝ} (hU : 0 < U)
    (hM : 0 < M) (hNM : M ≤ N) (hMU : (M : ℝ) ≤ U ^ R) (α : Fin m → ℝ)
    (hreturn : ∀ β : Fin m → ℝ, ∃ z : ℕ, 1 ≤ z ∧ z ≤ M ∧
      ∀ i, circleNorm (β i * (z : ℝ) ^ k) ≤ 1 / (2 * U)) :
    (1 / 2 : ℝ) ^ (m + 1) / U ^ (2 * R) ≤
      (∑ l ∈ Finset.Icc 1 N, ∏ i, periodicTent (1 / U) (α i * (l : ℝ) ^ k)) / N := by
  have hr : 0 < 1 / U := by positivity
  have hreturn' : ∀ β : Fin m → ℝ, ∃ z : ℕ, 1 ≤ z ∧ z ≤ M ∧
      ∀ i, circleNorm (β i * (z : ℝ) ^ k) ≤ (1 / U) / 2 := by
    simpa only [div_div, mul_comm U (2 : ℝ)] using hreturn
  apply le_trans _ (periodicTent_mean_lower hr hM hNM α hreturn')
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : (M : ℝ) ^ 2 ≤ (U ^ R) ^ 2 := pow_le_pow_left₀ hMr.le hMU 2
  calc
    (1 / 2 : ℝ) ^ (m + 1) / U ^ (2 * R) =
        (1 / 2 : ℝ) ^ m / (2 * (U ^ R) ^ 2) := by
      rw [pow_succ, ← pow_mul, Nat.mul_comm R 2]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by norm_num))

end GelfondSarnak.Recurrence
