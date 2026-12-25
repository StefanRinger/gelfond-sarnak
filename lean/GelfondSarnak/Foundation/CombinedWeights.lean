module

public import GelfondSarnak.Foundation.MultiplicativeBases
public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Exact digit weights for multiplicatively dependent bases

Missing exponents are represented by frequency zero. The definition is total
on natural numbers; only the common radix alphabet is used by digit sums.
At the common radix its value already equals its value at one, as required
by the endpoint convention in the carry defect.
-/

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace GelfondSarnak

/-- Paper: b:mb-class. The exact combined weight in the radix `u ^ L`. -/
def combinedWeight (u L : ℕ) (θ : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ k ∈ L.divisors, θ k * (digitSum (u ^ k) v : ℝ)

/-- Paper: b:mb-class. The combined weight is normalized at zero. -/
@[simp] theorem combinedWeight_zero (u L : ℕ) (θ : ℕ → ℝ) :
    combinedWeight u L θ 0 = 0 := by
  simp [combinedWeight]

/-- Paper: b:mb-blockidentity. Grouping by any positive divisible exponent. -/
theorem digitSum_group_divisor {u L k : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (hk : k ∈ L.divisors) (n : ℕ) :
    (digitSum (u ^ k) n : ℝ) =
      weightedDigitSum (u ^ L) (fun d => (digitSum (u ^ k) d : ℝ)) n := by
  have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
  have hkL : k ∣ L := (Nat.mem_divisors.mp hk).1
  have hquot : 1 ≤ L / k := Nat.one_le_div_iff (by omega) |>.2 (Nat.le_of_dvd hL hkL)
  have hexp : (u ^ k) ^ (L / k) = u ^ L := by
    rw [← pow_mul, Nat.mul_div_cancel' hkL]
  simpa only [hexp] using
    digitSum_group_blocks (hu.trans (Nat.le_pow hkpos)) hquot n

/-- Paper: b:mb-blockidentity. Exact equality before taking characters. -/
theorem weightedDigitSum_combinedWeight {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) (n : ℕ) :
    weightedDigitSum (u ^ L) (combinedWeight u L θ) n =
      ∑ k ∈ L.divisors, θ k * (digitSum (u ^ k) n : ℝ) := by
  unfold combinedWeight
  rw [weightedDigitSum_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [weightedDigitSum_mul, ← digitSum_group_divisor hu hL hk]

/-- Paper: b:mb-blockidentity. Exact product of the original characters. -/
theorem combined_digitCharacter {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) (n : ℕ) :
    (∏ k ∈ L.divisors, e (θ k * (digitSum (u ^ k) n : ℝ))) =
      digitCharacter (u ^ L) (combinedWeight u L θ) n := by
  rw [digitCharacter, weightedDigitSum_combinedWeight hu hL, e_sum]

/-- Paper: b:mb-class. The common-radix endpoint has the prescribed value. -/
theorem combinedWeight_at_radix {u L : ℕ} (hu : 2 ≤ u) (hL : 0 < L)
    (θ : ℕ → ℝ) : combinedWeight u L θ (u ^ L) = combinedWeight u L θ 1 := by
  unfold combinedWeight
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
  have hkL : k ∣ L := (Nat.mem_divisors.mp hk).1
  rw [digitSum_pow_power_base hu hkpos, Nat.mod_eq_zero_of_dvd hkL, pow_zero]
  rw [digitSum_of_lt (u ^ k) 1 (by have := hu.trans (Nat.le_pow hkpos); omega)]

/-- Paper: b:mb-divisoridentity. The residue just below a positive multiple. -/
theorem pred_mod_of_dvd {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hkh : k ∣ h) :
    (h - 1) % k = k - 1 := by
  have hr := Nat.mod_lt (h - 1) hk
  have hstep : ((h - 1) % k + 1) % k = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hh, Nat.mod_eq_zero_of_dvd hkh]
  have hle : (h - 1) % k + 1 ≤ k := by omega
  by_contra heq
  have hlt : (h - 1) % k + 1 < k := by omega
  rw [Nat.mod_eq_of_lt hlt] at hstep
  omega

/-- Paper: b:mb-divisoridentity. The residue increments when there is no wrap. -/
theorem mod_eq_pred_mod_add_one {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hkh : ¬k ∣ h) :
    h % k = (h - 1) % k + 1 := by
  have hr := Nat.mod_lt (h - 1) hk
  have hstep : h % k = ((h - 1) % k + 1) % k := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hh]
  have hlt : (h - 1) % k + 1 < k := by
    by_contra hlt
    have heq : (h - 1) % k + 1 = k := by omega
    apply hkh
    exact Nat.dvd_of_mod_eq_zero (by rw [hstep, heq, Nat.mod_self])
  simpa only [Nat.mod_eq_of_lt hlt] using hstep

/-- Paper: b:mb-divisoridentity. One original base contributes exactly at divisors. -/
theorem digitSum_power_difference {u h k : ℕ} (hu : 2 ≤ u) (hh : 0 < h) (hk : 0 < k) :
    (digitSum (u ^ k) (u ^ h) : ℝ) -
        (u : ℝ) * (digitSum (u ^ k) (u ^ (h - 1)) : ℝ) =
      if k ∣ h then 1 - (u : ℝ) ^ k else 0 := by
  rw [digitSum_pow_power_base hu hk, digitSum_pow_power_base hu hk]
  push_cast
  by_cases hkh : k ∣ h
  · rw [if_pos hkh, Nat.mod_eq_zero_of_dvd hkh, pred_mod_of_dvd hh hk hkh, pow_zero]
    have hp : (u : ℝ) ^ k = (u : ℝ) ^ (k - 1) * u := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    rw [hp]
    ring
  · rw [if_neg hkh, mod_eq_pred_mod_add_one hh hk hkh, pow_succ]
    ring

/-- Paper: b:mb-divisoridentity. The exact triangular divisor identity. -/
theorem combinedWeight_divisor_identity {u L h : ℕ} (hu : 2 ≤ u) (hh : 0 < h)
    (θ : ℕ → ℝ) :
    combinedWeight u L θ (u ^ h) - (u : ℝ) * combinedWeight u L θ (u ^ (h - 1)) =
      ∑ k ∈ L.divisors with k ∣ h, (1 - (u : ℝ) ^ k) * θ k := by
  unfold combinedWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hdiff := digitSum_power_difference hu hh (Nat.pos_of_mem_divisors hk)
  by_cases hkh : k ∣ h
  · simp only [hkh, if_true] at hdiff ⊢
    have hscaled := congrArg (fun x : ℝ => θ k * x) hdiff
    nlinarith only [hscaled]
  · simp only [hkh, if_false] at hdiff ⊢
    have hscaled := congrArg (fun x : ℝ => θ k * x) hdiff
    nlinarith only [hscaled]

end GelfondSarnak
