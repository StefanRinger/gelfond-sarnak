import GelfondSarnak.Arithmetic.Dyadic
import Mathlib.Algebra.Field.GeomSum

/-! # Geometric bounds for the original dyadic scales

The dyadic sum is geometric, including at zero digital defect. One fixed
constant works for every exponent between three quarters and one. A second
bound controls all small scales by their real cutoff. Neither introduces
the number of dyadic levels as a logarithmic loss.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Arithmetic

/-- A fixed positive geometric constant for the full exponent interval. -/
def polynomialDyadicConstant : ℝ :=
  2 / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1)

/-- Paper: b:digital-estimate, a:weight-transfer.
The uniform geometric constant is positive. -/
theorem polynomialDyadicConstant_pos : 0 < polynomialDyadicConstant := by
  unfold polynomialDyadicConstant
  exact div_pos (by norm_num)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num)))

/-- Paper: b:digital-estimate, a:weight-transfer.
Every positive exponent has the genuine geometric dyadic bound; the
number of original dyadic blocks does not appear as a separate factor. -/
theorem dyadic_power_sum_le (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : 0 < s) :
    (∑ k ∈ dyadicLevels N, ((2 : ℝ) ^ k) ^ s) ≤
      ((2 : ℝ) ^ s / ((2 : ℝ) ^ s - 1)) * (N : ℝ) ^ s := by
  let ratio : ℝ := (2 : ℝ) ^ s
  have hratio : 1 < ratio := Real.one_lt_rpow (by norm_num) hs
  have hratioPositive : 0 < ratio := zero_lt_one.trans hratio
  have hdenominator : 0 < ratio - 1 := sub_pos.mpr hratio
  have hterm (k : ℕ) : ((2 : ℝ) ^ k) ^ s = ratio ^ k := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (k : ℝ) s,
      Real.rpow_mul_natCast (by norm_num)]
  have hpowLog : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt (show 0 < N from hN))
  have hlast : ratio ^ (Nat.log 2 N + 1) ≤ ratio * (N : ℝ) ^ s := by
    rw [pow_succ, ← hterm (Nat.log 2 N)]
    calc
      _ ≤ (N : ℝ) ^ s * ratio := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hpowLog hs.le) hratioPositive.le
      _ = _ := mul_comm _ _
  simp_rw [hterm]
  change (∑ k ∈ Finset.range (Nat.log 2 N + 1), ratio ^ k) ≤
    ratio / (ratio - 1) * (N : ℝ) ^ s
  rw [geom_sum_eq hratio.ne' (Nat.log 2 N + 1)]
  calc
    _ ≤ ratio ^ (Nat.log 2 N + 1) / (ratio - 1) :=
      div_le_div_of_nonneg_right (by linarith) hdenominator.le
    _ ≤ (ratio * (N : ℝ) ^ s) / (ratio - 1) :=
      div_le_div_of_nonneg_right hlast hdenominator.le
    _ = _ := by ring

/-- Paper: b:digital-estimate, a:weight-transfer,
b:glob-coefficient-uniformity. A single fixed constant controls the
original dyadic sum for every exponent between three quarters and one,
including the unit-weight endpoint with zero digital defect. -/
theorem dyadic_power_sum_uniform (N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hs : 3 / 4 ≤ s) (hs1 : s ≤ 1) :
    (∑ k ∈ dyadicLevels N, ((2 : ℝ) ^ k) ^ s) ≤
      polynomialDyadicConstant * (N : ℝ) ^ s := by
  have hsPositive : 0 < s := by linarith
  have hlower : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hratioLower : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have hratioUpper : (2 : ℝ) ^ s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
  have hdenominator : 0 < (2 : ℝ) ^ s - 1 :=
    hlower.trans_le (sub_le_sub_right hratioLower 1)
  have hconstant : (2 : ℝ) ^ s / ((2 : ℝ) ^ s - 1) ≤
      polynomialDyadicConstant := by
    calc
      _ ≤ 2 / ((2 : ℝ) ^ s - 1) :=
        div_le_div_of_nonneg_right hratioUpper hdenominator.le
      _ ≤ 2 / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) hlower
          (sub_le_sub_right hratioLower 1)
  exact (dyadic_power_sum_le N hN s hsPositive).trans
    (mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg (Nat.cast_nonneg N) s))

/-- Paper: b:digital-estimate, b:glob-coefficient-uniformity.
All original dyadic scales below a real cutoff have total length bounded
by the same fixed constant times that cutoff, independently of N. -/
theorem dyadic_small_scale_sum_le (N : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    (∑ k ∈ (dyadicLevels N).filter (fun k => (2 : ℝ) ^ k < R), (2 : ℝ) ^ k) ≤
      polynomialDyadicConstant * R := by
  let cutoff : ℕ := ⌊R⌋₊
  have hcutoff : 1 ≤ cutoff := Nat.le_floor (by simpa only [Nat.cast_one] using hR)
  have hsubset : (dyadicLevels N).filter (fun k => (2 : ℝ) ^ k < R) ⊆
      dyadicLevels cutoff := by
    intro k hk
    have hscale : (2 : ℝ) ^ k < R := (Finset.mem_filter.mp hk).2
    have hnat : (2 : ℕ) ^ k ≤ cutoff := by
      apply Nat.le_floor
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hscale.le
    have hpositive : 0 < (2 : ℕ) ^ k := by positivity
    have hblock : (2 : ℕ) ^ k ∈ dyadicBlock k := by
      apply Finset.mem_Ico.mpr
      refine ⟨le_rfl, ?_⟩
      rw [pow_succ]
      omega
    have hlog : Nat.log 2 ((2 : ℕ) ^ k) = k :=
      (mem_dyadicBlock_iff _ k hpositive).mp hblock
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    rw [← hlog]
    exact Nat.log_mono_right hnat
  have hgeometric := dyadic_power_sum_uniform cutoff hcutoff 1 (by norm_num) le_rfl
  simp only [Real.rpow_one] at hgeometric
  calc
    _ ≤ ∑ k ∈ dyadicLevels cutoff, (2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ ≤ polynomialDyadicConstant * (cutoff : ℝ) := hgeometric
    _ ≤ polynomialDyadicConstant * R :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hR))
        polynomialDyadicConstant_pos.le

end GelfondSarnak.Transfer
