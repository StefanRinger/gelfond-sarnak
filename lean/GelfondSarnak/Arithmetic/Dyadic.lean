import GelfondSarnak.Targets.Common
import Mathlib.Data.Nat.Log

/-! Finite dyadic partitions with explicit logarithmic block counts. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- The positive-integer dyadic block of level `k`. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- The finite list of dyadic levels needed up to a given integer. -/
def dyadicLevels (N : ℕ) : Finset ℕ := Finset.range (Nat.log 2 N + 1)

/-- A dyadic block truncated by the original positive summation range. -/
def dyadicSlice (N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k)

/-- The logarithmic index is exactly the dyadic block index. -/
theorem mem_dyadicBlock_iff (n k : ℕ) (hn : 0 < n) :
    n ∈ dyadicBlock k ↔ Nat.log 2 n = k := by
  rw [dyadicBlock, Finset.mem_Ico]
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, Nat.ne_of_gt hn⟩)).symm

/-- Every dyadic block consists of positive integers. -/
theorem dyadicBlock_positive (k n : ℕ) (hn : n ∈ dyadicBlock k) : 0 < n := by
  exact lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) k) (Finset.mem_Ico.mp hn).1

/-- The original range is retained as a separate cutoff inside each complete block. -/
theorem dyadicSlice_eq_filter (N k : ℕ) :
    dyadicSlice N k = (dyadicBlock k).filter (fun n => n ≤ N) := by
  ext n
  simp only [dyadicSlice, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hpos, hN⟩, hlog⟩
    exact ⟨(mem_dyadicBlock_iff n k (by omega)).mpr hlog, hN⟩
  · rintro ⟨hblock, hN⟩
    have hpos := dyadicBlock_positive k n hblock
    exact ⟨⟨by omega, hN⟩, (mem_dyadicBlock_iff n k hpos).mp hblock⟩

/-- Paper: a:weight-transfer.
The dyadic decomposition is an exact partition, including its endpoint cutoff. -/
theorem sum_dyadicSlices {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) =
      ∑ k ∈ dyadicLevels N, ∑ n ∈ dyadicSlice N k, f n := by
  symm
  apply Finset.sum_fiberwise_of_maps_to
  intro n hn
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (Finset.mem_Icc.mp hn).2))

/-- The same partition expressed using complete blocks and zero coefficients. -/
theorem sum_dyadicBlocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) =
      ∑ k ∈ dyadicLevels N, ∑ n ∈ dyadicBlock k, if n ≤ N then f n else 0 := by
  rw [sum_dyadicSlices]
  simp_rw [dyadicSlice_eq_filter, Finset.sum_filter]

/-- Paper: a:weight-transfer.
The exact number of blocks is bounded by an absolute logarithmic expression. -/
theorem dyadicLevels_card_le (N : ℕ) :
    (dyadicLevels N).card ≤ (2 : ℝ) * Real.log (N : ℝ) + 1 := by
  by_cases hn : N = 0
  · subst N
    simp [dyadicLevels]
  have hpow : ((2 : ℕ) ^ Nat.log 2 N : ℝ) ≤ (N : ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 hn
  have hlog := Real.log_le_log (by positivity : 0 < ((2 : ℕ) ^ Nat.log 2 N : ℝ)) hpow
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hindex : 0 ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left htwo hindex
  simp only [dyadicLevels, Finset.card_range, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- A block has the multiplicative endpoint form used in Type-II boxes. -/
theorem dyadicBlock_eq_Ico (k : ℕ) : dyadicBlock k = Finset.Ico (2 ^ k) (2 * 2 ^ k) := by
  simp [dyadicBlock, pow_succ, mul_comm]

/-- A high-support factor can occur only in blocks above half the cutoff. -/
theorem dyadic_lower_gt_half {U : ℝ} {k n : ℕ} (hn : n ∈ dyadicBlock k)
    (hU : U < (n : ℝ)) : U / 2 < ((2 ^ k : ℕ) : ℝ) := by
  rw [dyadicBlock_eq_Ico] at hn
  have hupper : (n : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Finset.mem_Ico.mp hn).2
  linarith

/-- The original product interval forces the precise scale range of a relevant box. -/
theorem dyadic_product_scales {X : ℝ} {k l m n : ℕ}
    (hm : m ∈ dyadicBlock k) (hn : n ∈ dyadicBlock l)
    (hproduct : X ≤ (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) < 2 * X) :
    X / 4 < ((2 ^ k : ℕ) : ℝ) * ((2 ^ l : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) * ((2 ^ l : ℕ) : ℝ) < 2 * X := by
  rw [dyadicBlock_eq_Ico] at hm hn
  have hfirst : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
  have hsecond : ((2 ^ l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hfirstupper : (m : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) :=
    by exact_mod_cast (Finset.mem_Ico.mp hm).2
  have hsecondupper : (n : ℝ) < 2 * ((2 ^ l : ℕ) : ℝ) :=
    by exact_mod_cast (Finset.mem_Ico.mp hn).2
  have hnpositive : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hsecond
  have hupper := mul_lt_mul hfirstupper hsecondupper.le hnpositive (by positivity)
  have hlower := mul_le_mul hfirst hsecond (by positivity) (Nat.cast_nonneg m)
  constructor <;> nlinarith [hproduct.1, hproduct.2]

end
end Arithmetic
end GelfondSarnak
