import GelfondSarnak.Transfer.PolynomialDyadicBounds
import GelfondSarnak.Transfer.PolynomialDyadicBookkeeping

/-! # Summing large-block savings with uniform small-block bounds

The geometric series has a fixed positive exponent margin. The small
blocks contribute only their total original scale. No logarithmic block
count or frequency-dependent constant is used.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: a:weight-transfer. Every original dyadic scale
occurring before the global cutoff lies between one and that cutoff. -/
theorem dyadic_scale_bounds (N : ℕ) (hN : 1 ≤ N) (k : ℕ) (hk : k ∈ dyadicLevels N) :
    1 ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ (N : ℝ) := by
  have hkLe : k ≤ Nat.log 2 N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine ⟨one_le_pow₀ (by norm_num), ?_⟩
  calc
    _ ≤ (2 : ℝ) ^ Nat.log 2 N := pow_le_pow_right₀ (by norm_num) hkLe
    _ ≤ _ := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)

/-- Paper: b:glob-coefficient-uniformity, b:glob-frequency-bookkeeping.
Uniform original dyadic savings above the square-root scale, together
with the literal trivial bounds below it, imply the full-scale saving.
The same geometric constant works throughout the exponent interval. -/
theorem dyadic_sum_of_large_block_saving (N : ℕ) (hN : 1 ≤ N)
    (s A W : ℝ) (hs : 3 / 4 ≤ s) (hsOne : s ≤ 1)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (f : ℕ → ℂ)
    (hsmall : ∀ k ∈ dyadicLevels N, (2 : ℝ) ^ k < (N : ℝ) ^ (1 / 2 : ℝ) →
      ‖f k‖ ≤ 2 * (2 : ℝ) ^ k * W)
    (hlarge : ∀ k ∈ dyadicLevels N, (N : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k →
      ‖f k‖ ≤ A * ((2 : ℝ) ^ k) ^ s) :
    ‖∑ k ∈ dyadicLevels N, f k‖ ≤
      polynomialDyadicConstant * (A + 2 * W) * (N : ℝ) ^ s := by
  let small := fun k : ℕ => (2 : ℝ) ^ k < (N : ℝ) ^ (1 / 2 : ℝ)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hroot : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hNreal (by norm_num)
  have hrootLe : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
  have hsmallSum : ‖∑ k ∈ (dyadicLevels N).filter small, f k‖ ≤
      (2 * W) * polynomialDyadicConstant * (N : ℝ) ^ s := by
    calc
      _ ≤ ∑ k ∈ (dyadicLevels N).filter small, ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (dyadicLevels N).filter small, 2 * (2 : ℝ) ^ k * W :=
        Finset.sum_le_sum (fun k hk => hsmall k (Finset.mem_filter.mp hk).1
          (Finset.mem_filter.mp hk).2)
      _ = (2 * W) * ∑ k ∈ (dyadicLevels N).filter small, (2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ (2 * W) * (polynomialDyadicConstant * (N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (dyadic_small_scale_sum_le N ((N : ℝ) ^ (1 / 2 : ℝ)) hroot) (by positivity)
      _ ≤ (2 * W) * polynomialDyadicConstant * (N : ℝ) ^ s := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hrootLe
          (mul_nonneg (by positivity) polynomialDyadicConstant_pos.le)
  have hlargeSum : ‖∑ k ∈ (dyadicLevels N).filter (fun k => ¬ small k), f k‖ ≤
      A * polynomialDyadicConstant * (N : ℝ) ^ s := by
    calc
      _ ≤ ∑ k ∈ (dyadicLevels N).filter (fun k => ¬ small k), ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (dyadicLevels N).filter (fun k => ¬ small k), A * ((2 : ℝ) ^ k) ^ s :=
        Finset.sum_le_sum (fun k hk => hlarge k (Finset.mem_filter.mp hk).1
          (le_of_not_gt (Finset.mem_filter.mp hk).2))
      _ = A * ∑ k ∈ (dyadicLevels N).filter (fun k => ¬ small k), ((2 : ℝ) ^ k) ^ s :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ A * ∑ k ∈ dyadicLevels N, ((2 : ℝ) ^ k) ^ s := by
        apply mul_le_mul_of_nonneg_left _ hA
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => (Finset.mem_filter.mp hk).1)
        intro k _ _
        exact Real.rpow_nonneg (by positivity) _
      _ ≤ A * (polynomialDyadicConstant * (N : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left (dyadic_power_sum_uniform N hN s hs hsOne) hA
      _ = _ := (mul_assoc _ _ _).symm
  rw [← Finset.sum_filter_add_sum_filter_not (dyadicLevels N) small f]
  exact (norm_add_le _ _).trans ((add_le_add hsmallSum hlargeSum).trans_eq (by ring))

end GelfondSarnak.Transfer
