import GelfondSarnak.GRH.PowerUnsmoothing

/-!
# Centered unsmoothing for logarithmically bounded coefficients

The common window is the same as for the signed weights. A small fixed
power absorbs its logarithmic cost while preserving the original exponent
reserve. The principal-character main term is retained exactly.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. A quantitative centered triangular
estimate yields uniform ordinary prefixes for logarithmically bounded
coefficients and an explicit principal residue of modulus at most one. -/
theorem centered_prefix_bound_of_triangular_bound (coefficients : ℕ → ℂ)
    (residue : ℂ) (hresidue : ‖residue‖ ≤ 1)
    {constant scale : ℝ} (hconstant : 0 ≤ constant) (hscale : 2 ≤ scale)
    (hcoefficients : ∀ n : ℕ, (n : ℝ) ≤ 3 * scale →
      ‖coefficients n‖ ≤ Real.log (3 * scale))
    {modulus N : ℕ} (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    (hN : (N : ℝ) ≤ scale)
    (htriangular : ∀ M : ℕ, 0 < M →
      ‖triangularPartialSum coefficients M - triangularMainTerm residue M‖ ≤
        constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (M : ℝ) ^ (127 / 64 : ℝ)) :
    ‖(∑ n ∈ Finset.range N, coefficients n) - residue * N‖ ≤
      (8000 * (3 : ℝ) ^ (1 / 4000 : ℝ) + 2 +
        2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) * scale ^ (1999 / 2000 : ℝ) := by
  have hscalePositive : 0 < scale := by linarith
  have hscaleOne : 1 ≤ scale := by linarith
  by_cases hNzero : N = 0
  · subst N
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, sub_zero, norm_zero]
    positivity
  have hNpositive : 0 < N := Nat.pos_of_ne_zero hNzero
  let width : ℝ := scale ^ (999 / 1000 : ℝ)
  let H : ℕ := ⌈width⌉₊
  have hwidthPositive : 0 < width := Real.rpow_pos_of_pos hscalePositive _
  have hwidthOne : 1 ≤ width := Real.one_le_rpow hscaleOne (by norm_num)
  have hwidthScale : width ≤ scale := by
    calc
      _ ≤ scale ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num)
      _ = _ := Real.rpow_one scale
  have hHpositive : 0 < H := Nat.ceil_pos.mpr hwidthPositive
  have hHreal : (0 : ℝ) < H := by exact_mod_cast hHpositive
  have hwidthLower : width ≤ (H : ℝ) := Nat.le_ceil width
  have hwidthUpper : (H : ℝ) ≤ 2 * width := by
    have hceil := Nat.ceil_lt_add_one hwidthPositive.le
    change (H : ℝ) < width + 1 at hceil
    linarith
  have hendpoint : ((N + H : ℕ) : ℝ) ≤ 3 * scale := by
    push_cast
    linarith
  have hboundLower : ‖triangularPartialSum coefficients N - triangularMainTerm residue N‖ ≤
      constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (3 * scale) ^ (127 / 64 : ℝ) :=
    (htriangular N hNpositive).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        (by positivity))
  have hboundUpper : ‖triangularPartialSum coefficients (N + H) - triangularMainTerm residue (N + H)‖ ≤
      constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (3 * scale) ^ (127 / 64 : ℝ) :=
    (htriangular (N + H) (by omega)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hendpoint (by norm_num))
        (by positivity))
  have hmodulusPower : (modulus : ℝ) ^ (4 / 5 : ℝ) ≤
      scale ^ ((1 / 20000 : ℝ) * (4 / 5 : ℝ)) := by
    calc
      _ ≤ (scale ^ (1 / 20000 : ℝ)) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hmodulus (by norm_num)
      _ = _ := (Real.rpow_mul hscalePositive.le _ _).symm
  have hpower : (modulus : ℝ) ^ (4 / 5 : ℝ) *
      (scale ^ (127 / 64 : ℝ) / width) ≤ scale ^ (1999 / 2000 : ℝ) := by
    apply (mul_le_mul_of_nonneg_right hmodulusPower (by positivity)).trans
    dsimp [width]
    rw [← Real.rpow_sub hscalePositive, ← Real.rpow_add hscalePositive]
    exact Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num)
  have hquotient : (2 * (constant * (modulus : ℝ) ^ (4 / 5 : ℝ) *
      (3 * scale) ^ (127 / 64 : ℝ))) / (H : ℝ) ≤
        (2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) * scale ^ (1999 / 2000 : ℝ) := by
    apply (div_le_div_of_nonneg_left (by positivity) hwidthPositive hwidthLower).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hscalePositive.le]
    calc
      _ = (2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) *
          ((modulus : ℝ) ^ (4 / 5 : ℝ) * (scale ^ (127 / 64 : ℝ) / width)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
  have hlog : Real.log (3 * scale) ≤
      (4000 * (3 : ℝ) ^ (1 / 4000 : ℝ)) * scale ^ (1 / 4000 : ℝ) := by
    have h := Real.log_le_rpow_div (by positivity : 0 ≤ 3 * scale)
      (by norm_num : (0 : ℝ) < 1 / 4000)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hscalePositive.le] at h
    convert h using 1 <;> ring
  have hwindowCost : Real.log (3 * scale) * (H : ℝ) ≤
      (8000 * (3 : ℝ) ^ (1 / 4000 : ℝ)) * scale ^ (1999 / 2000 : ℝ) := by
    calc
      _ ≤ ((4000 * (3 : ℝ) ^ (1 / 4000 : ℝ)) * scale ^ (1 / 4000 : ℝ)) *
          (2 * width) := mul_le_mul hlog hwidthUpper (Nat.cast_nonneg _) (by positivity)
      _ = (8000 * (3 : ℝ) ^ (1 / 4000 : ℝ)) *
          scale ^ ((1 / 4000 : ℝ) + 999 / 1000) := by
        dsimp [width]
        rw [Real.rpow_add hscalePositive]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num)) (by positivity)
  have hmainCost : ‖residue‖ * ((H : ℝ) / 2 + 1) ≤
      2 * scale ^ (1999 / 2000 : ℝ) := by
    calc
      _ ≤ (H : ℝ) / 2 + 1 :=
        mul_le_of_le_one_left (by positivity) hresidue
      _ ≤ 2 * width := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num)) (by norm_num)
  have hcoefficientsWindow (j : ℕ) (hj : j ∈ Finset.range H) :
      ‖coefficients (N + j)‖ ≤ Real.log (3 * scale) := by
    apply hcoefficients
    exact (by exact_mod_cast Nat.add_le_add_left (Finset.mem_range.mp hj).le N :
      ((N + j : ℕ) : ℝ) ≤ (N + H : ℕ)).trans hendpoint
  have hunsmoothing := triangular_unsmoothing_centered_le coefficients residue N H hHpositive
    (Real.log_nonneg (by linarith : 1 ≤ 3 * scale)) hcoefficientsWindow hboundLower hboundUpper
  have hquotient' :
      (constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (3 * scale) ^ (127 / 64 : ℝ) +
        constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (3 * scale) ^ (127 / 64 : ℝ)) / (H : ℝ) ≤
      (2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) * scale ^ (1999 / 2000 : ℝ) := by
    simpa only [two_mul] using hquotient
  exact hunsmoothing.trans (by nlinarith)

end

end GelfondSarnak.GRH
