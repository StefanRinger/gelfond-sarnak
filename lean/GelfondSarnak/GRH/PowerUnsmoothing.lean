import GelfondSarnak.GRH.Unsmoothing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Uniform power saving after triangular smoothing

One common window is used for every prefix below the ambient scale.
This preserves the modulus range even when the prefix is very short.
The constants and exponents are explicit and independent of that prefix.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. A quantitative triangular estimate for
one-bounded coefficients yields a uniform prefix saving, with enough
margin for the later nonunit-class decomposition. -/
theorem prefix_bound_of_triangular_bound (coefficients : ℕ → ℂ)
    (hcoefficients : ∀ n : ℕ, ‖coefficients n‖ ≤ 1)
    {constant scale : ℝ} (hconstant : 0 ≤ constant) (hscale : 2 ≤ scale)
    {modulus N : ℕ} (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    (hN : (N : ℝ) ≤ scale)
    (htriangular : ∀ M : ℕ, 0 < M →
      ‖triangularPartialSum coefficients M‖ ≤
        constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (M : ℝ) ^ (127 / 64 : ℝ)) :
    ‖∑ n ∈ Finset.range N, coefficients n‖ ≤
      (2 + 2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) *
        scale ^ (1999 / 2000 : ℝ) := by
  have hscalePositive : 0 < scale := by linarith
  have hscaleOne : 1 ≤ scale := by linarith
  by_cases hNzero : N = 0
  · subst N
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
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
  have hboundLower : ‖triangularPartialSum coefficients N‖ ≤
      constant * (modulus : ℝ) ^ (4 / 5 : ℝ) * (3 * scale) ^ (127 / 64 : ℝ) :=
    (htriangular N hNpositive).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        (by positivity))
  have hboundUpper : ‖triangularPartialSum coefficients (N + H)‖ ≤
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
  let difference : ℂ :=
    (triangularPartialSum coefficients (N + H) - triangularPartialSum coefficients N) / H
  have hdifference : ‖difference‖ ≤
      (2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) * scale ^ (1999 / 2000 : ℝ) := by
    dsimp [difference]
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_div_of_nonneg_right _ hHreal.le).trans hquotient
    exact (norm_sub_le _ _).trans (by linarith)
  have hwindow : (H : ℝ) ≤ 2 * scale ^ (1999 / 2000 : ℝ) :=
    hwidthUpper.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num)) (by norm_num))
  have hunsmoothing := triangular_unsmoothing_le coefficients N H hHpositive zero_le_one
    (fun j _ => hcoefficients (N + j))
  calc
    _ ≤ ‖(∑ n ∈ Finset.range N, coefficients n) - difference‖ + ‖difference‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (H : ℝ) + (2 * constant * (3 : ℝ) ^ (127 / 64 : ℝ)) *
        scale ^ (1999 / 2000 : ℝ) :=
      add_le_add (by simpa only [one_mul] using hunsmoothing) hdifference
    _ ≤ _ := by linarith

end

end GelfondSarnak.GRH
