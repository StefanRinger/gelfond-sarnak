import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Discrete removal of triangular smoothing

The difference of two triangular sums recovers an ordinary partial sum,
up to a short interval whose cost is explicitly bounded. This finite
argument is independent of every analytic hypothesis.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- The unnormalized triangular partial sum at an integer endpoint. -/
def triangularPartialSum (coefficients : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, ((N : ℂ) - n) * coefficients n

/-- Paper: a:grh-progression. A finite difference removes triangular
smoothing with an exact short-interval remainder. -/
theorem triangular_difference (coefficients : ℕ → ℂ) (N H : ℕ) :
    triangularPartialSum coefficients (N + H) - triangularPartialSum coefficients N =
      (H : ℂ) * (∑ n ∈ Finset.range N, coefficients n) +
        ∑ j ∈ Finset.range H, ((H : ℂ) - j) * coefficients (N + j) := by
  rw [triangularPartialSum, Finset.sum_range_add, triangularPartialSum]
  push_cast
  have hfirst : (∑ n ∈ Finset.range N,
      ((N : ℂ) + H - n) * coefficients n) =
      (∑ n ∈ Finset.range N, ((N : ℂ) - n) * coefficients n) +
        (H : ℂ) * (∑ n ∈ Finset.range N, coefficients n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hfirst]
  have hsecond : (∑ j ∈ Finset.range H,
      ((N : ℂ) + H - ((N : ℂ) + j)) * coefficients (N + j)) =
      ∑ j ∈ Finset.range H, ((H : ℂ) - j) * coefficients (N + j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  rw [hsecond]
  ring

/-- Paper: a:grh-progression. The short-interval remainder in the
triangular finite difference is at most the coefficient bound times `H²`. -/
theorem triangular_remainder_le (coefficients : ℕ → ℂ) (N H : ℕ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hcoefficients : ∀ j ∈ Finset.range H, ‖coefficients (N + j)‖ ≤ bound) :
    ‖∑ j ∈ Finset.range H, ((H : ℂ) - j) * coefficients (N + j)‖ ≤
      bound * (H : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ j ∈ Finset.range H, ‖((H : ℂ) - j) * coefficients (N + j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range H, (H : ℝ) * bound := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : (j : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hnorm : ‖(H : ℂ) - j‖ = (H : ℝ) - j := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hjH)]
      rw [norm_mul, hnorm]
      apply mul_le_mul _ (hcoefficients j hj) (norm_nonneg _) (Nat.cast_nonneg _)
      linarith [Nat.cast_nonneg j (α := ℝ)]
    _ = _ := by simp; ring

/-- Paper: a:grh-progression. Dividing the finite difference by a
positive integer window leaves an error of order the window length. -/
theorem triangular_unsmoothing_le (coefficients : ℕ → ℂ) (N H : ℕ)
    (hH : 0 < H) {bound : ℝ} (hbound : 0 ≤ bound)
    (hcoefficients : ∀ j ∈ Finset.range H, ‖coefficients (N + j)‖ ≤ bound) :
    ‖(∑ n ∈ Finset.range N, coefficients n) -
      (triangularPartialSum coefficients (N + H) - triangularPartialSum coefficients N) /
        (H : ℂ)‖ ≤ bound * H := by
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  rw [triangular_difference]
  have hid : (∑ n ∈ Finset.range N, coefficients n) -
      ((H : ℂ) * (∑ n ∈ Finset.range N, coefficients n) +
        ∑ j ∈ Finset.range H, ((H : ℂ) - j) * coefficients (N + j)) / (H : ℂ) =
      -(∑ j ∈ Finset.range H, ((H : ℂ) - j) * coefficients (N + j)) / (H : ℂ) := by
    field_simp
    ring
  rw [hid, norm_div, norm_neg, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right
    (triangular_remainder_le coefficients N H hbound hcoefficients) hHr.le).trans_eq (by
      field_simp <;> ring)

/-- The triangular main term contributed by a simple pole of residue `residue`. -/
def triangularMainTerm (residue : ℂ) (N : ℕ) : ℂ :=
  residue * (((N : ℂ) - 1) ^ 2 / 2)

/-- Paper: a:grh-progression. The pole main term has an exact discrete derivative. -/
theorem triangular_main_difference (residue : ℂ) (N H : ℕ) (hH : 0 < H) :
    (triangularMainTerm residue (N + H) - triangularMainTerm residue N) / (H : ℂ) -
      residue * N = residue * ((H : ℂ) / 2 - 1) := by
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  unfold triangularMainTerm
  push_cast
  field_simp
  ring

/-- Paper: a:grh-progression. Actual triangular error bounds imply an
ordinary partial-sum bound, including the principal-character main term. -/
theorem triangular_unsmoothing_centered_le (coefficients : ℕ → ℂ) (residue : ℂ)
    (N H : ℕ) (hH : 0 < H) {bound errorLower errorUpper : ℝ}
    (hbound : 0 ≤ bound)
    (hcoefficients : ∀ j ∈ Finset.range H, ‖coefficients (N + j)‖ ≤ bound)
    (hlower : ‖triangularPartialSum coefficients N - triangularMainTerm residue N‖ ≤ errorLower)
    (hupper : ‖triangularPartialSum coefficients (N + H) -
      triangularMainTerm residue (N + H)‖ ≤ errorUpper) :
    ‖(∑ n ∈ Finset.range N, coefficients n) - residue * N‖ ≤
      bound * H + (errorUpper + errorLower) / H + ‖residue‖ * ((H : ℝ) / 2 + 1) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  let difference : ℂ :=
    (triangularPartialSum coefficients (N + H) - triangularPartialSum coefficients N) / H
  let mainDifference : ℂ :=
    (triangularMainTerm residue (N + H) - triangularMainTerm residue N) / H
  have herror : ‖difference - mainDifference‖ ≤ (errorUpper + errorLower) / H := by
    have heq : difference - mainDifference =
        ((triangularPartialSum coefficients (N + H) - triangularMainTerm residue (N + H)) -
          (triangularPartialSum coefficients N - triangularMainTerm residue N)) / H := by
      dsimp [difference, mainDifference]
      ring
    rw [heq, norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hHr.le
    exact (norm_sub_le _ _).trans (add_le_add hupper hlower)
  have hmain : ‖mainDifference - residue * N‖ ≤ ‖residue‖ * ((H : ℝ) / 2 + 1) := by
    rw [show mainDifference - residue * N = residue * ((H : ℂ) / 2 - 1) from
      triangular_main_difference residue N H hH, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg residue)
    have he := norm_sub_le ((H : ℂ) / 2) 1
    simpa using he
  have hunsmooth := triangular_unsmoothing_le coefficients N H hH hbound hcoefficients
  have heq : (∑ n ∈ Finset.range N, coefficients n) - residue * N =
      ((∑ n ∈ Finset.range N, coefficients n) - difference) +
        (difference - mainDifference) + (mainDifference - residue * N) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hunsmooth herror)) hmain)

end

end GelfondSarnak.GRH
