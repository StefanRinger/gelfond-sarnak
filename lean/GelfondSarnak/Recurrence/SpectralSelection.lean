module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
public import GelfondSarnak.Foundation.Tactics

@[expose] public section

/-! # Extracting a nonconstant mode from a finite positive spectrum -/

set_option autoImplicit false

noncomputable section

open Finset Complex
open scoped BigOperators

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. A finite nonnegative spectrum of total mass at
most one cannot nearly cancel its positive constant term unless a nonconstant
Fourier average is large. -/
theorem exists_large_nonconstant_mode {α : Type*} [Fintype α] (zeroMode : α)
    (coefficient : α → ℝ) (average : α → ℂ)
    (nonnegative : ∀ a, 0 ≤ coefficient a)
    (total_le_one : (∑ a, coefficient a) ≤ 1)
    (constant_pos : 0 < coefficient zeroMode)
    (constant_average : average zeroMode = 1)
    (small_total : ‖∑ a, (coefficient a : ℂ) * average a‖ < coefficient zeroMode / 2) :
    ∃ a : α, a ≠ zeroMode ∧ coefficient zeroMode / 2 < ‖average a‖ := by
  classical
  by_contra hnone
  push_neg at hnone
  let rest := (univ : Finset α).erase zeroMode
  have hmass : (∑ a ∈ rest, coefficient a) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun a _ _ => nonnegative a)).trans total_le_one
  have hrest : ‖∑ a ∈ rest, (coefficient a : ℂ) * average a‖ ≤ coefficient zeroMode / 2 := by
    calc
      _ ≤ ∑ a ∈ rest, ‖(coefficient a : ℂ) * average a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ rest, (coefficient zeroMode / 2) * coefficient a := by
        apply Finset.sum_le_sum
        intro a ha
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nonnegative a), mul_comm]
        exact mul_le_mul_of_nonneg_right (hnone a (Finset.ne_of_mem_erase ha)) (nonnegative a)
      _ = (coefficient zeroMode / 2) * ∑ a ∈ rest, coefficient a := (Finset.mul_sum _ _ _).symm
      _ ≤ coefficient zeroMode / 2 := by
        simpa using mul_le_mul_of_nonneg_left hmass (by linarith : 0 ≤ coefficient zeroMode / 2)
  have hsplit : (coefficient zeroMode : ℂ) =
      (∑ a, (coefficient a : ℂ) * average a) -
        ∑ a ∈ rest, (coefficient a : ℂ) * average a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ zeroMode), constant_average, mul_one]
    dsimp [rest]
    ring
  have hnorm : coefficient zeroMode = ‖(coefficient zeroMode : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos constant_pos]
  have htriangle := norm_sub_le
    (∑ a, (coefficient a : ℂ) * average a)
    (∑ a ∈ rest, (coefficient a : ℂ) * average a)
  rw [← hsplit, ← hnorm] at htriangle
  linarith

end GelfondSarnak
