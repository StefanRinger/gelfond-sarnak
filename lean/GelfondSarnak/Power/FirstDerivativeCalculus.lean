import GelfondSarnak.Power.FirstDerivative
import GelfondSarnak.Power.Taylor

/-! # The finite exponential estimate from actual monotone derivatives -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators ComplexConjugate
open Set

/-- Paper: b:sp-analytic. Every unit increment equals an actual derivative at a point of its own
unit interval. -/
theorem unit_increment_derivative (f : ℝ → ℝ) (x : ℝ)
    (hcont : ContinuousOn f (Icc x (x + 1)))
    (hdiff : DifferentiableOn ℝ f (Ioo x (x + 1))) :
    ∃ y ∈ Ioo x (x + 1), deriv f y = f (x + 1) - f x := by
  obtain ⟨y, hy, h⟩ := exists_deriv_eq_slope f (by linarith : x < x + 1) hcont hdiff
  refine ⟨y, hy, ?_⟩
  have heq : x + 1 - x = 1 := by ring
  simpa only [heq, div_one] using h

/-- Paper: b:sp-analytic. The stated first derivative estimate is deduced from genuine
differentiability and monotonicity on the full real interval. -/
theorem first_derivative_sum_of_deriv (f : ℝ → ℝ) (A : ℝ) (L : ℕ) {gap : ℝ}
    (hgap : 0 < gap) (hcont : ContinuousOn f (Icc A (A + L + 1)))
    (hdiff : DifferentiableOn ℝ f (Ioo A (A + L + 1)))
    (hderiv : ∀ x ∈ Ioo A (A + L + 1), gap ≤ deriv f x ∧ deriv f x ≤ 1 / 2)
    (hmono : MonotoneOn (deriv f) (Ioo A (A + L + 1)) ∨
      AntitoneOn (deriv f) (Ioo A (A + L + 1))) :
    ‖∑ n ∈ Finset.range (L + 1), e (f (A + n))‖ ≤ 1 / gap := by
  have hpoint (n : ℕ) (hn : n ≤ L) :
      ∃ y ∈ Ioo (A + n) (A + n + 1), deriv f y = f (A + (n + 1 : ℕ)) - f (A + n) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn
    obtain ⟨y, hy, heq⟩ := unit_increment_derivative f (A + n)
      (hcont.mono (by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      (hdiff.mono (by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    refine ⟨y, hy, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using heq
  classical
  choose y hy hvalue using hpoint
  have hmem (n : ℕ) (hn : n ≤ L) : y n hn ∈ Ioo A (A + L + 1) := by
    have hh := hy n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hyorder {n m : ℕ} (hn : n ≤ L) (hm : m ≤ L) (hnm : n < m) : y n hn ≤ y m hm := by
    have hstep : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    have hn' := hy n hn
    have hm' := hy m hm
    linarith [hn'.2, hm'.1]
  apply first_derivative_sum_bound (fun n => f (A + n)) L hgap
  · intro n hn
    rw [← hvalue n hn]
    exact hderiv _ (hmem n hn)
  · rcases hmono with hmono | hmono
    · left
      intro n hn m hm hnm
      rcases eq_or_lt_of_le hnm with rfl | hnm
      · exact le_rfl
      dsimp only
      rw [← hvalue n hn.2, ← hvalue m hm.2]
      exact hmono (hmem n hn.2) (hmem m hm.2) (hyorder hn.2 hm.2 hnm)
    · right
      intro n hn m hm hnm
      rcases eq_or_lt_of_le hnm with rfl | hnm
      · exact le_rfl
      dsimp only
      rw [← hvalue n hn.2, ← hvalue m hm.2]
      exact hmono (hmem n hn.2) (hmem m hm.2) (hyorder hn.2 hm.2 hnm)

/-- Paper: b:sp-analytic. Negative derivatives are handled by exact complex conjugation. -/
theorem first_derivative_sum_of_negative_deriv (f : ℝ → ℝ) (A : ℝ) (L : ℕ) {gap : ℝ}
    (hgap : 0 < gap) (hcont : ContinuousOn f (Icc A (A + L + 1)))
    (hdiff : DifferentiableOn ℝ f (Ioo A (A + L + 1)))
    (hderiv : ∀ x ∈ Ioo A (A + L + 1), -(1 / 2 : ℝ) ≤ deriv f x ∧ deriv f x ≤ -gap)
    (hmono : MonotoneOn (deriv f) (Ioo A (A + L + 1)) ∨
      AntitoneOn (deriv f) (Ioo A (A + L + 1))) :
    ‖∑ n ∈ Finset.range (L + 1), e (f (A + n))‖ ≤ 1 / gap := by
  have h := first_derivative_sum_of_deriv (fun x => -f x) A L hgap hcont.neg hdiff.neg
    (by
      intro x hx
      rw [deriv.fun_neg]
      have h := hderiv x hx
      exact ⟨by linarith, by linarith⟩)
    (by
      rcases hmono with hmono | hmono
      · right
        intro x hx y hy hxy
        simp only [deriv.fun_neg]
        exact neg_le_neg (hmono hx hy hxy)
      · left
        intro x hx y hy hxy
        simp only [deriv.fun_neg]
        exact neg_le_neg (hmono hx hy hxy))
  simp only [e_neg, ← map_sum, RCLike.norm_conj] at h
  exact h

end GelfondSarnak.PowerTransfer
