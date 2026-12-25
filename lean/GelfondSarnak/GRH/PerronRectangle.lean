import GelfondSarnak.GRH.PerronInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# The finite rectangle identity

Adapted from the public `LambertDigits` project, Apache-2.0; see `THIRD_PARTY.md`.
The rectangle identity is obtained directly from Mathlib's Cauchy--Goursat
 theorem, so no additional contour or residue theory is assumed.
-/

set_option autoImplicit false

open Complex Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace GelfondSarnak.GRH

noncomputable section

/-- The closed complex rectangle determined by two opposite corners. -/
def closedRectangle (z w : ℂ) : Set ℂ :=
  Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im

/-- The oriented vertical segment integral. -/
def verticalSegmentIntegral (f : ℂ → ℂ) (sigma lower upper : ℝ) : ℂ :=
  Complex.I * ∫ t : ℝ in lower..upper, f ((sigma : ℂ) + (t : ℂ) * Complex.I)

/-- The oriented horizontal segment integral. -/
def horizontalSegmentIntegral (f : ℂ → ℂ) (lower upper height : ℝ) : ℂ :=
  ∫ sigma : ℝ in lower..upper, f ((sigma : ℂ) + (height : ℂ) * Complex.I)

/-- Paper: a:grh-progression. A finite rectangular contour estimate. -/
lemma rectangle_shift {f : ℂ → ℂ} {a b T : ℝ}
    (hf : DifferentiableOn ℂ f (closedRectangle ((a : ℂ) - Complex.I * (T : ℂ))
      ((b : ℂ) + Complex.I * (T : ℂ)))) :
    verticalSegmentIntegral f b (-T) T =
      verticalSegmentIntegral f a (-T) T + horizontalSegmentIntegral f a b T - horizontalSegmentIntegral f a b (-T) := by
  have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) - Complex.I * (T : ℂ)) ((b : ℂ) + Complex.I * (T : ℂ)) hf
  simp only [ Complex.sub_re, Complex.add_re, Complex.sub_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    zero_sub, sub_zero, add_zero, zero_add] at hz
  simp only [verticalSegmentIntegral, horizontalSegmentIntegral, smul_eq_mul] at *
  linear_combination hz

/-- Paper: a:grh-progression. A finite rectangular contour estimate. -/
lemma rectangle_shift_bound {f : ℂ → ℂ} {a b T B : ℝ}
    (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f (closedRectangle ((a : ℂ) - Complex.I * (T : ℂ))
      ((b : ℂ) + Complex.I * (T : ℂ))))
    (hup : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B)
    (hdown : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖verticalSegmentIntegral f b (-T) T‖ ≤ ‖verticalSegmentIntegral f a (-T) T‖ + 2 * B * (b - a) := by
  have htop : ‖horizontalSegmentIntegral f a b T‖ ≤ B * (b - a) := by
    have hpoint : ∀ σ ∈ uIoc a b, ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B := by
      intro σ hσ
      exact hup σ (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hσ))
    simpa only [horizontalSegmentIntegral, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have hbot : ‖horizontalSegmentIntegral f a b (-T)‖ ≤ B * (b - a) := by
    have hpoint : ∀ σ ∈ uIoc a b, ‖f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B := by
      intro σ hσ
      exact hdown σ (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hσ))
    simpa only [horizontalSegmentIntegral, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [rectangle_shift hf]
  calc
    _ ≤ ‖verticalSegmentIntegral f a (-T) T + horizontalSegmentIntegral f a b T‖ + ‖horizontalSegmentIntegral f a b (-T)‖ := norm_sub_le _ _
    _ ≤ (‖verticalSegmentIntegral f a (-T) T‖ + ‖horizontalSegmentIntegral f a b T‖) + ‖horizontalSegmentIntegral f a b (-T)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- Paper: a:grh-progression. A finite rectangular contour estimate. -/
lemma vertical_quadratic_bound {f : ℂ → ℂ} {σ T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc (-T) T, ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / (1 + t ^ 2)) :
    ‖verticalSegmentIntegral f σ (-T) T‖ ≤ D * Real.pi := by
  rw [verticalSegmentIntegral, norm_mul, Complex.norm_I, one_mul]
  have hgi : IntervalIntegrable (fun t : ℝ => D / (1 + t ^ 2)) volume (-T) T := by
    simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul D).intervalIntegrable
  have hb := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (Filter.Eventually.of_forall fun t ht => hf t ⟨ht.1.le, ht.2⟩) hgi
  refine hb.trans ?_
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
  apply mul_le_mul_of_nonneg_left _ hD
  linarith [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan (-T)]

end

end GelfondSarnak.GRH
