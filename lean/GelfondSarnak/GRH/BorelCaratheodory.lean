/- Adapted from `LambertDigits`: LargeHeightBorel.lean. Commit
c71cbfc0124c4b0a50bb669d94f092af56ac11f6; Apache-2.0. See THIRD_PARTY.md. -/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Quantitative Borel–Carathéodory with the paper radii

This general complex-analysis component is not an assumed L-function
bound. The actual real-part and center bounds appear as ordinary
explicit assumptions.
-/

set_option autoImplicit false

noncomputable section
open Metric Set

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression.
Borel–Carathéodory after translating the center, at radius 3R/4.
The fixed coefficients 6 and 7 are independent of R. -/
theorem borelCaratheodory_three_quarters {F : ℂ → ℂ} {c z : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c R))
    (hRe : ∀ w ∈ ball c R, (F w).re ≤ M) (hz : ‖z - c‖ ≤ 3 * R / 4) :
    ‖F z‖ ≤ 6 * M + 7 * ‖F c‖ := by
  have hmap : MapsTo (fun w : ℂ => w + c) (ball 0 R) (ball c R) := by
    intro w hw
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hw
  have hshift : DifferentiableOn ℂ (fun w : ℂ => F (w + c)) (ball 0 R) :=
    hF.comp ((differentiable_id.add_const c).differentiableOn) hmap
  have hnorm : ‖z - c‖ < R := by linarith
  have hpoint : z - c ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using hnorm
  have hb := Complex.borelCaratheodory hM hshift
    (fun w hw => hRe (w + c) (hmap hw)) hR hpoint
  simp only [sub_add_cancel, zero_add] at hb
  have hden : 0 < R - ‖z - c‖ := sub_pos.mpr hnorm
  have hfour : 4 * ‖z - c‖ ≤ 3 * R := by linarith
  have hfirst : 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ 6 * M := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hfour hM.le]
  have hsecond : ‖F c‖ * (R + ‖z - c‖) / (R - ‖z - c‖) ≤ 7 * ‖F c‖ := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hfour (norm_nonneg (F c))]
  exact hb.trans (add_le_add hfirst hsecond)

/-- Paper: a:grh-progression.
Auxiliary scalable radii δ/2 and 3δ/8. The printed progression radii
are treated separately below. -/
theorem borel_caratheodory_paper_radii {F : ℂ → ℂ} {c z : ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c (δ / 2)))
    (hRe : ∀ w ∈ ball c (δ / 2), (F w).re ≤ M)
    (hz : ‖z - c‖ ≤ 3 * δ / 8) :
    ‖F z‖ ≤ 6 * M + 7 * ‖F c‖ := by
  apply borelCaratheodory_three_quarters (by linarith : 0 < δ / 2) hM hF hRe
  linarith

/-- Paper: a:grh-progression.
The real part of any continuously chosen logarithm branch is the
real logarithm of the norm, independently of the branch choice. -/
theorem re_logBranch {F G : ℂ → ℂ} {z : ℂ} (hFG : Complex.exp (F z) = G z) :
    (F z).re = Real.log ‖G z‖ := by
  rw [← hFG, Complex.norm_exp, Real.log_exp]

/-- Paper: a:grh-progression.
The actual Borel application to a holomorphic logarithm.
A norm bound on L becomes a real-part bound on the branch. -/
theorem norm_logBranch_le {F G : ℂ → ℂ} {c z : ℂ} {δ M C : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c (δ / 2)))
    (hFG : ∀ w ∈ ball c (δ / 2), Complex.exp (F w) = G w)
    (hG : ∀ w ∈ ball c (δ / 2), ‖G w‖ ≤ Real.exp M)
    (hcenter : ‖F c‖ ≤ C) (hz : ‖z - c‖ ≤ 3 * δ / 8) :
    ‖F z‖ ≤ 6 * M + 7 * C := by
  have hRe : ∀ w ∈ ball c (δ / 2), (F w).re ≤ M := by
    intro w hw
    have hn : 0 < ‖G w‖ := by rw [← hFG w hw, Complex.norm_exp]; positivity
    rw [re_logBranch (hFG w hw)]
    exact (Real.log_le_log hn (hG w hw)).trans_eq (Real.log_exp M)
  have hb := borel_caratheodory_paper_radii hδ hM hF hRe hz
  linarith


/-- Paper: a:grh-progression. Borel--Caratheodory at the exact radii
`7/5` and `27/20` gives the coefficient `54`. -/
theorem borelCaratheodory_progression_radii {F : ℂ → ℂ} {c z : ℂ} {M : ℝ}
    (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c (7 / 5 : ℝ)))
    (hRe : ∀ w ∈ ball c (7 / 5 : ℝ), (F w).re ≤ M)
    (hz : ‖z - c‖ ≤ (27 / 20 : ℝ)) :
    ‖F z‖ ≤ 54 * M + 55 * ‖F c‖ := by
  have hmap : MapsTo (fun w : ℂ => w + c) (ball 0 (7 / 5 : ℝ))
      (ball c (7 / 5 : ℝ)) := by
    intro w hw
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hw
  have hshift : DifferentiableOn ℂ (fun w : ℂ => F (w + c))
      (ball 0 (7 / 5 : ℝ)) :=
    hF.comp ((differentiable_id.add_const c).differentiableOn) hmap
  have hnorm : ‖z - c‖ < (7 / 5 : ℝ) := by linarith
  have hpoint : z - c ∈ ball (0 : ℂ) (7 / 5 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hnorm
  have hb := Complex.borelCaratheodory hM hshift
    (fun w hw => hRe (w + c) (hmap hw)) (by norm_num : (0 : ℝ) < 7 / 5) hpoint
  simp only [sub_add_cancel, zero_add] at hb
  have hden : 0 < (7 / 5 : ℝ) - ‖z - c‖ := by linarith
  have hfirst : 2 * M * ‖z - c‖ / ((7 / 5 : ℝ) - ‖z - c‖) ≤ 54 * M := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz hM.le]
  have hsecond : ‖F c‖ * ((7 / 5 : ℝ) + ‖z - c‖) /
      ((7 / 5 : ℝ) - ‖z - c‖) ≤ 55 * ‖F c‖ := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (F c))]
  exact hb.trans (add_le_add hfirst hsecond)

/-- Paper: a:grh-progression. The actual logarithm-branch estimate at
the printed radii, with all growth and normalization hypotheses explicit. -/
theorem norm_logBranch_progression_le {F G : ℂ → ℂ} {c z : ℂ} {M C : ℝ}
    (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c (7 / 5 : ℝ)))
    (hFG : ∀ w ∈ ball c (7 / 5 : ℝ), Complex.exp (F w) = G w)
    (hG : ∀ w ∈ ball c (7 / 5 : ℝ), ‖G w‖ ≤ Real.exp M)
    (hcenter : ‖F c‖ ≤ C) (hz : ‖z - c‖ ≤ (27 / 20 : ℝ)) :
    ‖F z‖ ≤ 54 * M + 55 * C := by
  have hRe : ∀ w ∈ ball c (7 / 5 : ℝ), (F w).re ≤ M := by
    intro w hw
    have hn : 0 < ‖G w‖ := by rw [← hFG w hw, Complex.norm_exp]; positivity
    rw [re_logBranch (hFG w hw)]
    exact (Real.log_le_log hn (hG w hw)).trans_eq (Real.log_exp M)
  have hb := borelCaratheodory_progression_radii hM hF hRe hz
  linarith

/-- Paper: a:grh-progression. The next radius reduction gives an
explicit derivative bound on the disk of radius `5/4`. -/
theorem norm_deriv_logBranch_progression_le {F : ℂ → ℂ} {c z : ℂ} {B : ℝ}
    (hF : DifferentiableOn ℂ F (ball c (7 / 5 : ℝ)))
    (hbound : ∀ w : ℂ, ‖w - c‖ ≤ (27 / 20 : ℝ) → ‖F w‖ ≤ B)
    (hz : ‖z - c‖ ≤ (5 / 4 : ℝ)) : ‖deriv F z‖ ≤ 20 * B := by
  have hzinner : ‖z - c‖ ≤ (27 / 20 : ℝ) := by linarith
  have hsub : ball z (1 / 10 : ℝ) ⊆ ball c (7 / 5 : ℝ) := by
    intro w hw
    have hwz : ‖w - z‖ < (1 / 10 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [mem_ball, dist_eq_norm]
    linarith
  have hmaps : MapsTo F (ball z (1 / 10 : ℝ)) (closedBall (F z) (2 * B)) := by
    intro w hw
    have hwz : ‖w - z‖ < (1 / 10 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hb := hbound w (by linarith)
    have hzb := hbound z hzinner
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb := Complex.norm_deriv_le_div_of_mapsTo_ball (hF.mono hsub) hmaps
    (by norm_num : (0 : ℝ) < 1 / 10)
  convert hb using 1 <;> ring

end GelfondSarnak.GRH
