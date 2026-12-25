import GelfondSarnak.GRH.BorelCaratheodory

/-!
# Sublinear vertical growth from a narrower Borel disk

The radii `1/2` and `1/7` give a coefficient `4/5` in front of the
logarithmic growth bound. These auxiliary radii support triangular
Perron inversion while retaining the exponent stated in the paper.
-/

set_option autoImplicit false

open Metric Set

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression. Auxiliary radii yielding the sublinear
coefficient `4/5` rather than the larger printed-disk coefficient. -/
theorem borelCaratheodory_sublinear {F : ℂ → ℂ} {c z : ℂ} {M : ℝ}
    (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c (1 / 2 : ℝ)))
    (hRe : ∀ w ∈ ball c (1 / 2 : ℝ), (F w).re ≤ M)
    (hz : ‖z - c‖ ≤ (1 / 7 : ℝ)) :
    ‖F z‖ ≤ (4 / 5 : ℝ) * M + (9 / 5 : ℝ) * ‖F c‖ := by
  have hmap : MapsTo (fun w : ℂ => w + c) (ball 0 (1 / 2 : ℝ))
      (ball c (1 / 2 : ℝ)) := by
    intro w hw
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hw
  have hshift : DifferentiableOn ℂ (fun w : ℂ => F (w + c))
      (ball 0 (1 / 2 : ℝ)) :=
    hF.comp ((differentiable_id.add_const c).differentiableOn) hmap
  have hnorm : ‖z - c‖ < (1 / 2 : ℝ) := by linarith
  have hpoint : z - c ∈ ball (0 : ℂ) (1 / 2 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hnorm
  have hb := Complex.borelCaratheodory hM hshift
    (fun w hw => hRe (w + c) (hmap hw)) (by norm_num : (0 : ℝ) < 1 / 2) hpoint
  simp only [sub_add_cancel, zero_add] at hb
  have hden : 0 < (1 / 2 : ℝ) - ‖z - c‖ := by linarith
  have hfirst : 2 * M * ‖z - c‖ / ((1 / 2 : ℝ) - ‖z - c‖) ≤ (4 / 5 : ℝ) * M := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz hM.le]
  have hsecond : ‖F c‖ * ((1 / 2 : ℝ) + ‖z - c‖) /
      ((1 / 2 : ℝ) - ‖z - c‖) ≤ (9 / 5 : ℝ) * ‖F c‖ := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (F c))]
  exact hb.trans (add_le_add hfirst hsecond)

/-- Paper: a:grh-progression. The sublinear Borel estimate applied to
an actual holomorphic logarithm. -/
theorem norm_logBranch_sublinear_le {F G : ℂ → ℂ} {c z : ℂ} {M C : ℝ}
    (hM : 0 < M) (hF : DifferentiableOn ℂ F (ball c (1 / 2 : ℝ)))
    (hFG : ∀ w ∈ ball c (1 / 2 : ℝ), Complex.exp (F w) = G w)
    (hG : ∀ w ∈ ball c (1 / 2 : ℝ), ‖G w‖ ≤ Real.exp M)
    (hcenter : ‖F c‖ ≤ C) (hz : ‖z - c‖ ≤ (1 / 7 : ℝ)) :
    ‖F z‖ ≤ (4 / 5 : ℝ) * M + (9 / 5 : ℝ) * C := by
  have hRe : ∀ w ∈ ball c (1 / 2 : ℝ), (F w).re ≤ M := by
    intro w hw
    have hn : 0 < ‖G w‖ := by rw [← hFG w hw, Complex.norm_exp]; positivity
    rw [re_logBranch (hFG w hw)]
    exact (Real.log_le_log hn (hG w hw)).trans_eq (Real.log_exp M)
  have hb := borelCaratheodory_sublinear hM hF hRe hz
  linarith

/-- Paper: a:grh-progression. Cauchy's estimate leaves a positive
radius around the alternative Perron line `63/64`. -/
theorem norm_deriv_logBranch_sublinear_le {F : ℂ → ℂ} {c z : ℂ} {B : ℝ}
    (hF : DifferentiableOn ℂ F (ball c (1 / 2 : ℝ)))
    (hbound : ∀ w : ℂ, ‖w - c‖ ≤ (1 / 7 : ℝ) → ‖F w‖ ≤ B)
    (hz : ‖z - c‖ ≤ (9 / 64 : ℝ)) : ‖deriv F z‖ ≤ 2048 * B := by
  have hzinner : ‖z - c‖ ≤ (1 / 7 : ℝ) := by linarith
  have hsub : ball z (1 / 1024 : ℝ) ⊆ ball c (1 / 2 : ℝ) := by
    intro w hw
    have hwz : ‖w - z‖ < (1 / 1024 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [mem_ball, dist_eq_norm]
    linarith
  have hmaps : MapsTo F (ball z (1 / 1024 : ℝ)) (closedBall (F z) (2 * B)) := by
    intro w hw
    have hwz : ‖w - z‖ < (1 / 1024 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hwc : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hb := hbound w (by linarith)
    have hzb := hbound z hzinner
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb := Complex.norm_deriv_le_div_of_mapsTo_ball (hF.mono hsub) hmaps
    (by norm_num : (0 : ℝ) < 1 / 1024)
  convert hb using 1 <;> ring

end GelfondSarnak.GRH
