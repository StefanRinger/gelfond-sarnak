module

public import GelfondSarnak.Drawing.FiniteLawMeasure

@[expose] public section

/-! Explicit mixed-case Fourier-tail budgets for the lower-window law. -/
set_option autoImplicit false
namespace GelfondSarnak.Drawing
noncomputable section

/-- Paper: b:sp-lowerdraw.
The mixed Fourier estimate implies an arc error of order `sigma/Q` using
only the cubic radius budget and the long-sample geometric bound. -/
theorem lowerDraw_mixed_error_from_budgets {Q σ G T : ℝ}
    (hQ : 1 ≤ Q) (hσ : 0 < σ) (hσone : σ ≤ 1) (hT : 0 ≤ T)
    (hG : Q ^ 50 ≤ G) (hcube : 1 ≤ Q * σ ^ 3) :
    2 / Q ^ 2 + Q ^ 4 * ((σ / (2 * Q))⁻¹ *
      (1 / (2 * G) + T / (Q ^ 8 * (σ / (2 * Q))))) ≤
      (3 + 4 * T) * (σ / Q) := by
  have hQpos : 0 < Q := by linarith
  have hGpos : 0 < G := (pow_pos hQpos 50).trans_le hG
  have hσsquare : σ ^ 2 ≤ 1 := by nlinarith
  have hσcube : σ ^ 3 ≤ σ := by nlinarith
  have hlinear : 1 ≤ Q * σ := hcube.trans (mul_le_mul_of_nonneg_left hσcube hQpos.le)
  have h44 : 1 ≤ Q ^ 44 * σ ^ 2 := by
    have hQ44 : Q ≤ Q ^ 44 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (by decide : 1 ≤ 44)
    have hσ32 : σ ^ 3 ≤ σ ^ 2 := by nlinarith
    exact hcube.trans (mul_le_mul hQ44 hσ32 (pow_nonneg hσ.le 3) (pow_nonneg hQpos.le 44))
  have hgeom : Q ^ 5 / (G * σ) ≤ σ / Q := by
    apply (div_le_div_iff₀ (mul_pos hGpos hσ) hQpos).mpr
    have h6 := mul_le_mul_of_nonneg_left h44 (pow_nonneg hQpos.le 6)
    have heq : Q ^ 6 * (Q ^ 44 * σ ^ 2) = Q ^ 50 * σ ^ 2 := by ring
    rw [heq] at h6
    have hgap := mul_le_mul_of_nonneg_right hG (sq_nonneg σ)
    nlinarith
  have htail : 1 / (Q ^ 2 * σ ^ 2) ≤ σ / Q := by
    apply (div_le_div_iff₀ (mul_pos (pow_pos hQpos 2) (pow_pos hσ 2)) hQpos).mpr
    have h := mul_le_mul_of_nonneg_left hcube hQpos.le
    nlinarith
  have hfirst : 2 / Q ^ 2 ≤ 2 * (σ / Q) := by
    apply (div_le_iff₀ (pow_pos hQpos 2)).mpr
    have h := mul_le_mul_of_nonneg_left hlinear (show 0 ≤ (2 : ℝ) by norm_num)
    field_simp
    nlinarith
  have heq : Q ^ 4 * ((σ / (2 * Q))⁻¹ *
      (1 / (2 * G) + T / (Q ^ 8 * (σ / (2 * Q))))) =
      Q ^ 5 / (G * σ) + 4 * T * (1 / (Q ^ 2 * σ ^ 2)) := by
    field_simp
    ring
  rw [heq]
  have hlast := mul_le_mul_of_nonneg_left htail (show 0 ≤ 4 * T by positivity)
  linarith

end
end GelfondSarnak.Drawing
