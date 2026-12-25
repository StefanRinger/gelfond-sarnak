import GelfondSarnak.Transfer.PolynomialArithmeticIntervals

/-! # Removing the actual positive normalization from an original sum -/

set_option autoImplicit false

namespace GelfondSarnak.Transfer

/-- Paper: b:sp-trans, b:sp-bil. The positive original interval
normalization is removed exactly, without changing its real scale. -/
theorem norm_le_original_scale_mul_of_normalized_bound
    {scale bound : ℝ} (hscale : 0 < scale) (value : ℂ)
    (hbound : ‖(scale : ℂ)⁻¹ * value‖ ≤ bound) :
    ‖value‖ ≤ scale * bound := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale] at hbound
  have hquotient : ‖value‖ / scale ≤ bound := by
    simpa only [div_eq_mul_inv, mul_comm] using hbound
  simpa only [mul_comm] using (div_le_iff₀ hscale).mp hquotient

end GelfondSarnak.Transfer
