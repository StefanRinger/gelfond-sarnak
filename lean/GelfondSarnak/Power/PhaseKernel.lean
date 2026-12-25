import GelfondSarnak.Geometry.UpperWeyl

/-! # The finite summation kernel in the first derivative test -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators

/-- Paper: b:sp-analytic. The exact chord length of the real additive character. -/
theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [e_eq_exp]
  have heq : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hang : (2 * Real.pi * x) / 2 = Real.pi * x := by ring
  rw [hang, abs_mul]
  norm_num

/-- Paper: b:sp-analytic. The character is quantitatively Lipschitz on the real line. -/
theorem norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have heq : e x - e y = (e (x - y) - 1) * e y := by
    rw [e_sub]
    field_simp [e_ne_zero y]
  rw [heq, norm_mul, norm_e, mul_one, norm_e_sub_one]
  have h := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

/-- Paper: b:sp-analytic. The chord lower bound has its full real distance constant. -/
theorem e_chord_lower (x : ℝ) : 4 * circleNorm x ≤ ‖1 - e x‖ := by
  have h := Fourier.fourier_chord_lower (x : UnitAddCircle)
  rw [← e_int_mul_eq_fourier, Int.cast_one, mul_one] at h
  simpa only [circleNorm, norm_sub_rev] using h

/-- Paper: b:sp-analytic. The discrete summation-by-parts kernel. -/
def phaseKernel (u : ℝ) : ℂ := (1 - e u)⁻¹

/-- Paper: b:sp-analytic. A positive increment below one half has a nonzero denominator. -/
theorem phaseKernel_denominator_ne_zero {u : ℝ} (hu : 0 < u) (huHalf : u ≤ 1 / 2) :
    (1 : ℂ) - e u ≠ 0 := by
  have hnorm := e_chord_lower u
  rw [TestGeometry.circleNorm_eq_abs_of_abs_le_half (by simpa only [abs_of_pos hu] using huHalf),
    abs_of_pos hu] at hnorm
  apply norm_ne_zero_iff.mp
  linarith

/-- Paper: b:sp-analytic. The kernel supremum is bounded by the reciprocal increment. -/
theorem norm_phaseKernel_le {u : ℝ} (hu : 0 < u) (huHalf : u ≤ 1 / 2) :
    ‖phaseKernel u‖ ≤ 1 / (4 * u) := by
  have hnorm := e_chord_lower u
  rw [TestGeometry.circleNorm_eq_abs_of_abs_le_half (by simpa only [abs_of_pos hu] using huHalf),
    abs_of_pos hu] at hnorm
  unfold phaseKernel
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hnorm

/-- Paper: b:sp-analytic. Kernel variation telescopes along monotone positive increments. -/
theorem norm_phaseKernel_sub_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvHalf : v ≤ 1 / 2) :
    ‖phaseKernel v - phaseKernel u‖ ≤ Real.pi / 8 * (1 / u - 1 / v) := by
  have hv : 0 < v := hu.trans_le huv
  have huHalf := huv.trans hvHalf
  have huDen := phaseKernel_denominator_ne_zero hu huHalf
  have hvDen := phaseKernel_denominator_ne_zero hv hvHalf
  have heq : phaseKernel v - phaseKernel u = (e v - e u) / ((1 - e v) * (1 - e u)) := by
    unfold phaseKernel
    field_simp
    ring
  have hnu : 4 * u ≤ ‖1 - e u‖ := by
    have h := e_chord_lower u
    simpa only [TestGeometry.circleNorm_eq_abs_of_abs_le_half (x := u) (by simpa only [abs_of_pos hu] using huHalf),
      abs_of_pos hu] using h
  have hnv : 4 * v ≤ ‖1 - e v‖ := by
    have h := e_chord_lower v
    simpa only [TestGeometry.circleNorm_eq_abs_of_abs_le_half (x := v) (by simpa only [abs_of_pos hv] using hvHalf),
      abs_of_pos hv] using h
  have hden : 16 * u * v ≤ ‖1 - e v‖ * ‖1 - e u‖ := by
    nlinarith [mul_le_mul hnv hnu (by positivity : 0 ≤ 4 * u) (norm_nonneg (1 - e v))]
  rw [heq, norm_div, norm_mul]
  have hnum := norm_e_sub_le v u
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hnum
  calc
    ‖e v - e u‖ / (‖1 - e v‖ * ‖1 - e u‖) ≤ (2 * Real.pi * (v - u)) / (16 * u * v) :=
      div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.mpr huv)) hnum (by positivity) hden
    _ = Real.pi / 8 * (1 / u - 1 / v) := by field_simp; ring

end GelfondSarnak.PowerTransfer
