module

public import GelfondSarnak.Fourier.TentBasic
public import GelfondSarnak.Drawing.Upper.Support

@[expose] public section

/-! Pointwise calculus of normalized tent weights for the common transfer. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The factor used by the common weight calculation has integral one. -/
def normalizedTent (r : ℝ) (x : UnitAddCircle) : ℝ := Fourier.circleTent r x / r

/-- Paper: b:sp-bil, b:sp-move. The exact Lipschitz bound of the circle tent. -/
theorem circleTent_lipschitz {r : ℝ} (hr : 0 < r) (x y : UnitAddCircle) :
    |Fourier.circleTent r x - Fourier.circleTent r y| ≤ ‖x - y‖ / r := by
  have h := abs_max_sub_max_le_max (0 : ℝ) (1 - ‖x‖ / r) 0 (1 - ‖y‖ / r)
  have heq : |(1 - ‖x‖ / r) - (1 - ‖y‖ / r)| = |‖x‖ - ‖y‖| / r := by
    rw [show (1 - ‖x‖ / r) - (1 - ‖y‖ / r) = -(‖x‖ - ‖y‖) / r by ring,
      abs_div, abs_neg, abs_of_pos hr]
  calc
    _ ≤ max |(0 : ℝ) - 0| |(1 - ‖x‖ / r) - (1 - ‖y‖ / r)| := h
    _ = |‖x‖ - ‖y‖| / r := by rw [heq]; simp [div_nonneg (abs_nonneg _) hr.le]
    _ ≤ _ := div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hr.le

/-- Paper: b:sp-bil. The pointwise normalized tent is nonnegative. -/
theorem normalizedTent_nonneg {r : ℝ} (hr : 0 < r) (x : UnitAddCircle) :
    0 ≤ normalizedTent r x := div_nonneg (Fourier.circleTent_nonneg _ _) hr.le

/-- Paper: b:sp-bil. Every normalized tent is bounded by the reciprocal radius. -/
theorem normalizedTent_le_inv {r : ℝ} (hr : 0 < r) (x : UnitAddCircle) :
    normalizedTent r x ≤ r⁻¹ := by
  simpa only [normalizedTent, one_div] using div_le_div_of_nonneg_right (Fourier.circleTent_le_one hr x) hr.le

/-- Paper: b:sp-move. A displacement of relative size `epsilon` changes
one normalized tent by at most `epsilon/r`. -/
theorem normalizedTent_sub_le {r ε : ℝ} (hr : 0 < r) (x y : UnitAddCircle)
    (hmove : ‖x - y‖ ≤ ε * r) :
    |normalizedTent r x - normalizedTent r y| ≤ ε / r := by
  rw [normalizedTent, normalizedTent, ← sub_div, abs_div, abs_of_pos hr]
  apply (div_le_div_of_nonneg_right (circleTent_lipschitz hr x y) hr.le).trans
  have h := div_le_div_of_nonneg_right hmove hr.le
  rw [mul_div_cancel_right₀ ε hr.ne'] at h
  exact div_le_div_of_nonneg_right h hr.le

/-- Paper: b:sp-move. If one endpoint lies on the original support and
the movement is at most one third of the radius, the doubled tent at the
original coordinate has value at least one third. -/
theorem doubledTent_lower {r ε : ℝ} (hr : 0 < r) (hε : ε ≤ 1 / 3)
    (x y : UnitAddCircle) (hmove : ‖x - y‖ ≤ ε * r)
    (hsupport : Fourier.circleTent r x ≠ 0 ∨ Fourier.circleTent r y ≠ 0) :
    1 / 3 ≤ Fourier.circleTent (2 * r) x := by
  have hnorm : ‖x‖ ≤ (1 + ε) * r := by
    rcases hsupport with hx | hy
    · have hεnonneg : 0 ≤ ε := by nlinarith [norm_nonneg (x - y)]
      have hxnorm := Drawing.norm_lt_of_circleTent_ne_zero hr x hx
      nlinarith
    · have hynorm := Drawing.norm_lt_of_circleTent_ne_zero hr y hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_insert' x y
      nlinarith
  unfold Fourier.circleTent
  apply le_max_of_le_right
  have hdiv : ‖x‖ / (2 * r) ≤ (1 + ε) / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr
    nlinarith
  linarith

/-- Paper: b:sp-move. The reciprocal original radius is controlled by
the actual doubled normalized tent at the original point. -/
theorem inverse_radius_le_doubledTent {r ε : ℝ} (hr : 0 < r) (hε : ε ≤ 1 / 3)
    (x y : UnitAddCircle) (hmove : ‖x - y‖ ≤ ε * r)
    (hsupport : Fourier.circleTent r x ≠ 0 ∨ Fourier.circleTent r y ≠ 0) :
    r⁻¹ ≤ 6 * normalizedTent (2 * r) x := by
  have h := doubledTent_lower hr hε x y hmove hsupport
  have hdiv := div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2 * r)
  dsimp [normalizedTent]
  convert mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 6) using 1 <;> field_simp <;> ring

end
end GelfondSarnak.Transfer
