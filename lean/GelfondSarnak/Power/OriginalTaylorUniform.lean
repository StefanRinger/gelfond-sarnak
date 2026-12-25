import GelfondSarnak.Power.OriginalTaylorErrors

/-! # Uniform original Taylor errors with growing actual positions

The threshold precedes the original scales, centers, multipliers,
positions and every real displacement in the original box. Positions
have the actual X-power cap; the degree gap pays the actual Taylor
remainder after the normalized multiplier is inserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The fixed actual Taylor factor after bounding the original normalized multiplier. -/
def powerTaylorUniformConstant (exponent : ℝ) (degree : ℕ) : ℝ :=
  quarterPowerUpper exponent * taylorRemainderConstant exponent degree

/-- Paper: b:sp-pbox. The fixed uniform factor is nonnegative. -/
theorem powerTaylorUniformConstant_nonneg (exponent : ℝ) (degree : ℕ) :
    0 ≤ powerTaylorUniformConstant exponent degree :=
  mul_nonneg (quarterPowerUpper_pos exponent).le (taylorRemainderConstant_nonneg exponent degree)

/-- Paper: b:sp-pbox. An actual X-power position cap is uniform
on the original Y box when the true logarithmic ratio has its fixed bound. -/
theorem original_position_power_bound {Y X rho epsilon rhoUpper shiftPower position : ℝ}
    (hY : 1 ≤ Y) (hepsilon : 0 ≤ epsilon) (hscale : X = Y ^ rho)
    (hrho : rho ≤ rhoUpper) (hbudget : epsilon * rhoUpper ≤ shiftPower)
    (hposition : |position| ≤ X ^ epsilon) : |position| ≤ Y ^ shiftPower := by
  apply hposition.trans
  rw [hscale, ← Real.rpow_mul (zero_le_one.trans hY)]
  apply Real.rpow_le_rpow_of_exponent_le hY
  have h := mul_le_mul_of_nonneg_left hrho hepsilon
  nlinarith

/-- Paper: b:sp-pbox. The actual scaled Taylor remainder factor
uses the genuine degree gap and true normalized multiplier. The real
shift is bounded explicitly, rather than replaced by an error premise. -/
theorem normalized_powerTaylor_error_factor_bound
    (exponent gap shiftPower : ℝ) (degree : ℕ)
    {Y X rho multiplier shift factor : ℝ}
    (hY : 1 ≤ Y) (hmultiplier : 0 < multiplier) (hscale : X = Y ^ rho)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (hgap : exponent * rho - (degree : ℝ) ≤ 1 - gap)
    (hfactor : 0 ≤ factor) (hshift : |shift| ≤ factor * Y ^ shiftPower) :
    multiplier ^ exponent *
      (taylorRemainderConstant exponent degree * Y ^ (exponent - (degree + 1 : ℕ)) *
        |shift| ^ (degree + 1)) ≤
      powerTaylorUniformConstant exponent degree * factor ^ (degree + 1) *
        Y ^ (-gap + shiftPower * ((degree + 1 : ℕ) : ℝ)) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hC := taylorRemainderConstant_nonneg exponent degree
  have hupper := (quarterPowerUpper_pos exponent).le
  have hscaleFactor : multiplier ^ exponent * Y ^ (exponent - (degree + 1 : ℕ)) ≤
      quarterPowerUpper exponent * Y ^ (-gap) := by
    rw [originalPowerRow_scale_identity hYpos hmultiplier hscale exponent (degree + 1)]
    apply mul_le_mul (rpow_quarter_box hellLow hellHigh exponent).2
      (Real.rpow_le_rpow_of_exponent_le hY ?_) (Real.rpow_nonneg hYpos.le _) hupper
    push_cast
    linarith
  have hshiftPower : |shift| ^ (degree + 1) ≤
      factor ^ (degree + 1) * Y ^ (shiftPower * ((degree + 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ (factor * Y ^ shiftPower) ^ (degree + 1) :=
        pow_le_pow_left₀ (abs_nonneg shift) hshift _
      _ = _ := by rw [mul_pow, Parameters.rpow_nat_power hYpos.le]
  calc
    _ = (taylorRemainderConstant exponent degree *
        (multiplier ^ exponent * Y ^ (exponent - (degree + 1 : ℕ)))) *
          |shift| ^ (degree + 1) := by ring
    _ ≤ (taylorRemainderConstant exponent degree *
        (quarterPowerUpper exponent * Y ^ (-gap))) *
          (factor ^ (degree + 1) * Y ^ (shiftPower * ((degree + 1 : ℕ) : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscaleFactor hC) hshiftPower
        (pow_nonneg (abs_nonneg shift) _)
        (mul_nonneg hC (mul_nonneg hupper (Real.rpow_nonneg hYpos.le _)))
    _ = _ := by
      unfold powerTaylorUniformConstant
      rw [Real.rpow_add hYpos]
      ring

/-- Paper: b:sp-pbox. The actual one-group model has a power-small
error uniformly for growing original X-power positions and the entire
real displacement box |z|<=Y^(3*tau). Every moving original datum follows
the threshold; the actual coefficient gap supplies the remainder bound. -/
theorem eventually_powerTypeI_original_error (c scale : ℝ) (degree : ℕ)
    {epsilon tau rhoUpper gap gain : ℝ}
    (hepsilon : 0 ≤ epsilon) (htau : 0 ≤ tau)
    (hsmall : 3 * tau < 1) (hpositionBudget : epsilon * rhoUpper ≤ 3 * tau)
    (herrorBudget : 3 * tau * ((degree + 1 : ℕ) : ℝ) + gain < gap) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier center position z : ℝ),
      X = Y ^ rho → rho ≤ rhoUpper → 1 ≤ multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      c * rho ≤ (degree : ℝ) + 1 - gap →
      Y ≤ center → center ≤ 3 * Y →
      |position| ≤ X ^ epsilon → |z| ≤ Y ^ (3 * tau) →
      |scale * (multiplier * (center + z) + position) ^ c -
        (powerTypeIPolynomial c scale degree center multiplier position).eval z| ≤ Y ^ (-gain) := by
  let constant := |scale| * powerTaylorUniformConstant c degree * (2 : ℝ) ^ (degree + 1)
  have hexponent : -gap + (3 * tau) * ((degree + 1 : ℕ) : ℝ) < -gain := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le 4 hsmall,
    Parameters.eventually_const_mul_rpow_le constant hexponent]
      with Y hY hsmallAt herrorAt
  intro X rho multiplier center position z hscale hrho hmultiplier hellLow hellHigh
    hgap hcenterLow hcenterHigh hposition hz
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hm : 0 < multiplier := zero_lt_one.trans_le hmultiplier
  have hpositionY := original_position_power_bound hY hepsilon hscale hrho hpositionBudget hposition
  have hpositionDiv : |position / multiplier| ≤ Y ^ (3 * tau) := by
    rw [abs_div, abs_of_pos hm]
    calc
      _ ≤ |position| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg position) (by norm_num) hmultiplier
      _ = |position| := div_one _
      _ ≤ _ := hpositionY
  have hshift : |z + position / multiplier| ≤ 2 * Y ^ (3 * tau) := by
    have h := (abs_add_le z (position / multiplier)).trans (add_le_add hz hpositionDiv)
    linarith
  have hsmallY : 4 * Y ^ (3 * tau) ≤ Y := by
    simpa only [Real.rpow_one] using hsmallAt
  have hshiftSmall : |z + position / multiplier| ≤ Y / 2 := by
    calc
      |z + position / multiplier| ≤ 2 * Y ^ (3 * tau) := hshift
      _ = (4 * Y ^ (3 * tau)) / 2 := by ring
      _ ≤ Y / 2 := div_le_div_of_nonneg_right hsmallY (by norm_num)
  have hactual := powerTypeI_original_error c scale degree hYpos hm hcenterLow hcenterHigh hshiftSmall
  have hfactor := normalized_powerTaylor_error_factor_bound c gap (3 * tau) degree
    hY hm hscale hellLow hellHigh (by linarith) (by norm_num : (0 : ℝ) ≤ 2) hshift
  calc
    _ ≤ |scale| * (multiplier ^ c *
        (taylorRemainderConstant c degree * Y ^ (c - (degree + 1 : ℕ)) *
          |z + position / multiplier| ^ (degree + 1))) := by
      simpa only [mul_assoc] using hactual
    _ ≤ |scale| * (powerTaylorUniformConstant c degree * (2 : ℝ) ^ (degree + 1) *
        Y ^ (-gap + (3 * tau) * ((degree + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hfactor (abs_nonneg scale)
    _ = constant * Y ^ (-gap + (3 * tau) * ((degree + 1 : ℕ) : ℝ)) := by
      dsimp only [constant]
      ring
    _ ≤ _ := herrorAt

end GelfondSarnak.PowerTransfer
