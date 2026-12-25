import GelfondSarnak.Power.OriginalShiftedPowerCoefficients
import GelfondSarnak.Inverse.Counting

/-! # Uniform genuine shifted-power approximation and closed-circle transport

The position is chosen after the original scale. The true outer Taylor
remainder supplies the error throughout the original real interval.
Both closed-boundary inclusions retain the same original finite centers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-pbox. The actual first position expansion has a
uniform power-small error before the multiplier, logarithmic scale ratio,
position and every real center in the original interval are chosen. -/
theorem eventually_original_shifted_power_approximation
    (c scale : ℝ) (cutoff : ℕ) {epsilon gain : ℝ}
    (hepsilon : epsilon < 1) (hgain : 0 < gain)
    (herrorBudget : c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ) + gain < 0) :
    ∀ᶠ Y : ℝ in atTop, ∀ X rho multiplier position x : ℝ,
      X = Y ^ rho → 1 ≤ rho → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      |position| ≤ X ^ epsilon → Y ≤ x → x ≤ 3 * Y →
      |scale * (multiplier * x + position) ^ c -
        scaledFinitePowerJet (c + 1)
          (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) Y 0 x| ≤ Y ^ (-gain) := by
  let exponent := c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ)
  have hexponent : exponent < -gain := by dsimp only [exponent]; linarith
  have hexponentNonpos : exponent ≤ 0 := by linarith
  have hpositionSmall : ∀ᶠ X : ℝ in atTop, 8 * X ^ epsilon ≤ X := by
    simpa only [Real.rpow_one] using
      Parameters.eventually_const_mul_rpow_le 8 hepsilon
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp hpositionSmall
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop threshold,
    Parameters.eventually_const_mul_rpow_le
      (powerTypeIIOuterUniformConstant c scale cutoff) hexponent] with Y hY hthresholdY herrorY
  intro X rho multiplier position x hscale hrho hmultiplier hellLow hellHigh hposition hxlow hxhigh
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hYleX : Y ≤ X := by
    rw [hscale]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY hrho
  have hXpos : 0 < X := hYpos.trans_le hYleX
  have hsmallX := hthreshold X (hthresholdY.trans hYleX)
  have hproductLower : X / 4 ≤ multiplier * x := by
    have hfirst := mul_le_mul_of_nonneg_right hellLow hXpos.le
    rw [normalizedPowerMultiplier_mul_scale hXpos.ne'] at hfirst
    have hsecond := mul_le_mul_of_nonneg_left hxlow hmultiplier.le
    linarith
  have hxpos : 0 < x := hYpos.trans_le hxlow
  have hshift : |position| ≤ (multiplier * (x + 0)) / 2 := by
    simp only [add_zero]
    linarith
  have hactual := powerPositionTaylor_error c scale cutoff
    (center := x) (multiplier := multiplier) (position := position) (z := 0)
    (by simpa only [add_zero] using mul_pos hmultiplier hxpos) hshift
  have hfactor := powerTypeII_outer_remainder_factor_bound c scale epsilon cutoff
    (X := X) (Y := Y) (center := x) (multiplier := multiplier) (position := position) (z := 0)
    hXpos hYpos hmultiplier hxlow hxhigh
    (by simpa only [abs_zero] using div_nonneg hYpos.le (by norm_num : (0 : ℝ) ≤ 2))
    hellLow hellHigh hposition
  have hXpower : X ^ exponent ≤ Y ^ exponent := by
    rw [hscale, ← Real.rpow_mul hYpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hY
    have h := mul_le_mul_of_nonpos_right hrho hexponentNonpos
    simpa only [one_mul] using h
  have hconstant : 0 ≤ powerTypeIIOuterUniformConstant c scale cutoff := by
    unfold powerTypeIIOuterUniformConstant powerPositionBoxConstant
    exact mul_nonneg (mul_nonneg (abs_nonneg scale) (taylorRemainderConstant_nonneg c cutoff))
      (mul_nonneg (by positivity) (quarterPowerUpper_pos _).le)
  have hcomplete := hactual.trans
    (hfactor.trans ((mul_le_mul_of_nonneg_left hXpower hconstant).trans herrorY))
  simpa only [add_zero, originalShiftedPowerAmplitude_phase c scale cutoff hYpos hmultiplier hxpos.le]
    using hcomplete

/-- Paper: b:sp-pbox. A true pointwise error transports the actual
closed circle event with its full error radius, including boundary atoms. -/
theorem circleNorm_le_of_original_error {actual approximation radius error : ℝ}
    (herror : |actual - approximation| ≤ error) (hactual : circleNorm actual ≤ radius) :
    circleNorm approximation ≤ radius + error := by
  have hsmall : circleNorm (approximation - actual) ≤ error :=
    (circleNorm_le_abs _).trans (by simpa only [abs_sub_comm] using herror)
  calc
    circleNorm approximation = circleNorm (actual + (approximation - actual)) := by congr 1; ring
    _ ≤ circleNorm actual + circleNorm (approximation - actual) := circleNorm_add_le _ _
    _ ≤ _ := add_le_add hactual hsmall

/-- Paper: b:sp-pbox. Both actual closed near-integer populations
are contained in the other's error-enlarged population on the identical
original finite sample. No event is conditioned or renormalized. -/
theorem original_error_closed_circle_inclusions {ι : Type*} [DecidableEq ι]
    (sample : Finset ι) (actual approximation : ι → ℝ) {radius error : ℝ}
    (herror : ∀ index ∈ sample, |actual index - approximation index| ≤ error) :
    sample.filter (fun index => circleNorm (actual index) ≤ radius) ⊆
        sample.filter (fun index => circleNorm (approximation index) ≤ radius + error) ∧
      sample.filter (fun index => circleNorm (approximation index) ≤ radius) ⊆
        sample.filter (fun index => circleNorm (actual index) ≤ radius + error) := by
  constructor
  · intro index hindex
    obtain ⟨hmem, hnear⟩ := Finset.mem_filter.mp hindex
    exact Finset.mem_filter.mpr ⟨hmem, circleNorm_le_of_original_error (herror index hmem) hnear⟩
  · intro index hindex
    obtain ⟨hmem, hnear⟩ := Finset.mem_filter.mp hindex
    exact Finset.mem_filter.mpr ⟨hmem, circleNorm_le_of_original_error
      (by simpa only [abs_sub_comm] using herror index hmem) hnear⟩

end GelfondSarnak.PowerTransfer
