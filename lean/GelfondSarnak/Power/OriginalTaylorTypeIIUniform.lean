import GelfondSarnak.Power.OriginalTaylorUniform
import GelfondSarnak.Power.SeparatedColumnDominance

/-! # Uniform errors for the actual two-group power model

The first expansion retains the original position. The second expansion
retains every actual order in the finite order family. All constants and
the threshold precede those orders and every moving original datum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The fixed product-box factor for the actual outer position remainder. -/
def powerPositionBoxConstant (exponent : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent) * quarterPowerUpper exponent

/-- Paper: b:sp-pbox. The actual product center has the fixed
power bound in the original X scale, including negative exponents. -/
theorem original_product_center_power_bound (exponent : ℝ)
    {X Y center multiplier z : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hmultiplier : 0 < multiplier) (hcenterLow : Y ≤ center)
    (hcenterHigh : center ≤ 3 * Y) (hz : |z| ≤ Y / 2)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4) :
    (multiplier * (center + z)) ^ exponent ≤ powerPositionBoxConstant exponent * X ^ exponent := by
  have hcenterBounds : Y / 2 ≤ center + z ∧ center + z ≤ 4 * Y := by
    have hlo := (abs_le.mp hz).1
    have hhi := (abs_le.mp hz).2
    constructor <;> linarith
  have hell : 0 < normalizedPowerMultiplier X Y multiplier :=
    normalizedPowerMultiplier_pos hX hY hmultiplier
  have hbox := rpow_in_box_bound (x := multiplier * (center + z)) (mul_pos hmultiplier hY)
    (by nlinarith [mul_le_mul_of_nonneg_left hcenterBounds.1 hmultiplier.le])
    (by nlinarith [mul_le_mul_of_nonneg_left hcenterBounds.2 hmultiplier.le]) exponent
  have hendpoint : 0 ≤ max ((1 / 2 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent) := by positivity
  calc
    _ ≤ max ((1 / 2 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent) * (multiplier * Y) ^ exponent := hbox
    _ = max ((1 / 2 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent) *
        (normalizedPowerMultiplier X Y multiplier ^ exponent * X ^ exponent) := by
      rw [← Real.mul_rpow hell.le hX.le, normalizedPowerMultiplier_mul_scale hX.ne']
    _ ≤ max ((1 / 2 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent) *
        (quarterPowerUpper exponent * X ^ exponent) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (rpow_quarter_box hellLow hellHigh exponent).2
          (Real.rpow_nonneg hX.le _)) hendpoint
    _ = _ := by unfold powerPositionBoxConstant; ring

/-- The fixed outer constant in the original position Taylor error. -/
def powerTypeIIOuterUniformConstant (c scale : ℝ) (cutoff : ℕ) : ℝ :=
  |scale| * taylorRemainderConstant c cutoff * powerPositionBoxConstant (c - (cutoff + 1 : ℕ))

/-- Paper: b:sp-pbox. The actual outer position remainder uses
the original X-power position bound and has its full original exponent. -/
theorem powerTypeII_outer_remainder_factor_bound (c scale epsilon : ℝ) (cutoff : ℕ)
    {X Y center multiplier position z : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hmultiplier : 0 < multiplier) (hcenterLow : Y ≤ center)
    (hcenterHigh : center ≤ 3 * Y) (hz : |z| ≤ Y / 2)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (hposition : |position| ≤ X ^ epsilon) :
    |scale| * (taylorRemainderConstant c cutoff *
      (multiplier * (center + z)) ^ (c - (cutoff + 1 : ℕ)) * |position| ^ (cutoff + 1)) ≤
      powerTypeIIOuterUniformConstant c scale cutoff *
        X ^ (c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ)) := by
  have hpower := original_product_center_power_bound (c - (cutoff + 1 : ℕ))
    hX hY hmultiplier hcenterLow hcenterHigh hz hellLow hellHigh
  have hpositionPower : |position| ^ (cutoff + 1) ≤ X ^ (epsilon * ((cutoff + 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ (X ^ epsilon) ^ (cutoff + 1) := pow_le_pow_left₀ (abs_nonneg position) hposition _
      _ = _ := Parameters.rpow_nat_power hX.le _ _
  have hbox : 0 ≤ powerPositionBoxConstant (c - (cutoff + 1 : ℕ)) := by
    unfold powerPositionBoxConstant
    exact mul_nonneg (by positivity) (quarterPowerUpper_pos _).le
  have hC := taylorRemainderConstant_nonneg c cutoff
  calc
    _ = (|scale| * taylorRemainderConstant c cutoff) *
        ((multiplier * (center + z)) ^ (c - (cutoff + 1 : ℕ)) * |position| ^ (cutoff + 1)) := by ring
    _ ≤ (|scale| * taylorRemainderConstant c cutoff) *
        ((powerPositionBoxConstant (c - (cutoff + 1 : ℕ)) * X ^ (c - (cutoff + 1 : ℕ))) *
          X ^ (epsilon * ((cutoff + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpower hpositionPower (pow_nonneg (abs_nonneg position) _)
          (mul_nonneg hbox (Real.rpow_nonneg hX.le _)))
        (mul_nonneg (abs_nonneg scale) hC)
    _ = _ := by
      unfold powerTypeIIOuterUniformConstant
      rw [Real.rpow_add hX]
      ring

/-- The fixed finite sum over every permitted actual inner Taylor order. -/
def powerTypeIIInnerUniformConstant (c scale : ℝ) (cutoff maxOrder : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (cutoff + 1), |scale| * |powerBinomial c h| *
    ∑ k ∈ Finset.range (maxOrder + 1), powerTaylorUniformConstant (c - (h : ℝ)) k

/-- Paper: b:sp-pbox. The actual sum of inner Taylor errors is
uniform over the whole finite order family. The genuine degree gaps and
the original growing position cap pay every factor in that sum. -/
theorem powerTypeII_inner_remainder_factor_bound
    (c scale gap shiftPower : ℝ) (cutoff maxOrder : ℕ) (order : ℕ → ℕ)
    {Y X rho multiplier position z : ℝ} (hY : 1 ≤ Y) (hmultiplier : 0 < multiplier)
    (hscale : X = Y ^ rho) (hshiftPower : 0 ≤ shiftPower)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (horder : ∀ h ≤ cutoff, order h ≤ maxOrder)
    (hgap : ∀ h ≤ cutoff, (c - (h : ℝ)) * rho - (order h : ℝ) ≤ 1 - gap)
    (hposition : |position| ≤ Y ^ shiftPower) (hz : |z| ≤ Y ^ shiftPower) :
    (∑ h ∈ Finset.range (cutoff + 1),
      |position| ^ h * |scale| * |powerBinomial c h| * multiplier ^ (c - (h : ℝ)) *
        (taylorRemainderConstant (c - (h : ℝ)) (order h) *
          Y ^ (c - (h : ℝ) - (order h + 1 : ℕ)) * |z| ^ (order h + 1))) ≤
      powerTypeIIInnerUniformConstant c scale cutoff maxOrder *
        Y ^ (-gap + shiftPower * ((cutoff + maxOrder + 1 : ℕ) : ℝ)) := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  unfold powerTypeIIInnerUniformConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro h hh
  have hhcutoff : h ≤ cutoff := by have := Finset.mem_range.mp hh; omega
  have hk : order h < maxOrder + 1 := by have := horder h hhcutoff; omega
  have hlocal := normalized_powerTaylor_error_factor_bound (c - (h : ℝ)) gap shiftPower
    (order h) hY hmultiplier hscale hellLow hellHigh (hgap h hhcutoff)
    (by norm_num : (0 : ℝ) ≤ 1) (by simpa only [one_mul] using hz)
  simp only [one_pow, mul_one] at hlocal
  have hCfamily : powerTaylorUniformConstant (c - (h : ℝ)) (order h) ≤
      ∑ k ∈ Finset.range (maxOrder + 1), powerTaylorUniformConstant (c - (h : ℝ)) k :=
    Finset.single_le_sum (fun k _ => powerTaylorUniformConstant_nonneg _ k) (Finset.mem_range.mpr hk)
  have hpositionPower : |position| ^ h ≤ Y ^ (shiftPower * (h : ℝ)) := by
    calc
      _ ≤ (Y ^ shiftPower) ^ h := pow_le_pow_left₀ (abs_nonneg position) hposition _
      _ = _ := Parameters.rpow_nat_power hYpos.le _ _
  have hpower : |position| ^ h * Y ^ (-gap + shiftPower * ((order h + 1 : ℕ) : ℝ)) ≤
      Y ^ (-gap + shiftPower * ((cutoff + maxOrder + 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ Y ^ (shiftPower * (h : ℝ)) * Y ^ (-gap + shiftPower * ((order h + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hpositionPower (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (-gap + shiftPower * ((h + order h + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hYpos]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hY
        have hnat : h + order h + 1 ≤ cutoff + maxOrder + 1 := by
          have := horder h hhcutoff
          omega
        have hreal : ((h + order h + 1 : ℕ) : ℝ) ≤ ((cutoff + maxOrder + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hreal hshiftPower)
  have hscaled := mul_le_mul_of_nonneg_left hlocal
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg position) h) (abs_nonneg scale))
      (abs_nonneg (powerBinomial c h)))
  calc
    _ ≤ (|scale| * |powerBinomial c h| * powerTaylorUniformConstant (c - (h : ℝ)) (order h)) *
        (|position| ^ h * Y ^ (-gap + shiftPower * ((order h + 1 : ℕ) : ℝ))) := by
      convert hscaled using 1 <;> ring
    _ ≤ (|scale| * |powerBinomial c h| * powerTaylorUniformConstant (c - (h : ℝ)) (order h)) *
        Y ^ (-gap + shiftPower * ((cutoff + maxOrder + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hpower
        (mul_nonneg (mul_nonneg (abs_nonneg scale) (abs_nonneg _))
          (powerTaylorUniformConstant_nonneg _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCfamily (mul_nonneg (abs_nonneg scale) (abs_nonneg _)))
      (Real.rpow_nonneg hYpos.le _)

/-- Paper: b:sp-pbox. The actual two-group model approximates
the original phase uniformly for growing original positions, every real
displacement in the original box, and every actual bounded order list.
The hypotheses are explicit numerical Taylor gaps, not model-error or
floor-count assertions. -/
theorem eventually_powerTypeII_original_error (c scale : ℝ) (cutoff maxOrder : ℕ)
    {epsilon tau rhoUpper gap gain : ℝ}
    (hepsilon : 0 ≤ epsilon) (htau : 0 ≤ tau) (hgain : 0 < gain)
    (hsmall : 3 * tau < 1) (hpositionBudget : epsilon * rhoUpper ≤ 3 * tau)
    (houterBudget : c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ) + gain < 0)
    (hinnerBudget : 3 * tau * ((cutoff + maxOrder + 1 : ℕ) : ℝ) + gain < gap) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier center position z : ℝ) (order : ℕ → ℕ),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (∀ h ≤ cutoff, order h ≤ maxOrder) →
      (∀ h ≤ cutoff, (c - (h : ℝ)) * rho - (order h : ℝ) ≤ 1 - gap) →
      Y ≤ center → center ≤ 3 * Y →
      |position| ≤ X ^ epsilon → |z| ≤ Y ^ (3 * tau) →
      |scale * (multiplier * (center + z) + position) ^ c -
        (powerTypeIIPolynomial c scale cutoff order center multiplier position).eval z| ≤ Y ^ (-gain) := by
  let outerExponent := c - (cutoff + 1 : ℕ) + epsilon * ((cutoff + 1 : ℕ) : ℝ)
  let innerExponent := -gap + (3 * tau) * ((cutoff + maxOrder + 1 : ℕ) : ℝ)
  have houterExponent : outerExponent < -gain := by dsimp only [outerExponent]; linarith
  have hinnerExponent : innerExponent < -gain := by dsimp only [innerExponent]; linarith
  have houterNonpos : outerExponent ≤ 0 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le 16 hsmall,
    eventually_fixed_rpow_comparison (powerTypeIIOuterUniformConstant c scale cutoff)
      (by norm_num : (0 : ℝ) < 1 / 2) houterExponent,
    eventually_fixed_rpow_comparison (powerTypeIIInnerUniformConstant c scale cutoff maxOrder)
      (by norm_num : (0 : ℝ) < 1 / 2) hinnerExponent]
      with Y hY hsmallAt houterAt hinnerAt
  intro X rho multiplier center position z order hscale hrhoLow hrhoHigh hmultiplier
    hellLow hellHigh horder hgap hcenterLow hcenterHigh hposition hz
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hXpos : 0 < X := hscale.symm ▸ Real.rpow_pos_of_pos hYpos rho
  have hYleX : Y ≤ X := by
    rw [hscale]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY hrhoLow
  have hpositionY := original_position_power_bound hY hepsilon hscale hrhoHigh hpositionBudget hposition
  have hsmallY : 16 * Y ^ (3 * tau) ≤ Y := by simpa only [Real.rpow_one] using hsmallAt
  have hzsmall : |z| ≤ Y / 2 := by
    have hnonneg : 0 ≤ Y ^ (3 * tau) := Real.rpow_nonneg hYpos.le (3 * tau)
    calc
      |z| ≤ Y ^ (3 * tau) := hz
      _ ≤ (16 * Y ^ (3 * tau)) / 2 := by linarith
      _ ≤ Y / 2 := div_le_div_of_nonneg_right hsmallY (by norm_num)
  have hcenterLower : Y / 2 ≤ center + z := by
    have hlo := (abs_le.mp hzsmall).1
    linarith
  have hproductScale : X / 4 ≤ multiplier * Y := by
    have h := mul_le_mul_of_nonneg_right hellLow hXpos.le
    rw [normalizedPowerMultiplier_mul_scale hXpos.ne'] at h
    linarith
  have hproductLower : Y / 8 ≤ multiplier * (center + z) := by
    have h := mul_le_mul_of_nonneg_left hcenterLower hmultiplier.le
    nlinarith
  have hpositionSmall : |position| ≤ (multiplier * (center + z)) / 2 := by
    have hnonneg : 0 ≤ Y ^ (3 * tau) := Real.rpow_nonneg hYpos.le (3 * tau)
    calc
      |position| ≤ Y ^ (3 * tau) := hpositionY
      _ ≤ (16 * Y ^ (3 * tau)) / 16 := by linarith
      _ ≤ Y / 16 := div_le_div_of_nonneg_right hsmallY (by norm_num)
      _ = (Y / 8) / 2 := by ring
      _ ≤ (multiplier * (center + z)) / 2 :=
        div_le_div_of_nonneg_right hproductLower (by norm_num)
  have hactual := powerTypeII_original_error c scale cutoff order hYpos hmultiplier
    hcenterLow hcenterHigh hzsmall hpositionSmall
  have houter := powerTypeII_outer_remainder_factor_bound c scale epsilon cutoff
    hXpos hYpos hmultiplier hcenterLow hcenterHigh hzsmall hellLow hellHigh hposition
  have hinner := powerTypeII_inner_remainder_factor_bound c scale gap (3 * tau) cutoff maxOrder order
    hY hmultiplier hscale (by linarith) hellLow hellHigh horder hgap hpositionY hz
  have houterScale : X ^ outerExponent ≤ Y ^ outerExponent := by
    rw [hscale, ← Real.rpow_mul hYpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hY
    have h := mul_le_mul_of_nonpos_right hrhoLow houterNonpos
    simpa only [one_mul] using h
  have houterConstant : 0 ≤ powerTypeIIOuterUniformConstant c scale cutoff := by
    unfold powerTypeIIOuterUniformConstant powerPositionBoxConstant
    exact mul_nonneg (mul_nonneg (abs_nonneg scale) (taylorRemainderConstant_nonneg c cutoff))
      (mul_nonneg (by positivity) (quarterPowerUpper_pos _).le)
  have houterFinal :
      |scale| * (taylorRemainderConstant c cutoff *
        (multiplier * (center + z)) ^ (c - (cutoff + 1 : ℕ)) * |position| ^ (cutoff + 1)) ≤
      (1 / 2 : ℝ) * Y ^ (-gain) :=
    houter.trans ((mul_le_mul_of_nonneg_left houterScale houterConstant).trans houterAt)
  have hinnerFinal := hinner.trans hinnerAt
  linarith

end GelfondSarnak.PowerTransfer
