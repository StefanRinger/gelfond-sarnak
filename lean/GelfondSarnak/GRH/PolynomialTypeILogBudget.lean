import GelfondSarnak.GRH.PolynomialTypeIBudget
import GelfondSarnak.GRH.PolynomialTypeIILogBudget

/-! # Logarithmic budgets for the actual higher Type I window -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- The fixed-degree constant for the two actual Type I grid logarithms. -/
def higherTypeIGridLogConstant (degree : ℕ) : ℝ :=
  24 * ((degree : ℝ) + 1) ^ ((degree - 1) ^ 2) * higherTypeIGridScaleConstant degree

/-- Paper: a:classical-product-grid.
The Type I grid constant is nonnegative before any scale is chosen. -/
theorem higherTypeIGridLogConstant_nonneg (degree : ℕ) :
    0 ≤ higherTypeIGridLogConstant degree := by
  unfold higherTypeIGridLogConstant higherTypeIGridScaleConstant
  positivity

/-- Paper: a:classical-prime-minor-leading.
The floor of the original Type I window never exceeds the original
scale, uniformly throughout the permitted dilation range. -/
theorem higher_typeI_window_le_scale (degree : ℕ) (hdegree : 1 ≤ degree)
    {scale cutoff : ℝ} (hscale : 0 ≤ scale) (hcutoff : 1 ≤ cutoff)
    {multiplier : ℕ} (hmultiplier : 1 ≤ multiplier) :
    (⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊ : ℝ) ≤ scale := by
  have hm : (1 : ℝ) ≤ multiplier := by exact_mod_cast hmultiplier
  have hpower : cutoff ^ (-higherTypeIBeta degree) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hcutoff
      (neg_nonpos.mpr (higherTypeIBeta_pos degree hdegree).le)
  calc
    _ ≤ scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree) :=
      Nat.floor_le (by positivity)
    _ ≤ scale / (multiplier : ℝ) := mul_le_of_le_one_right (by positivity) hpower
    _ ≤ scale := div_le_self hscale hm

/-- Paper: a:classical-product-grid.
The exact rational Type I grid, evaluated at the genuine floor and
positive long-cutoff threshold, has a fixed logarithmic loss and beta
saving. Both denominator bounds and all dilations remain explicit. -/
theorem higher_typeI_rational_grid_budget (degree multiplier denominator : ℕ)
    (hdegree : 2 ≤ degree) (hmultiplier : 1 ≤ multiplier)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hcutoffScale : cutoff ≤ scale ^ degree)
    (hmultiplierCutoff : (multiplier : ℝ) ≤ cutoff ^ (2 * higherTypeIBeta degree))
    (hdenominatorLower : cutoff ≤ (denominator : ℝ))
    (hdenominatorUpper : (denominator : ℝ) ≤ 2 * scale ^ degree / cutoff) :
    let window := ⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊
    let threshold := scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)
    rationalProductGridBudget denominator (degree.factorial * multiplier ^ degree)
        (window ^ (degree - 1)) (degree - 1) threshold ≤
      higherTypeIGridLogConstant degree * Real.log (2 * scale) ^ ((degree - 1) ^ 2) *
        cutoff ^ (-higherTypeIBeta degree) := by
  intro window threshold
  let range := window ^ (degree - 1)
  let logarithm := Real.log (2 * scale)
  let power := (degree - 1) ^ 2
  have hscalePositive : 0 < scale := by linarith
  have hcutoffPositive : 0 < cutoff := by linarith
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast (show 0 < multiplier by omega)
  have hwindow := higher_typeI_window_parameters degree (by omega) scale cutoff
    hscale hcutoff hcutoffScale multiplier hmultiplier hmultiplierCutoff
  change 2 ≤ window ∧ _ at hwindow
  have hw : (1 : ℝ) ≤ window := by exact_mod_cast (show 1 ≤ window by omega)
  have hwindowUpper : (window : ℝ) ≤ scale :=
    higher_typeI_window_le_scale degree (by omega) hscalePositive.le hcutoff hmultiplier
  have hrangeNat : 1 ≤ range := one_le_pow₀ (show 1 ≤ window by omega)
  have hrange : (1 : ℝ) ≤ range := by exact_mod_cast hrangeNat
  have hd : (1 : ℝ) ≤ denominator := hcutoff.trans hdenominatorLower
  have hlog := linear_minor_log_one_le hscale
  change 1 ≤ logarithm at hlog
  have hrangeUpper : (range : ℝ) ≤ (2 * scale) ^ degree := by
    change ((window ^ (degree - 1) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow]
    calc
      _ ≤ (2 * scale) ^ (degree - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg window) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 2 * scale) (by omega)
  have hdenominatorDyadic := higher_typeII_denominator_le_dyadic_power degree (by omega)
    scale cutoff (denominator : ℝ) hscalePositive.le hcutoff hdenominatorUpper
  have hrangeLog := higher_minor_log_at_scale degree scale (range : ℝ)
    hscale (by linarith) hrangeUpper
  have hdenominatorLog := higher_minor_log_at_scale degree scale (denominator : ℝ)
    hscale (by linarith) hdenominatorDyadic
  have hrangeLogNonnegative : 0 ≤ Real.log (range : ℝ) := Real.log_nonneg hrange
  have hdenominatorLogNonnegative : 0 ≤ Real.log (denominator : ℝ) := Real.log_nonneg hd
  have hpower : 1 ≤ power := one_le_pow₀ (show 1 ≤ degree - 1 by omega)
  have hlogs : (1 + Real.log (range : ℝ)) ^ (power - 1) *
        (1 + Real.log (denominator : ℝ)) ≤ (((degree : ℝ) + 1) * logarithm) ^ power := by
    calc
      _ ≤ ((((degree : ℝ) + 1) * logarithm) ^ (power - 1)) *
          (((degree : ℝ) + 1) * logarithm) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hrangeLog _)
          hdenominatorLog (by linarith) (by positivity)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hpower]
  have hfour := higher_typeI_fourterm_budget degree hdegree (by linarith : 1 ≤ scale)
    hcutoff hcutoffScale hdenominatorLower hdenominatorUpper hm hmultiplierCutoff hw hwindow.2.1
  have hfour' : ((degree.factorial * multiplier ^ degree : ℕ) : ℝ) / (denominator : ℝ) +
      ((degree.factorial * multiplier ^ degree : ℕ) : ℝ) / threshold +
      (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * threshold) ≤
        higherTypeIGridScaleConstant degree * cutoff ^ (-higherTypeIBeta degree) := by
    simpa only [range, threshold, Nat.cast_mul, Nat.cast_pow] using hfour
  change 24 * (1 + Real.log (range : ℝ)) ^ (power - 1) *
      (1 + Real.log (denominator : ℝ)) *
      (((degree.factorial * multiplier ^ degree : ℕ) : ℝ) / (denominator : ℝ) +
        ((degree.factorial * multiplier ^ degree : ℕ) : ℝ) / threshold +
        (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * threshold)) ≤ _
  calc
    _ = (24 * ((1 + Real.log (range : ℝ)) ^ (power - 1) *
        (1 + Real.log (denominator : ℝ)))) *
      (((degree.factorial * multiplier ^ degree : ℕ) : ℝ) / (denominator : ℝ) +
        ((degree.factorial * multiplier ^ degree : ℕ) : ℝ) / threshold +
        (range : ℝ)⁻¹ + (denominator : ℝ) / ((range : ℝ) * threshold)) := by ring
    _ ≤ (24 * ((((degree : ℝ) + 1) * logarithm) ^ power)) *
        (higherTypeIGridScaleConstant degree * cutoff ^ (-higherTypeIBeta degree)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogs (by norm_num)) hfour'
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow]
      unfold higherTypeIGridLogConstant
      dsimp only [logarithm, power]
      ring

end

end GelfondSarnak.GRH
